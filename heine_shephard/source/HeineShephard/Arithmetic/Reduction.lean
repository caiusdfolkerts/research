module

public import HeineShephard.Arithmetic.Calibration
public import HeineShephard.Arithmetic.Padding
public import HeineShephard.Effective.CoefficientCoding
public import HeineShephard.Effective.Completeness
public import HeineShephard.Effective.CoRE

/-!
# Theorem 6.4

Membership of exact rational coefficient arrays in the realization
locus is co-recursively enumerable complete for every fixed n ≥ 17 and
d ≥ 3. The lower bound is a primitive-recursive map from the complement
of universal halting at input zero.
-/

@[expose] public section
noncomputable section
open VolumePolynomials MatrixMortality.Undecidability
open MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic

def realArray {n d : ℕ} (c : RationalArray n d) : Coefficients n d :=
  fun α => (c α : ℝ)

theorem shifted_cast {n d : ℕ} (i : Fin n) (k : ℕ) (c : RationalArray n d) :
    realArray (shifted i k c) = shifted i k (realArray c) := by
  funext β
  simp only [realArray, shifted, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro α _
  split <;> simp

theorem pad_cast {n d : ℕ} (k : ℕ) (c : RationalArray n d) :
    realArray (pad k c) = pad k (realArray c) := by
  funext β
  simp only [realArray, pad, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro α _
  split <;> simp

theorem shifted_primrec {α : Type} [Primcodable α] {n d : ℕ}
    {c : α → RationalArray n d} (h : ∀ β, RationalPrimrec (fun x => c x β))
    (i : Fin n) (k : ℕ) (β : MultiIndex n (d+k)) :
    RationalPrimrec (fun x => shifted i k (c x) β) := by
  unfold shifted
  apply finite_sum
  intro γ
  by_cases hc : shift i k γ = β
  · simp only [ite_eq_left hc]
    exact h γ
  · simp only [ite_eq_right hc]
    exact const _

theorem pad_primrec {α : Type} [Primcodable α] {n d : ℕ}
    {c : α → RationalArray n d} (h : ∀ β, RationalPrimrec (fun x => c x β))
    (k : ℕ) (β : MultiIndex (n+k) d) :
    RationalPrimrec (fun x => pad k (c x) β) := by
  unfold pad
  apply finite_sum
  intro γ
  by_cases hc : Finsupp.mapDomain (Fin.castAdd k) (exponent γ) = exponent β
  · simp only [ite_eq_left hc]
    exact h γ
  · simp only [ite_eq_right hc]
    exact const _

theorem impossible {n d : ℕ} (hn : 0 < n) :
    realArray (fun _ => -1) ∉ VolumeLocus n d := by
  let i : Fin n := ⟨0,hn⟩
  let α : MultiIndex n d := ⟨fun j => if j = i then ⟨d,Nat.lt_succ_self _⟩ else 0,
    by
      simp only [apply_ite Fin.val, Fin.val_zero]
      simp⟩
  rintro ⟨K,h⟩
  have h' := h.coefficients_nonnegative α
  norm_num [realArray] at h'

namespace Six

def base (e : Program) : RationalArray 17 3 := cubic coordinates (numerical e).table

theorem base_cast (e : Program) :
    realArray (base e) = cubic coordinates (target e).table := by
  funext β
  simp only [realArray, base, cubic, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rw [Rat.cast_div, Rat.cast_ofNat, numerical_cast]
  · exact Rat.cast_zero

theorem base_primrec (β : MultiIndex 17 3) : RationalPrimrec (fun e => base e β) := by
  unfold base cubic
  apply finite_sum
  intro p
  by_cases hp : counts p = β
  · simp only [ite_eq_left hp]
    exact (numerical_primrec _ _ _).div (const _)
  · simp only [ite_eq_right hp]
    exact const _

/-- The only branch is a finite collection of exact sign and equality
tests. Failure returns a polynomial with every coefficient negative. -/
def output (m k : ℕ) (e : Program) : RationalArray (17+m) (3+k) :=
  if Valid e then pad m (shifted (coordinates.symm .I) k (base e)) else fun _ => -1

theorem output_primrec (m k : ℕ) (β : MultiIndex (17+m) (3+k)) :
    RationalPrimrec (fun e => output m k e β) := by
  simp only [output, ite_apply]
  exact rational_ite valid_primrec
    (pad_primrec (shifted_primrec base_primrec (coordinates.symm .I) k) m β) (const _)

theorem output_iff (m k : ℕ) (e : Program) :
    realArray (output m k e) ∈ VolumeLocus (17+m) (3+k) ↔ ¬ CodeHalts e := by
  rw [output]
  split
  · rename_i hv
    rw [pad_cast, shifted_cast, base_cast, section_iff m k (by norm_num) _
      (Diagram.squarefree (target_symm hv) coordinates)]
    exact valid_cubic_iff hv
  · rename_i hv
    exact ⟨fun h => (impossible (by omega) h).elim, fun he =>
      (hv (valid_of_nonhalting he)).elim⟩

end Six

/-- A primitive-recursive emission theorem at every admissible
fixed pair. Decoding is the literal ordinary coefficient interpretation. -/
theorem emit_reduction {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ∃ emit : Six.Program → ArrayCode n d, Primrec emit ∧
      ∀ e, CoefficientCoding.Realizable (emit e) ↔ ¬ CodeHalts e := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨emit,he,hc⟩ := output_program (Six.output_primrec m k)
  refine ⟨emit,he,?_⟩
  intro e
  change realArray (rationalDecode (emit e)) ∈ _ ↔ _
  rw [hc]
  exact Six.output_iff m k e

theorem nonhalting_reduction {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    (fun e => ¬ CodeHalts e) ≤₀ (fun c : ArrayCode n d => CoefficientCoding.Realizable c) := by
  obtain ⟨emit,he,hc⟩ := emit_reduction hn hd
  exact ⟨emit,he.to_comp,fun e => (hc e).symm⟩

/-- Theorem 6.4 for the entire exact rational input space. -/
theorem coRE_complete {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    Completeness.CoREComplete (fun c : ArrayCode n d => CoefficientCoding.Realizable c) :=
  Completeness.complete_of_nonhalting_reduction
    (CoRE.realization_complement_re n d (by omega)) (nonhalting_reduction hn hd)

end HeineShephard.Arithmetic
