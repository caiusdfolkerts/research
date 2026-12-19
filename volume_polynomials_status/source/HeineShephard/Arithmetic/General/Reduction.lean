module

public import HeineShephard.Arithmetic.General.Calibration

/-!
# Promised rational automata in 2m+s+1 variables

Each fixed alphabet and state count admits a single primitive recursive
map on the full space of rational input codes. Correctness on promised
instances requires no positive lower bound on nonzero entries, and no
positivity at all of individual initial probabilities. The cutpoint
and output column are independent input data.
-/

@[expose] public section
noncomputable section

open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

def base (e : Program s m) : RationalArray (size s m) 3 :=
  cubic coordinates (numerical e).table

theorem base_cast (e : Program s m) :
    realArray (base e) = cubic coordinates (target e).table := by
  funext β
  simp only [realArray, base, cubic, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rw [Rat.cast_div, Rat.cast_ofNat, numerical_cast]
  · exact Rat.cast_zero

theorem base_primrec (β : MultiIndex (size s m) 3) :
    RationalPrimrec (fun e : Program s m => base e β) := by
  unfold base cubic
  apply finite_sum
  intro p
  by_cases hp : counts p = β
  · simp only [ite_eq_left hp]
    exact (numerical_primrec _ _ _).div (const _)
  · simp only [ite_eq_right hp]
    exact const _

/-- An identically zero deficit rejects every word. Failed finite
consistency tests can be sent to a fixed impossible polynomial. -/
def output (b k : ℕ) (e : Program s m) : RationalArray (size s m + b) (3+k) :=
  if ConstantCut e then 0 else
  if Valid e then pad b (shifted ((coordinates (s := s) (m := m)).symm .I) k (base e))
    else fun _ => -1

theorem output_primrec (b k : ℕ) (β : MultiIndex (size s m + b) (3+k)) :
    RationalPrimrec (fun e : Program s m => output b k e β) := by
  simp only [output, ite_apply]
  exact Six.rational_ite constant_primrec (const _)
    (Six.rational_ite valid_primrec
      (pad_primrec (shifted_primrec base_primrec
        ((coordinates (s := s) (m := m)).symm .I) k) b β) (const _))

theorem output_iff (b k : ℕ) (e : Program s m) (h : Stochastic e) (hp : Promise e) :
    realArray (output b k e) ∈ VolumeLocus (size s m+b) (3+k) ↔ Empty e := by
  rw [output]
  split
  · rename_i h0
    refine iff_of_true ?_ (empty_of_constant h h0)
    have hz : realArray (0 : RationalArray (size s m+b) (3+k)) = 0 := by
      ext
      simp [realArray]
    rw [hz]
    exact zero_mem_volumeLocus (by omega)
  · rename_i hn
    let _ : Proper e := ⟨h,hp,hn⟩
    split
    · rename_i hv
      rw [pad_cast, shifted_cast, base_cast, section_iff b k (by norm_num) _
        (Diagram.squarefree (target_symm hv) coordinates)]
      exact valid_cubic_iff hv
    · rename_i hv
      exact ⟨fun hc => (impossible (by unfold size; omega) hc).elim, fun he =>
        (hv (valid_of_empty he)).elim⟩

/-- General form of the reduction of §6.1. The conclusion holds even
for a rational output column and cutpoint outside the probability interval. -/
theorem emit_reduction {n d : ℕ} (hs : 3 ≤ s) (hm : 2 ≤ m)
    (hn : 2*m+s+1 ≤ n) (hd : 3 ≤ d) :
    ∃ emit : Input s m → ArrayCode n d, Primrec emit ∧
      ∀ e, Stochastic e → Promise e → (Realizable (emit e) ↔ Empty e) := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at ha hv
  subst s m
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨emit,he,hc⟩ := output_program (output_primrec (s := a) (m := v) b k)
  refine ⟨emit,he,?_⟩
  intro e h hp
  change realArray (rationalDecode (emit e)) ∈ _ ↔ _
  rw [hc]
  exact output_iff b k e h hp

/-- The cubic in exactly the number of variables used in the paper. -/
theorem cubic_emission (hs : 3 ≤ s) (hm : 2 ≤ m) :
    ∃ emit : Input s m → ArrayCode (2*m+s+1) 3, Primrec emit ∧
      ∀ e, Stochastic e → Promise e →
        (Realizable (emit e) ↔ ∀ w : List (Fin s),
          ((Matrix.vecMul (initial e) (MatrixMortality.wordProduct (transition e) w)) ⬝ᵥ
            terminal e) ≤ cut e) :=
  emit_reduction hs hm le_rfl le_rfl

end HeineShephard.Arithmetic.General
