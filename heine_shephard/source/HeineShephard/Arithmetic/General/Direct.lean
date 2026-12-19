module

public import HeineShephard.Arithmetic.General.VirtualValues

/-!
# Direct emission, with no test for positivity or consistency

All observed widths and mixed areas belong to virtual states, even if the
language is nonempty. In particular the substitution itself is a rational
primitive recursive construction. The only case split is the identically
zero deficit, when we use the zero polynomial.
-/

@[expose] public section
noncomputable section

open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

theorem direct_cubic_iff (e : Program s m) [Proper e] :
    realArray (base e) ∈ VolumeLocus (size s m) 3 ↔ Empty e := by
  rw [base_cast]
  exact valid_cubic_iff (Virtual.valid e)

/-- The constant cutpoint case and the original cubic, with no padding. -/
def direct (e : Program s m) : RationalArray (size s m) 3 :=
  if ConstantCut e then 0 else base e

theorem direct_primrec (β : MultiIndex (size s m) 3) :
    RationalPrimrec (fun e : Program s m => direct e β) := by
  simp only [direct, ite_apply]
  exact Six.rational_ite constant_primrec (const _) (base_primrec β)

theorem direct_iff (e : Program s m) (h : Stochastic e) (hp : Promise e) :
    realArray (direct e) ∈ VolumeLocus (size s m) 3 ↔ Empty e := by
  unfold direct
  split
  · rename_i hc
    refine iff_of_true ?_ (empty_of_constant h hc)
    have hz : realArray (0 : RationalArray (size s m) 3) = 0 := by
      ext
      simp [realArray]
    rw [hz]
    exact zero_mem_volumeLocus (by omega)
  · rename_i hn
    let _ : Proper e := ⟨h,hp,hn⟩
    exact direct_cubic_iff e

def extend (b k : ℕ) (e : Program s m) : RationalArray (size s m + b) (3+k) :=
  pad b (shifted ((coordinates (s := s) (m := m)).symm .I) k (direct e))

theorem extend_primrec (b k : ℕ) (β : MultiIndex (size s m + b) (3+k)) :
    RationalPrimrec (fun e : Program s m => extend b k e β) :=
  pad_primrec (shifted_primrec direct_primrec
    ((coordinates (s := s) (m := m)).symm .I) k) b β

theorem extend_iff (b k : ℕ) (e : Program s m) (h : Stochastic e) (hp : Promise e) :
    realArray (extend b k e) ∈ VolumeLocus (size s m+b) (3+k) ↔ Empty e := by
  unfold extend
  rw [pad_cast, shifted_cast, section_iff b k (by norm_num)]
  · exact direct_iff e h hp
  · unfold direct
    split
    · intro β hz
      simp [realArray] at hz
    · rename_i hn
      let _ : Proper e := ⟨h,hp,hn⟩
      rw [base_cast]
      exact Diagram.squarefree (target_symm (Virtual.valid e)) coordinates

/-- In particular the decoded array is exactly the direct rational output. -/
theorem direct_emission (b k : ℕ) :
    ∃ emit : Program s m → ArrayCode (size s m+b) (3+k), Primrec emit ∧
      (∀ e, rationalDecode (emit e) = extend b k e) ∧
      ∀ e, Stochastic e → Promise e → (Realizable (emit e) ↔ Empty e) := by
  obtain ⟨emit,he,hc⟩ := output_program (extend_primrec (s := s) (m := m) b k)
  refine ⟨emit,he,hc,?_⟩
  intro e h hp
  change realArray (rationalDecode (emit e)) ∈ _ ↔ _
  rw [hc]
  exact extend_iff b k e h hp

/-- This uses the original (unshifted) cubic at the exact size. -/
theorem direct_reduction (hs : 3 ≤ s) (hm : 2 ≤ m) :
    ∃ emit : Input s m → ArrayCode (2*m+s+1) 3, Primrec emit ∧
      ∀ e, Stochastic e → Promise e →
        (Realizable (emit e) ↔ ∀ w : List (Fin s),
          ((Matrix.vecMul (initial e) (MatrixMortality.wordProduct (transition e) w)) ⬝ᵥ
            terminal e) ≤ cut e) := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at ha hv
  subst s m
  obtain ⟨emit,he,hc⟩ := output_program (direct_primrec (s := a) (m := v))
  refine ⟨emit,he,?_⟩
  intro e h hp
  change realArray (rationalDecode (emit e)) ∈ _ ↔ _
  rw [hc]
  exact direct_iff e h hp

end HeineShephard.Arithmetic.General
