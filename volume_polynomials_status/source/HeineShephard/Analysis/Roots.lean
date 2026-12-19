module

public import HeineShephard.Analysis.Heights

/-! # The leading conjugate pair and a separating horizontal line -/

@[expose] public section
noncomputable section

namespace HeineShephard.Poles
open Real Set
open scoped ComplexConjugate

/-- The root specified by Theorem 5.5. -/
def IsFirstRoot (z : ℂ) : Prop :=
  0 < z.re ∧ 0 < z.im ∧ Complex.sin z = -z ∧
    ∀ w : ℂ, 0 < w.re → 0 < w.im → Complex.sin w = -w → z.im ≤ w.im

def IsRoot (w : ℂ) := Complex.sin w = w ∨ Complex.sin w = -w

theorem re_sin (w : ℂ) : (Complex.sin w).re = sin w.re * cosh w.im := by
  rw [Complex.sin_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, neg_zero, add_zero]

theorem im_sin (w : ℂ) : (Complex.sin w).im = cos w.re * sinh w.im := by
  rw [Complex.sin_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_im, zero_add]

theorem IsRoot.mirror {w : ℂ} (hw : IsRoot w) : IsRoot (-conj w) := by
  unfold IsRoot at *
  rw [Complex.sin_neg, Complex.sin_conj]
  rcases hw with h|h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, map_neg])

theorem IsRoot.nonvertical {w : ℂ} (hw : IsRoot w) (hy : 0 < w.im) : w.re ≠ 0 := by
  intro h
  have hm := im_sin w
  rw [h, cos_zero, one_mul] at hm
  have he := self_lt_sinh_iff.mpr hy
  rcases hw with hw|hw <;> rw [hw] at hm
  · linarith
  · rw [Complex.neg_im] at hm
    linarith

theorem IsRoot.coordinates {w : ℂ} (hw : IsRoot w) (hx : 0 < w.re) (hy : 0 < w.im) :
    w.re = abscissa w.im ∧ ∃ j : ℤ, 1 ≤ j ∧ gap w.im = (j : ℝ) * π := by
  have hh : (sin w.re * cosh w.im = w.re ∧ cos w.re * sinh w.im = w.im) ∨
      (sin w.re * cosh w.im = -w.re ∧ cos w.re * sinh w.im = -w.im) := by
    rw [← re_sin, ← im_sin]
    rcases hw with e|e <;> simp [e]
  have h₁ : cos w.re = cos (angle w.im) ∨ cos w.re = -cos (angle w.im) := by
    rw [cos_angle hy, ← neg_div]
    exact hh.imp (fun h => (eq_div_iff (sinh_pos_iff.mpr hy).ne').mpr h.2)
      (fun h => (eq_div_iff (sinh_pos_iff.mpr hy).ne').mpr h.2)
  have hs : sin w.re ^ 2 = sin (angle w.im) ^ 2 := by
    rw [sin_sq, sin_sq]
    rcases h₁ with h|h <;> simp [h]
  have h₂ : w.re = abscissa w.im := by
    apply (sq_eq_sq₀ hx.le (abscissa_pos hy).le).mp
    unfold abscissa
    rw [mul_pow, ← hs, mul_comm, ← mul_pow]
    rcases hh with h|h <;> simp [h.1]


  have he : sin (gap w.im) = 0 := by
    rw [gap, ← h₂, sin_sub, sub_eq_zero]
    unfold abscissa at h₂
    rw [cos_angle hy]
    apply mul_right_cancel₀ (mul_ne_zero (sinh_pos_iff.mpr hy).ne' (cosh_pos w.im).ne')
    rw [show sin w.re * (w.im / sinh w.im) * (sinh w.im * cosh w.im) =
        (sin w.re * cosh w.im) * w.im from by
          rw [← mul_assoc, mul_assoc (sin w.re), div_mul_cancel₀ _ (sinh_pos_iff.mpr hy).ne']
          ring,
      show cos w.re * sin (angle w.im) * (sinh w.im * cosh w.im) =
        (cos w.re * sinh w.im) * (cosh w.im * sin (angle w.im)) by ring, ← h₂]
    rcases hh with h|h <;> rw [h.1, h.2] <;> ring
  obtain ⟨j, hj⟩ := sin_eq_zero_iff.mp he
  have hj' : 0 < (j : ℝ) :=
    pos_of_mul_pos_left (hj.symm ▸ gap_pos hy : 0 < (j : ℝ) * π) pi_pos.le
  exact ⟨h₂, j, Int.add_one_le_of_lt (by exact_mod_cast hj'), hj.symm⟩


theorem isFirstRoot_of_gap {z : ℂ} (hy : 0 < z.im) (hx : z.re = abscissa z.im)
    (hg : gap z.im = π) : IsFirstRoot z := by
  refine ⟨(abscissa_pos hy).trans_eq hx.symm, hy, ?_, ?_⟩
  · have hz : z.re = π + angle z.im := by
      unfold gap at hg
      linarith
    apply Complex.ext
    · rw [re_sin, Complex.neg_re, hz, add_comm, sin_add_pi, neg_mul, mul_comm, ← abscissa,
        ← hx, add_comm, ← hz]
    · rw [im_sin, Complex.neg_im, hz, add_comm, cos_add_pi, cos_angle hy, neg_mul,
        div_mul_cancel₀ _ (sinh_pos_iff.mpr hy).ne']
  · intro w hw hw' he
    obtain ⟨_, j, hj, hj'⟩ := IsRoot.coordinates (Or.inr he) hw hw'
    apply (gap_strictMono.le_iff_le hy hw').mp
    rw [hg, hj']
    exact le_mul_of_one_le_left pi_pos.le (by exact_mod_cast hj)

structure LeadingPair (z : ℂ) (τ : ℝ) : Prop where
  root : IsFirstRoot z
  upper : z.im < τ
  only : ∀ w : ℂ, 0 < w.im → w.im ≤ τ → IsRoot w → w = z ∨ w = -conj z

theorem exists_leading_pair : ∃ z τ, LeadingPair z τ := by
  obtain ⟨y, hy, he⟩ := exists_height (le_refl π)
  obtain ⟨τ, hτ, hτe⟩ := exists_height (show π ≤ 3 * π / 2 by linarith [pi_pos])
  let z : ℂ := ⟨abscissa y, y⟩
  have hz : IsFirstRoot z := isFirstRoot_of_gap hy rfl he
  have hu : y < τ := (gap_strictMono.lt_iff_lt hy hτ).mp (by linarith [pi_pos])
  have unique : ∀ w : ℂ, 0 < w.re → 0 < w.im → w.im ≤ τ → IsRoot w → w = z := by
    intro w hx hw ht hr
    obtain ⟨hx', j, hj, he'⟩ := hr.coordinates hx hw
    have hm : gap w.im ≤ gap τ := gap_strictMono.monotoneOn hw hτ ht
    have hj' : (j : ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith [pi_pos]) pi_pos.le
    have hj'' : j = 1 := by
      have : j < 2 := by exact_mod_cast hj'
      omega
    rw [hj'', Int.cast_one, one_mul] at he'
    have hi := gap_strictMono.injOn hw hy (he'.trans he.symm)
    exact Complex.ext (hx'.trans (congrArg abscissa hi)) hi
  refine ⟨z, τ, hz, hu, ?_⟩
  intro w hw ht hr
  rcases (hr.nonvertical hw).lt_or_gt with ha|ha
  · have h := unique (-conj w) (by simpa) (by simpa) (by simpa) hr.mirror
    exact Or.inr (by rw [← h]; simp)
  · exact Or.inl (unique w ha hw ht hr)

end HeineShephard.Poles

