module

public import HeineShephard.Operator.WeakPair

/-!
# Interval averages detect a monotone limit off the origin

On each side of the origin, monotonicity bounds every evaluation between
two adjacent interval averages. The value at the origin is unnecessary
for convergence of the squared integral.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace HeineShephard.Spectral.Joint

variable {p : ℝ → ℝ} {P : ℕ → ℝ → ℝ} {s t c ε : ℝ}

theorem integral_lower (hp : Continuous p) (hst : s < t) (hl : ∀ x ∈ Icc s t, c ≤ p x) :
    (t-s)*c ≤ ∫ x in Icc s t, p x := by
  have h := setIntegral_mono_on (integrableOn_const (C := c) measure_Icc_lt_top.ne)
    (hp.integrableOn_Icc (μ := volume)) measurableSet_Icc hl
  rwa [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hst.le] at h

theorem integral_upper (hp : Continuous p) (hst : s < t) (hl : ∀ x ∈ Icc s t, p x ≤ c) :
    (∫ x in Icc s t, p x) ≤ (t-s)*c := by
  have h := setIntegral_mono_on (hp.integrableOn_Icc (μ := volume))
    (integrableOn_const (C := c) measure_Icc_lt_top.ne) measurableSet_Icc hl
  rwa [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hst.le] at h

theorem close_integrals (hp : Continuous p) (hst : s < t) (hε : 0 < ε)
    (hl : ∀ x ∈ Icc s t, dist (p x) c < ε/2)
    (h : Tendsto (fun n => ∫ x in Icc s t, P n x) atTop (𝓝 (∫ x in Icc s t, p x))) :
    ∀ᶠ n in atTop, (t-s)*(c-ε) < (∫ x in Icc s t, P n x) ∧
      (∫ x in Icc s t, P n x) < (t-s)*(c+ε) := by
  simp only [Real.dist_eq,abs_lt] at hl
  have h₁ : (t-s)*(c-ε) < ∫ x in Icc s t, p x :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith : c-ε < c-ε/2) (sub_pos.mpr hst))
      (integral_lower hp hst (fun x hx => by linarith [(hl x hx).1]))
  have h₂ : (∫ x in Icc s t, p x) < (t-s)*(c+ε) :=
    lt_of_le_of_lt (integral_upper hp hst
      (fun x hx => by linarith [(hl x hx).2] : ∀ x ∈ Icc s t, p x ≤ c+ε/2))
      (mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hst))
  exact (h.eventually (lt_mem_nhds h₁)).and (h.eventually (gt_mem_nhds h₂))

theorem off_origin (hp : Continuous p) (hc : ∀ n, Continuous (P n))
    (hm : ∀ n, Unimodal 0 (P n))
    (h : ∀ s t, Tendsto (fun n => ∫ x in Icc s t, P n x) atTop (𝓝 (∫ x in Icc s t, p x)))
    {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun n => P n x) atTop (𝓝 (p x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨ρ,hρ,hnear⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := x))
    (ε/2) (by positivity)
  let δ := min (ρ/2) |x|
  have hd : 0 < δ := lt_min (by positivity) (abs_pos.mpr hx)
  have hdρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdx : δ ≤ |x| := min_le_right _ _
  have hu : x < x+δ := by linarith
  have hl : x-δ < x := by linarith
  have hright := close_integrals (c := p x) hp hu hε (fun y hy => hnear (by
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩)) (h _ _)
  have hleft := close_integrals (c := p x) hp hl hε (fun y hy => hnear (by
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩)) (h _ _)
  filter_upwards [hright,hleft] with n hr hlft
  have lower {s t : ℝ} (hst : s < t)
      (h₁ : (t-s)*(p x-ε) < ∫ y in Icc s t, P n y)
      (h₂ : ∀ y ∈ Icc s t, |x| ≤ |y|) : p x - ε < P n x := by
    refine lt_of_mul_lt_mul_left (lt_of_lt_of_le h₁ (integral_upper (hc n) hst ?_)) ?_
    · exact fun y hy => (hm n).compare _ _ (by simpa only [sub_zero,sq_le_sq] using h₂ y hy)
    · exact (sub_pos.mpr hst).le
  have upper {s t : ℝ} (hst : s < t)
      (h₁ : (∫ y in Icc s t, P n y) < (t-s)*(p x+ε))
      (h₂ : ∀ y ∈ Icc s t, |y| ≤ |x|) : P n x < p x + ε := by
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt (integral_lower (hc n) hst ?_) h₁) ?_
    · exact fun y hy => (hm n).compare _ _ (by simpa only [sub_zero,sq_le_sq] using h₂ y hy)
    · exact (sub_pos.mpr hst).le
  rw [Real.dist_eq,abs_lt]
  rcases le_total 0 x with hx | hx
  · have hx' := abs_of_nonneg hx
    have h₁ := lower hu hr.1 (fun y hy => by linarith [hy.1,le_abs_self y])
    have h₂ := upper hl hlft.2 (fun y hy => abs_le.mpr
      ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    constructor <;> linarith
  · have hx' := abs_of_nonpos hx
    have h₁ := lower hl hlft.1 (fun y hy => by linarith [hy.2,neg_le_abs y])
    have h₂ := upper hu hr.2 (fun y hy => abs_le.mpr
      ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    constructor <;> linarith

end HeineShephard.Spectral.Joint
