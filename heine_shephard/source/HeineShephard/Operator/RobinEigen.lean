module

public import HeineShephard.Operator.RobinDifferentiation

/-!
# Eigenfunctions of the compressed comparison operator

An L² eigenfunction has a representative solving the classical Robin
problem on the closed window. The exceptional value 1/s² is excluded
by applying the Green equation twice on the interior.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HeineShephard.Spectral.Robin

structure Eigen (r s t : ℝ) (f : ℝ → ℝ) : Prop where
  window : Window (-r) r f
  nonzero : 0 < sqNorm f
  equation : compression r s f =ᵐ[volume] t • f

structure Problem (r s d : ℝ) (u v : ℝ → ℝ) : Prop where
  first : ∀ x ∈ Icc (-r) r, HasDerivAt u (v x) x
  second : ∀ x ∈ Icc (-r) r, HasDerivAt v (d * u x) x
  left : s * v (-r) = u (-r)
  right : s * v r = -u r

variable {r s t d : ℝ} {f g u v : ℝ → ℝ}

theorem equation_iff (hs : 0 < s) (hf : Window (-r) r f) :
    compression r s f =ᵐ[volume] t • f ↔
      ∀ᵐ x, x ∈ Icc (-r) r → response r s f x = (1-s^2*t)*f x := by
  constructor
  · intro he
    filter_upwards [compression_eq hf s,he] with x hx ht hm
    have hi := hx.symm.trans ht
    rw [truncate,indicator_of_mem hm,multiplier,conv_eq hf s hm,Pi.smul_apply,smul_eq_mul,
      div_eq_iff (by positivity)] at hi
    linarith
  intro he
  filter_upwards [compression_eq hf s,he,hf.supp] with x hx ht h₀
  rw [hx,truncate,Pi.smul_apply,smul_eq_mul]
  by_cases hm : x ∈ Icc (-r) r
  · rw [indicator_of_mem hm,multiplier,conv_eq hf s hm,ht hm,div_eq_iff (by positivity)]
    ring
  simp [hm,h₀ hm]

theorem zero_derivative (hc : Continuous f)
    (hd : ∀ᵐ x, HasDerivAt f (g x) x)
    (hz : ∀ᵐ x, x ∈ Ioo (-r) r → f x = 0) :
    ∀ᵐ x, x ∈ Ioo (-r) r → g x = 0 := by
  have he : EqOn f (fun _ => 0) (Ioo (-r) r) :=
    Measure.eqOn_open_of_ae_eq (μ := volume)
      ((ae_restrict_iff' measurableSet_Ioo).mpr hz) isOpen_Ioo
      hc.continuousOn continuousOn_const
  filter_upwards [hd] with x hx hm
  apply hx.unique
  apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hm] with y hy
  exact he hy

theorem nonzero_of_window (hf : Window (-r) r f) (hn : 0 < sqNorm f) :
    ¬ (∀ᵐ x, x ∈ Ioo (-r) r → f x = 0) := by
  intro hz
  have h₁ : ∀ᵐ x : ℝ, x ≠ -r := by simp [ae_iff]
  have h₂ : ∀ᵐ x : ℝ, x ≠ r := by simp [ae_iff]
  have he : f =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hz,hf.supp,h₁,h₂] with x hx ho hl hr
    by_cases hm : x ∈ Icc (-r) r
    · exact hx ⟨lt_of_le_of_ne hm.1 hl.symm,lt_of_le_of_ne hm.2 hr⟩
    exact ho hm
  rw [ae_sqNorm he] at hn
  simp [sqNorm] at hn

theorem Eigen.exceptional (he : Eigen r s t f) (hs : 0 < s) : 1-s^2*t ≠ 0 := by
  intro hz
  have hf := he.window.integrable.locallyIntegrable
  have h₀ := (equation_iff hs he.window).mp he.equation
  have h₁ : ∀ᵐ x, x ∈ Ioo (-r) r → response r s f x = 0 := by
    filter_upwards [h₀] with x hx hm
    rw [hx (Ioo_subset_Icc_self hm),hz,zero_mul]
  have hd := green_equation_ae hs hf r
  have h₂ := zero_derivative (continuous_response hf r s) (hd.mono fun _ h => h.1) h₁
  have h₃ := zero_derivative (continuous_rate hf r s) (hd.mono fun _ h => h.2) h₂
  apply nonzero_of_window he.window he.nonzero
  filter_upwards [h₁,h₃] with x hx hy hm
  have h := hy hm
  rw [hx hm,zero_sub,div_eq_zero_iff] at h
  exact neg_eq_zero.mp (h.resolve_right (by positivity))

theorem Eigen.regularity (he : Eigen r s t f) (hs : 0 < s) :
    ∃ u v, Problem r s (-t/(1-s^2*t)) u v ∧
      (∀ᵐ x, x ∈ Icc (-r) r → u x = f x) ∧ ∃ x ∈ Ioo (-r) r, u x ≠ 0 := by
  let q := 1-s^2*t
  have hq : q ≠ 0 := he.exceptional hs
  let g := fun x => response r s f x / q
  let u := fun x => response r s g x / q
  let v := fun x => rate r s g x / q
  have hg : Continuous g :=
    (continuous_response he.window.integrable.locallyIntegrable r s).div_const q
  have ha : ∀ᵐ x, x ∈ Icc (-r) r → g x = f x := by
    filter_upwards [(equation_iff hs he.window).mp he.equation] with x hx hm
    exact (div_eq_iff hq).mpr ((hx hm).trans (mul_comm _ _))
  have hu (x : ℝ) (hx : x ∈ Icc (-r) r) : u x = g x :=
    congrArg (· / q) (response_congr ha s hx)
  have hh : ∀ᵐ x, x ∈ Icc (-r) r → u x = f x :=
    ha.mono fun x hx hm => (hu x hm).trans (hx hm)
  refine ⟨u,v,?_,hh,?_⟩
  · constructor
    · exact fun x _ => (green_equation_continuous hs hg r x).1.div_const q
    · intro x hx
      have h := (green_equation_continuous hs hg r x).2.div_const q
      rw [← hu x hx] at h
      have hid : (response r s g x - u x) / s^2 / q = -t/q*u x := by
        dsimp only [u]
        field_simp
        unfold q
        ring
      rw [hid] at h
      exact h
    · dsimp only [u,v]
      rw [← mul_div_assoc,left_condition hs]
    · dsimp only [u,v]
      rw [← mul_div_assoc,right_condition hs,neg_div]
  by_contra! h
  apply nonzero_of_window he.window he.nonzero
  filter_upwards [hh] with x hx hm
  exact (hx (Ioo_subset_Icc_self hm)).symm.trans (h x hm)

end HeineShephard.Spectral.Robin
