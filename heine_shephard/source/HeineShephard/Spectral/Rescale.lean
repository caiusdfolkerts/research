module

public import HeineShephard.Spectral.Symmetrize

/-! A favorable nonnegative unit pair produces a mean-normalized
short profile close to the constant. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {f g : ℝ → ℝ} {h : H}

theorem zero_profile : profile 0 =ᵐ[volume] uniform := by
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))] with x hx
  change uniform x + (0:L2R) x = _
  rw [hx,Pi.zero_apply,add_zero]

theorem uniform_mean : (∫ x, uniform x) = Real.sqrt 2 :=
  (integral_congr_ae zero_profile.symm).trans (profile_mean 0)

theorem uniform_even (x : ℝ) : uniform (-x) = uniform x := by
  have he : -x ∈ box ↔ x ∈ box := by simp only [box,mem_Icc]; grind
  by_cases hx : x ∈ box
  · simp [uniform,hx,he.mpr hx]
  · simp [uniform,hx,mt he.mp hx]

theorem perturbation_of_zero_mean (hg : Window (-1) 1 g)
    (he : ∀ᵐ x : ℝ, g (-x) = g x) (hm : (∫ x, g x) = 0) :
    ∃ h : H, h.val =ᵐ[volume] g := by
  let u := hg.wrap.val
  have hu : u =ᵐ[volume] g := hg.coe_wrap
  have hmem : u ∈ perturbations := by
    refine ⟨hg.wrap.window.supp,?_,?_⟩
    · apply Lp.ext
      have hr : ⇑(refl u) =ᵐ[volume] (fun x => u (-x)) :=
        Lp.coeFn_compMeasurePreserving u (volume.measurePreserving_neg)
      filter_upwards [hr,he,ae_negate hu,hu] with x hr' he' h₁ h₂
      exact hr'.trans (h₁.trans (he'.trans h₂.symm))
    · rw [ones,L2.inner_indicatorConstLp_one box_measurable box_finite]
      change (∫ x in Icc (-1:ℝ) 1, hg.wrap.val x) = 0
      rw [
        setIntegral_eq_integral_of_ae_compl_eq_zero hg.wrap.window.supp,integral_congr_ae hu,hm]
  exact ⟨⟨u,hmem⟩,hu⟩

theorem short_of_mean (hg : Window (-1) 1 g)
    (he : ∀ᵐ x : ℝ, g (-x) = g x) (hm : (∫ x, g x) = Real.sqrt 2) :
    ∃ h : H, profile h =ᵐ[volume] g := by
  have hd := hg.diff uniform_window
  have h₁ : ∀ᵐ x : ℝ, g (-x)-uniform (-x) = g x-uniform x := by
    filter_upwards [he] with x hx
    rw [hx,uniform_even]
  have h₂ : (∫ x, g x - uniform x) = 0 := by
    rw [integral_sub hg.integrable uniform_window.integrable,uniform_mean,hm,sub_self]
  obtain ⟨h,hh⟩ := perturbation_of_zero_mean hd h₁ h₂
  refine ⟨h,?_⟩
  filter_upwards [hh] with x hx
  rw [profile,hx,add_sub_cancel]

theorem scaled_profile (hg : UnitProfile 1 g)
    (he : ∀ᵐ x : ℝ, g (-x) = g x) (hm : (∫ x, g x) ≠ 0) :
    ∃ h : H, ∃ c : ℝ, profile h =ᵐ[volume] c • g ∧
      c^2 = 1 + ‖h‖^2 ∧ c^2 * (∫ x, g x)^2 = 2 := by
  let c := Real.sqrt 2 / (∫ x, g x)
  have h₁ : ∀ᵐ x : ℝ, c * g (-x) = c * g x := he.mono (fun _ hx => by rw [hx])
  have h₂ : (∫ x, c * g x) = Real.sqrt 2 := by rw [integral_const_mul,div_mul_cancel₀ _ hm]
  obtain ⟨h,hh⟩ := short_of_mean ((unit_mem hg).scale c) h₁ h₂
  change profile h =ᵐ[volume] c • g at hh
  refine ⟨h,c,hh,?_,?_⟩
  · have heq := ae_sqNorm hh
    rw [profile_sq,sqNorm_scale,show sqNorm g = 1 from hg.2.2.2,mul_one] at heq
    exact heq.symm
  · rw [← mul_pow,div_mul_cancel₀ _ hm,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem unit_young (hf : UnitProfile (L/2) f) (hg : UnitProfile 1 g) :
    sqNorm (conv f g) ≤ (∫ x : ℝ, g x)^2 := by
  have hh := (unit_mem hf).young (unit_mem hg)
  have he : (∫ x : ℝ, |g x|) = ∫ x : ℝ, g x :=
    integral_congr_ae (hg.2.1.mono fun _ hx => abs_of_nonneg hx)
  rwa [he,show sqNorm f = 1 from hf.2.2.2,one_mul] at hh
end HeineShephard.Spectral
