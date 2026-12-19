module

public import HeineShephard.Operator.Attainment
public import HeineShephard.Operator.Modulus
public import HeineShephard.Operator.Superlevels

/-!
# Symmetric decreasing maximizing pairs for all positive aspect ratios

This records the unrestricted rearrangement step in §5.4 and the two
Euler equations. It also gives strictly positive and strictly decreasing
representatives for all positive interval lengths. The additional large-r
claims in Lemma 5.6 concern uniqueness on a ball and analyticity in h.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

namespace Joint

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem equation (ha : 0 < a) (hb : 0 < b) (hf : UnitProfile a f) (hg : UnitProfile b g)
    (hfm : AeUnimodal 0 f) (hgm : AeUnimodal 0 g) (he : sqNorm (conv f g) = Λ a b) :
    AeUnitEquation (Λ a b) a f g := by
  have hF := unit_mem hf
  have hG := unit_mem hg
  have hz := ((hG.convolve hG).convolve hF).mem
  let z := compress (-a) a (conv (conv g g) f) hz
  have hpair (y : Band (-a) a) : ⟪z,y⟫ = product (conv f g) (conv y.val g) := by
    rw [hF.even_inner hG y.window hgm.even]
    exact compress_inner hz y
  have h₁ : ⟪z,hF.wrap⟫ = Λ a b := by
    rw [hpair,conv_congr hF.coe_wrap (EventuallyEq.refl _ _),product_self,he]
  have h₂ : ‖z‖^2 ≤ Λ a b ^ 2 := by
    have h := product_bound (hF.convolve hG).mem (z.window.convolve hG).mem
    rw [← hpair,real_inner_self_eq_norm_sq,he] at h
    have hi := Scaling.conv_le_Λ ha hb z.window hG
    rw [Band.norm_sq,show sqNorm g = 1 from hg.2.2.2,mul_one] at hi
    have hk := h.trans (mul_le_mul_of_nonneg_left hi (Scaling.Λ_nonneg ha hb))
    by_cases h₀ : z = 0
    · simp [h₀,sq_nonneg]
    apply le_of_mul_le_mul_right _ (show 0 < ‖z‖^2 by positivity)
    exact (by rw [← sq]; exact hk.trans_eq (by ring))
  have heq : z = Λ a b • hF.wrap := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real,real_inner_smul_right z hF.wrap (Λ a b),h₁,
      norm_smul (Λ a b) hF.wrap,Real.norm_eq_abs,mul_pow,sq_abs,
      hF.sq_wrap,show sqNorm f = 1 from hf.2.2.2]
    linarith
  have h := compress_ae (-a) a hz
  rw [show compress (-a) a _ hz = _ from heq] at h
  refine ⟨hF,hfm,hf.2.2.2,?_⟩
  filter_upwards [h,Lp.coeFn_smul (Λ a b) hF.wrap.val,hF.coe_wrap] with x hx hy hw hmem
  have hu : (Λ a b • hF.wrap.val : L2R) x = conv (conv g g) f x :=
    hx.trans (Set.indicator_of_mem hmem _)
  exact hu.symm.trans (hy.trans (congrArg (Λ a b * ·) hw))

theorem equations (ha : 0 < a) (hb : 0 < b) :
    ∃ f g, UnitEquation (Λ a b) a f g ∧ UnitEquation (Λ a b) b g f := by
  obtain ⟨f,g,hf,hg,hfm,hgm,he⟩ := attainment ha hb
  have h₁ := equation ha hb hf hg hfm hgm he
  have h₂ := equation hb ha hg hf hgm hfm (by rwa [conv_comm,Scaling.Λ_symm b a])
  rw [Scaling.Λ_symm b a] at h₂
  have hq := Scaling.Λ_pos ha hb
  exact ⟨_,_,h₁.pointwise h₂ hq,h₂.pointwise h₁ hq⟩

end Joint

/-- Both intervals in (5.1) may have arbitrary positive half-lengths. -/
theorem extremal_profiles {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ f g, UnitEquation (Λ a b) a f g ∧ UnitEquation (Λ a b) b g f ∧
      sqNorm (conv f g) = Λ a b ∧ Function.Even f ∧ Function.Even g ∧
      StrictAntiOn f (Icc 0 a) ∧ StrictAntiOn g (Icc 0 b) ∧
      (∀ x ∈ Icc (-a) a, 0 < f x) ∧ (∀ x ∈ Icc (-b) b, 0 < g x) := by
  obtain ⟨f,g,hf,hg⟩ := Joint.equations ha hb
  have hq := Scaling.Λ_pos ha hb
  exact ⟨f,g,hf,hg,hf.integrated hg,hf.shape.even,hg.shape.even,hf.strict hg hq hb,
    hg.strict hf hq ha,hf.positive hg hq,hg.positive hf hq⟩

/-- The rearranged maximizing pair exists for every r > 0. -/
theorem maximizing_pair_all {r : ℝ} (hr : 0 < r) : ∃ u v, MaximizingPair r u v := by
  obtain ⟨u,v,hu,hv⟩ := Joint.equations hr zero_lt_one
  exact ⟨u,v,maximizing_pair hr (Scaling.Λ_pos hr zero_lt_one) hu hv⟩


theorem objective_bound_all {r : ℝ} (hr : 0 < r) (h : H) :
    objective (2*r) h ≤ lam r := by
  have hp := centered_peak (show 0 < 2*r by positivity) h
  rw [show 2*r/2 = r by ring] at hp
  rw [objective,div_le_iff₀ (by positivity)]
  apply hp.2
  rintro _ ⟨f,hf,hn,rfl⟩
  rw [div_le_iff₀ hn]
  have hi := Scaling.conv_le_Λ hr zero_lt_one hf (profile_window h)
  rw [profile_sq] at hi
  exact hi.trans_eq (by unfold lam; ring)

/-- For every r, the fixed-mean objective has the same maximum as
(5.1). A single profile h attains that maximum, yields the normalized
short function, and has the long function as an actual top eigenfunction. -/
theorem maximizing_objective_all {r : ℝ} (hr : 0 < r) :
    ∃ h : H, objective (2*r) h = lam r ∧
      (∀ k : H, objective (2*r) k ≤ objective (2*r) h) ∧
      IsGreatest (compressedEigenvalues r (profile h)) (peak (2*r) h) ∧
      ∃ f g, MaximizingPair r f g ∧ normalize (profile h) =ᵐ[volume] g ∧
        ∀ x ∈ Icc (-r) r, conv (conv (profile h) (profile h)) f x = peak (2*r) h * f x := by
  obtain ⟨f,g,hm⟩ := maximizing_pair_all hr
  have hq : 0 < lam r := Scaling.Λ_pos hr zero_lt_one
  have hg := hm.short.unit
  have hf := hm.long.unit
  have hv := unit_young (L := 2*r)
    (show UnitProfile (2*r/2) f by rwa [show 2*r/2 = r by ring]) hg
  have ht : sqNorm (conv f g) = lam r := hm.attained
  have hp : 0 < ∫ x, g x := by
    have h₀ := integral_nonneg_of_ae hg.2.1
    exact lt_of_le_of_ne h₀ fun h => by rw [ht,← h] at hv; linarith
  obtain ⟨h,c,hc,hs,-⟩ := scaled_profile hg hm.short.shape.ae.even hp.ne'
  have hc₀ : 0 < c := by
    have hm' := integral_congr_ae hc
    simp only [profile_mean,Pi.smul_apply,smul_eq_mul,integral_const_mul] at hm'
    exact pos_of_mul_pos_left (hm' ▸ Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)) hp.le
  have hn : normalize (profile h) =ᵐ[volume] g := by
    filter_upwards [hc] with x hx
    simp only [normalize,Pi.smul_apply,smul_eq_mul,profile_sq,← hs,
      Real.sqrt_sq hc₀.le,hx,inv_mul_cancel_left₀ hc₀.ne']
  have he (x : ℝ) (hx : x ∈ Icc (-r) r) :
      conv (conv (profile h) (profile h)) f x = lam r * (1 + ‖h‖^2) * f x := by
    rw [conv_congr hc hc,conv_scale_left,conv_scale_right,conv_scale_left,conv_scale_left]
    simp only [Pi.smul_apply,smul_eq_mul,hm.long.equation x hx,← hs]
    ring
  have htop := centered_top_all (show 0 < 2*r by positivity) h
  rw [show 2*r/2 = r by ring] at htop
  have hlow : lam r * (1 + ‖h‖^2) ≤ peak (2*r) h := by
    apply htop.2
    exact ⟨f,unit_mem hf,by rw [show sqNorm f = 1 from hf.2.2.2]; norm_num,
      Eventually.of_forall he⟩
  have hval : objective (2*r) h = lam r :=
    le_antisymm (objective_bound_all hr h) ((le_div_iff₀ (by positivity)).mpr hlow)
  refine ⟨h,hval,fun k => (objective_bound_all hr k).trans_eq hval.symm,
    htop,f,g,hm,hn,fun x hx => ?_⟩
  rw [he x hx,show peak (2*r) h = _ from (div_eq_iff (by positivity)).mp hval]

theorem objective_maximum_all {r : ℝ} (hr : 0 < r) :
    IsGreatest (Set.range (objective (2*r))) (lam r) := by
  obtain ⟨h,hv,-⟩ := maximizing_objective_all hr
  exact ⟨⟨h,hv⟩,by rintro _ ⟨k,rfl⟩; exact objective_bound_all hr k⟩

end HeineShephard.Spectral
