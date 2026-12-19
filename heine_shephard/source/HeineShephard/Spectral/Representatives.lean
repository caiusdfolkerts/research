module

public import HeineShephard.Spectral.Pair

/-! Pointwise representatives obtained from the two equations. The
truncations retain the values at the endpoints. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace HeineShephard.Spectral

def canonical (q r : ℝ) (u v : ℝ → ℝ) :=
  truncate (-r) r (q⁻¹ • conv (conv v v) u)

structure UnitEquation (q r : ℝ) (u v : ℝ → ℝ) : Prop where
  unit : UnitProfile r u
  shape : Unimodal 0 u
  support : ∀ x ∉ Icc (-r) r, u x = 0
  continuous : ContinuousOn u (Icc (-r) r)
  equation : ∀ x ∈ Icc (-r) r, conv (conv v v) u x = q * u x

variable {q r a : ℝ} {u v : ℝ → ℝ}

theorem Unimodal.smul (hu : Unimodal r u) (hq : 0 ≤ q) : Unimodal r (q • u) :=
  ⟨fun _ => mul_nonneg hq (hu.nonneg _),
    fun _ _ h => mul_le_mul_of_nonneg_left (hu.compare _ _ h) hq⟩

theorem canonical_value {x : ℝ} (hx : x ∈ Icc (-r) r) :
    canonical q r u v x = q⁻¹ * conv (conv v v) u x := by
  rw [canonical,truncate,indicator_of_mem hx]
  rfl

theorem AeUnitEquation.canonical_ae (hu : AeUnitEquation q r u v) (hq : 0 < q) :
    canonical q r u v =ᵐ[volume] u := by
  filter_upwards [hu.equation,hu.window.supp] with x hx hs
  by_cases hm : x ∈ Icc (-r) r
  · rw [canonical_value hm,hx hm,inv_mul_cancel_left₀ hq.ne']
  · rw [canonical,truncate,indicator_of_notMem hm,hs hm]

theorem AeUnitEquation.shaped (hu : AeUnitEquation q r u v) (hv : AeUnitEquation q a v u)
    (hq : 0 < q) : Unimodal 0 (canonical q r u v) := by
  have hx := hv.decreasing.convolve hv.decreasing hv.window.mem hv.window.mem
  rw [zero_add] at hx
  have hy := hx.ae.convolve hu.decreasing (hv.window.convolve hv.window).mem hu.window.mem
  rw [zero_add] at hy
  exact (hy.smul (inv_nonneg.mpr hq.le)).truncate (by ring)

theorem AeUnitEquation.pointwise (hu : AeUnitEquation q r u v) (hv : AeUnitEquation q a v u)
    (hq : 0 < q) :
    UnitEquation q r (canonical q r u v) (canonical q a v u) := by
  have he := hu.canonical_ae hq
  have hf := hv.canonical_ae hq
  have hm := hu.shaped hv hq
  refine ⟨⟨hu.window.mem.ae_eq he.symm,hm.ae.nonneg,?_,(ae_sqNorm he).trans hu.norm⟩,
    hm,?_,?_,?_⟩
  · exact Eventually.of_forall fun _ hx => indicator_of_notMem hx _
  · exact fun _ hx => indicator_of_notMem hx _
  · have hc := conv_continuous (hv.window.convolve hv.window).mem hu.window.mem
    exact (continuous_const.mul hc).continuousOn.congr (fun _ hx => canonical_value hx)
  intro x hx
  rw [conv_congr hf hf,conv_congr (EventuallyEq.refl _ _) he,canonical_value hx,
    mul_inv_cancel_left₀ hq.ne']

theorem UnitEquation.integrated (hu : UnitEquation q r u v) (hv : UnitEquation q a v u) :
    sqNorm (conv u v) = q := by
  have hx := unit_mem hu.unit
  have hy := unit_mem hv.unit
  rw [← product_self,hx.even_inner hy hx hv.shape.ae.even]
  have he : product (conv (conv v v) u) u = q * sqNorm u := by
    unfold product sqNorm
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hm : x ∈ Icc (-r) r
    · rw [hu.equation x hm]
      ring
    · simp [hu.support x hm]
  rw [he,show sqNorm u = 1 from hu.unit.2.2.2,mul_one]

theorem optimal_pointwise (s : SymbolLaws) (b : BaseTransform) {L : ℝ} (hL : regime L) :
    ∃ h ∈ search L, ∃ f : Signal L, Principal h f ∧ objective L h = lam (L/2) ∧
      ∃ u v, u =ᵐ[volume] normalize (translate (L/2) f.val) ∧
      v =ᵐ[volume] normalize (profile h) ∧ 0 < lam (L/2) ∧
      UnitEquation (lam (L/2)) (L/2) u v ∧ UnitEquation (lam (L/2)) 1 v u := by
  obtain ⟨h,hh,f,hf,he,hq,hu,hv⟩ := optimal_equations s b hL
  have hu' := hu.normalize_pair hv
  have hv' := hv.normalize_pair hu
  exact ⟨h,hh,f,hf,he,_,_,hu'.canonical_ae hq,hv'.canonical_ae hq,hq,
    hu'.pointwise hv' hq,hv'.pointwise hu' hq⟩

end HeineShephard.Spectral
