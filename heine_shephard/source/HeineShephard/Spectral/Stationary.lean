module

public import HeineShephard.Spectral.ShortOperator

/-! The restriction to decreasing profiles entails no loss. The
operator image supplies a feasible direction, and testing it forces
the residual of the short Euler equation to vanish. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {h d : H} {f : Signal L} {P : Short}

theorem ShortImage.residual (hp : ShortImage h f P) (hf : Principal h f)
    {c : ℝ} (hd : perturbBand d = P - c • short h) :
    (slope h d f - 2 * objective L h * ⟪h,d⟫) * ‖f‖^2 =
      2 * ‖P - shortValue h f • short h‖^2 := by
  let z := P - shortValue h f • short h
  have hu : ⟪z,short h⟫ = 0 := hp.orthogonal hf
  have hv (r : ℝ) : ⟪z,P - r • short h⟫ = ⟪z,P⟫ := by
    rw [inner_sub_right,real_inner_smul_right z (short h) r,hu,mul_zero,sub_zero]
  rw [hp.variation_eq hf,hd,← real_inner_self_eq_norm_sq]
  exact congrArg (fun x => 2*x) ((hv c).trans (hv (shortValue h f)).symm)

theorem RestrictedMaximum.short_eigen (hm : RestrictedMaximum L h) (hf : Principal h f)
    (s : SymbolLaws) (b : BaseTransform) (hL : large L)
    (hp : ShortImage h f P) (hu : AeUnimodal 0 P.val) :
    P = shortValue h f • short h := by
  obtain ⟨d,c,hd⟩ := short_direction h hu
  have hx := hm.test hf s b hL d (short_entry hm.decreasing hu hd)
  have hy := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg ‖f‖)
  rw [hp.residual hf hd] at hy
  by_contra he
  have hz := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))
  exact hy.not_gt (mul_pos (by norm_num) hz)

theorem ShortImage.vanishing (hp : ShortImage h f P) (hf : Principal h f)
    (he : P = shortValue h f • short h) (d : H) : tangent h d f = 0 := by
  have hx := hp.variation_eq hf d
  rw [he,sub_self,inner_zero_left,mul_zero] at hx
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf.nonzero)
  rw [tangent,(mul_eq_zero.mp hx).resolve_right hn,zero_div]

theorem RestrictedMaximum.full (hm : RestrictedMaximum L h) (hf : Principal h f)
    (s : SymbolLaws) (b : BaseTransform) (hL : regime L) :
    objective L h = lam (L/2) ∧
    (∀ᵐ x : ℝ, x ∈ Icc (-1:ℝ) 1 → shortOp h f x = shortValue h f * profile h x) := by
  have hu := hf.unimodal s b hL.large.long (hL.large.tiny hm.mem).small hm.decreasing
  obtain ⟨P,hp,hv⟩ := short_image_exists hm.decreasing hu
  have he := hm.short_eigen hf s b hL.large hp hv
  refine ⟨value_of_max s b hL.large hm.mem ?_,hp.equation he⟩
  intro k hk
  have hx := hf.objective_upper s b hL hm.mem hk
  rw [hp.vanishing hf he,add_zero] at hx
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hx

end HeineShephard.Spectral
