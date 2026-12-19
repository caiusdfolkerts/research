module

public import HeineShephard.Operator.Coupling

/-!
# Orthogonal projection and reduced resolvent

The projection P removes the principal vector f. We define R on the
whole long Hilbert space by zero on the principal direction and the
inverse of ℓI − A on its orthogonal complement. The variational equation
is stated for every test vector in the whole space.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H} {f u v : Signal L}

def offPrincipal (f : Signal L) : Signal L →L[ℝ] Signal L :=
  ContinuousLinearMap.id ℝ _ - (‖f‖^2)⁻¹ • ((innerSL ℝ f).smulRight f)

theorem offPrincipal_apply (f u : Signal L) :
    offPrincipal f u = u - (⟪f,u⟫ / ‖f‖^2) • f := by
  simp only [offPrincipal,sub_apply,ContinuousLinearMap.id_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    smul_smul,div_eq_inv_mul]

theorem offPrincipal_fix (hu : ⟪f,u⟫ = 0) : offPrincipal f u = u := by
  rw [offPrincipal_apply,hu,zero_div,zero_smul,sub_zero]

theorem offPrincipal_selfAdjoint (f u v : Signal L) :
    ⟪offPrincipal f u,v⟫ = ⟪u,offPrincipal f v⟫ := by
  rw [offPrincipal_apply,offPrincipal_apply,inner_sub_left,inner_sub_right,
    real_inner_smul_left f v _,real_inner_smul_right u f _,real_inner_comm f u]
  ring

theorem Principal.off_inner (hf : Principal h f) (u : Signal L) :
    ⟪f,offPrincipal f u⟫ = 0 := by
  rw [offPrincipal_apply,inner_sub_right,real_inner_smul_right f f _,real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hf.nonzero)),sub_self]

theorem Principal.off_J (hf : Principal h f) (u v : Signal L) :
    J L h (offPrincipal f u) v = J L h u v := by
  rw [offPrincipal_apply,map_sub (J L h),map_smul (J L h),sub_apply,smul_apply,
    hf.eigen,smul_zero,sub_zero]

theorem Principal.orthogonal_estimate (hf : Principal h f) (hL : long L) (hh : small h)
    (hu : ⟪f,u⟫ = 0) : B L h u u ≤ 2 * J L h u u := by
  have hs := hf.orthogonal_band hh hL hu
  have he := mul_le_mul_of_nonneg_right (hh.band_above hL) (sq_nonneg ‖u‖)
  rw [J_eq,real_inner_self_eq_norm_sq]
  linarith

def reduced (f : Signal L) (hL : long L) (hh : small h) : Signal L →L[ℝ] Signal L :=
  (offPrincipal f).comp (((solveEquiv symbol_laws base_transform hL hh).symm.toContinuousLinearMap).comp
    (Peak.riesz.toContinuousLinearMap.comp (offPrincipal f)))

theorem Principal.reduced_orthogonal (hf : Principal h f) (hL : long L) (hh : small h)
    (u : Signal L) : ⟪f,reduced f hL hh u⟫ = 0 := hf.off_inner _

theorem Principal.reduced_equation (hf : Principal h f) (hL : long L) (hh : small h)
    (u v : Signal L) :
    J L h (reduced f hL hh u) v = ⟪offPrincipal f u,v⟫ := by
  let S := solveEquiv symbol_laws base_transform hL hh
  let w := S.symm (Peak.riesz (offPrincipal f u))
  have he (y : Signal L) : J L h w y + mean L w * mean L y = ⟪offPrincipal f u,y⟫ := by
    rw [← corrected_eq,← solveEquiv_apply symbol_laws base_transform hL hh]
    exact congrArg (fun k : Signal L →L[ℝ] ℝ => k y) (S.apply_symm_apply _)
  have hm := he f
  rw [J_symm,hf.eigen,hf.normalized,real_inner_comm,hf.off_inner,zero_add,mul_one] at hm
  change J L h (offPrincipal f w) v = _
  rw [hf.off_J,← he,hm,zero_mul,add_zero]

theorem Principal.reduced_symmetric (hf : Principal h f) (hL : long L) (hh : small h)
    (u v : Signal L) : ⟪u,reduced f hL hh v⟫ = ⟪v,reduced f hL hh u⟫ := by
  have he (x y : Signal L) :
      J L h (reduced f hL hh x) (reduced f hL hh y) = ⟪x,reduced f hL hh y⟫ := by
    rw [hf.reduced_equation,offPrincipal_selfAdjoint,
      offPrincipal_fix (hf.reduced_orthogonal hL hh y)]
  rw [← he,← he v u,J_symm]

theorem Principal.reduced_unique (hf : Principal h f) (hL : long L) (hh : small h)
    (hu : ⟪f,u⟫ = 0) (he : ∀ y, J L h u y = ⟪offPrincipal f v,y⟫) :
    u = reduced f hL hh v := by
  have ho : ⟪f,u - reduced f hL hh v⟫ = 0 := by
    rw [inner_sub_right,hu,hf.reduced_orthogonal,sub_zero]
  have hq := (B_bound symbol_laws base_transform hL hh _).trans (hf.orthogonal_estimate hL hh ho)
  rw [map_sub (J L h),sub_apply,he,hf.reduced_equation,sub_self,mul_zero] at hq
  by_contra hn
  exact hq.not_gt (mul_pos hL.gap_pos (sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))))

theorem Principal.reduced_projected (hf : Principal h f) (hL : long L) (hh : small h)
    (v : Signal L) : reduced f hL hh (offPrincipal f v) = reduced f hL hh v := by
  apply hf.reduced_unique hL hh (hf.reduced_orthogonal _ _ _)
  intro y
  rw [hf.reduced_equation,offPrincipal_fix (hf.off_inner v)]

end HeineShephard.Spectral
