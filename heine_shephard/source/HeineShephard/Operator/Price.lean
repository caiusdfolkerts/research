module

public import HeineShephard.Operator.Inverse

/-!
# The mixed operator in the B-energy norm

A two-point polarization of the existing uniform quadratic estimate
controls the resolvent term, including its dependence on the direction.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {h : H} {f : Signal L}

theorem mixed_polarization (h d : H) (x y : Signal L) (t : ℝ) :
    variation h d (t • x + y) - variation h d (t • x - y) =
    8 * t * ⟪mixedOperator L h d x,y⟫ := by
  have hl (x y : Signal L) : ⟪t • x,y⟫ = t * ⟪x,y⟫ := real_inner_smul_left x y t
  have hr (x y : Signal L) : ⟪x,t • y⟫ = t * ⟪x,y⟫ := real_inner_smul_right x y t
  simp only [variation_mixed,map_add,map_sub,map_smul,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,hl,hr]
  rw [mixed_symmetry h d y x]
  ring

theorem mixed_form_bound (hL : long L) (hh : tiny h) (d : H)
    (x y : Signal L) (t : ℝ) :
    4 * t * ⟪mixedOperator L h d x,y⟫ ≤
      20000 * ‖d‖ * (t^2 * B L h x x + B L h y y) := by
  have hp := (le_abs_self _).trans
    (variation_bounds symbol_laws base_transform hL hh d (t • x + y)).1
  have hm := (neg_le_abs _).trans
    (variation_bounds symbol_laws base_transform hL hh d (t • x - y)).1
  have he := add_le_add hp hm
  rw [← sub_eq_add_neg,mixed_polarization,← mul_add,B_parallelogram,B_scaled] at he
  linarith

theorem Principal.projected_form (hf : Principal h f) (hL : long L) (hh : small h)
    (v : Signal L) :
    ⟪offPrincipal f v,reduced f hL hh (offPrincipal f v)⟫ = ⟪v,reduced f hL hh v⟫ := by
  rw [hf.reduced_projected,offPrincipal_selfAdjoint,
    offPrincipal_fix (hf.reduced_orthogonal hL hh v)]

theorem Principal.reduced_term (hf : Principal h f) (hL : long L) (hh : tiny h)
    (d : H) :
    2 * ⟪mixedOperator L h d f,reduced f hL hh.small (mixedOperator L h d f)⟫ ≤
      (20000 * ‖d‖)^2 * B L h f f := by
  by_cases hd : d = 0
  · have he : mixedOperator L h d f = 0 := by
      apply ext_inner_right ℝ
      intro v
      rw [mixed_apply,hd,map_zero,zero_apply,inner_zero_right,inner_zero_left]
    rw [he]
    simp [hd]
  let t := 20000 * ‖d‖
  let v := mixedOperator L h d f
  let w := reduced f hL hh.small v
  have ht : 0 < t := by unfold t; positivity
  have hm : 4 * ⟪v,w⟫ ≤ t^2 * B L h f f + B L h w w := by
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_left_comm,← mul_assoc]
    exact mixed_form_bound hL hh d f w t
  have hb := hf.orthogonal_estimate hL hh.small (hf.reduced_orthogonal hL hh.small v)
  rw [hf.reduced_form] at hb
  change 2 * ⟪v,w⟫ ≤ t^2 * B L h f f
  change B L h w w ≤ 2 * ⟪v,w⟫ at hb
  linarith

end HeineShephard.Spectral
