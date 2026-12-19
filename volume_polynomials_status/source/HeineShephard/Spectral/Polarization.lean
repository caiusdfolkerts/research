module

public import HeineShephard.Spectral.Variation

/-! A scaled polarization controls the change of the tangent form
between two principal vectors. Half of the energy of the fluctuation
will be absorbed by the gap. -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L : ℝ} {h k : H} {f g : Signal L}

theorem tangent_polarize (h d : H) (r t : ℝ) (f g : Signal L) :
    tangentForm h d r (t • (g+f)+(g-f)) - tangentForm h d r (t • (g+f)-(g-f)) =
      4 * t * (tangentForm h d r g - tangentForm h d r f) := by
  have h₁ (a b : Signal L) : ⟪t • a,b⟫ = t * ⟪a,b⟫ := real_inner_smul_left a b t
  have h₂ (a b : Signal L) : ⟪a,t • b⟫ = t * ⟪a,b⟫ := real_inner_smul_right a b t
  simp only [h₁,h₂,tangentForm,variation,map_add,map_sub,map_smul,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem B_parallelogram (h : H) (v w : Signal L) :
    B L h (v+w) (v+w) + B L h (v-w) (v-w) = 2 * (B L h v v + B L h w w) := by
  simp only [map_add,map_sub,add_apply,sub_apply]
  ring

theorem B_scaled (h : H) (t : ℝ) (v : Signal L) :
    B L h (t • v) (t • v) = t^2 * B L h v v := by
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

theorem Principal.tangent_price (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : tiny h) (d : H) (g : Signal L) :
    tangentForm h d (slope h d f) g ≤
      (180000 * ‖d‖)^2 * (B L h g g + B L h f f) + B L h (g-f) (g-f) / 2 := by
  have hnonneg := B_nonneg s b hL hh.small (g-f)
  by_cases hd : d = 0
  · simp only [hd,tangentForm,variation,slope,map_zero,zero_apply,inner_zero_right,mul_zero,
      zero_div,zero_mul,sub_zero,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add]
    exact div_nonneg hnonneg (by norm_num)
  let t := 180000 * ‖d‖
  have ht : 0 < t := by unfold t; positivity
  have hp := le_trans (le_abs_self _) (hf.tangent_bound s b hL hh d (t • (g+f)+(g-f)))
  have hm := le_trans (neg_le_abs _) (hf.tangent_bound s b hL hh d (t • (g+f)-(g-f)))
  have hv := add_le_add hp hm
  rw [← sub_eq_add_neg, tangent_polarize,← mul_add,B_parallelogram,B_scaled] at hv
  have hzero : tangentForm h d (slope h d f) f = 0 := by
    rw [tangentForm,real_inner_self_eq_norm_sq,hf.slope_mul,sub_self]
  rw [hzero,sub_zero] at hv
  have hb : B L h (g+f) (g+f) ≤ 2 * (B L h g g + B L h f f) := by
    linarith only [B_parallelogram h g f,hnonneg]
  change tangentForm h d _ _ ≤ t^2 * _ + _
  apply (mul_le_mul_iff_right₀ (show 0 < 4*t by positivity)).mp
  change 4 * t * _ ≤ t * _ at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hb (show 0 ≤ t^3 by positivity)]

theorem Principal.norm_ratio (hf : Principal h f) (hg : Principal k g)
    (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    ‖f‖^2 ≤ 2 * ‖g‖^2 := by
  have hm := g.window.mean_bound hL.pos.le
  rw [← mean_eq,hg.normalized,sub_zero,one_pow,Band.norm_sq] at hm
  have hu := mean_gap s b hL hh (f := f)
    (by rw [hf.eigen]; exact mul_nonneg hL.gap_pos.le (sq_nonneg _))
  rw [hf.normalized,one_pow] at hu
  apply hu.trans
  rw [div_le_iff₀ (by linarith [hL.pos])]
  linarith [sq_nonneg ‖g‖]

theorem Principal.energy_norm (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) : B L h f f ≤ 8 * gap L * ‖f‖^2 := by
  rw [hf.loss]
  exact mul_le_mul_of_nonneg_right (first_bounds s b hL hh).2 (sq_nonneg _)

theorem Principal.energy_change (hg : Principal k g) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) (hk : small k) :
    B L h g g ≤ 1600 * gap L * ‖g‖^2 := by
  linarith only [B_compare s b hL hh hk g,hg.energy_norm s b hL hk]

theorem Principal.fluctuation (hf : Principal h f) (hg : Principal k g)
    (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    B L h (g-f) (g-f) / 2 ≤ J L h g g := by
  have hm : mean L (g-f) = 0 := by rw [map_sub,hg.normalized,hf.normalized,sub_self]
  have hu := J_relative s b hL hh hm
  have he : J L h (g-f) (g-f) = J L h g g := by
    simp only [map_sub,sub_apply,hf.eigen,J_symm h g f,sub_zero]
  rw [he] at hu
  linarith only [hu]

end HeineShephard.Spectral
