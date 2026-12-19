module

public import HeineShephard.Spectral.Search

/-! Uniform form estimates for changes of the short profile. The
positivity of B on an entire fixed ball controls both coefficients
of the quadratic variation by B itself. -/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

def changeMap (L : ℝ) : H →L[ℝ] Signal L →L[ℝ] L2R := (channel L).comp perturbBand

def variation {L : ℝ} (h d : H) (f : Signal L) :=
  2 * ⟪synthesis L h f, changeMap L d f⟫

variable {L : ℝ} {h k d : H} {f g : Signal L}

theorem synthesis_add (h d : H) (f : Signal L) :
    synthesis L (h+d) f = synthesis L h f + changeMap L d f := by
  simp only [synthesis,short,map_add,← add_assoc,add_apply]
  rfl

theorem variation_neg (h d : H) (f : Signal L) :
    variation h (-d) f = -variation h d f := by
  simp only [variation,map_neg,neg_apply,inner_neg_right,mul_neg]

theorem variation_scale (h d : H) (f : Signal L) (t : ℝ) :
    variation h (t • d) f = t * variation h d f := by
  rw [variation,variation,map_smul,smul_apply,real_inner_smul_right]
  ring

theorem variation_eq (h d : H) (f : Signal L) :
    Q L (h+d) f f = Q L h f f + variation h d f + ‖changeMap L d f‖^2 := by
  rw [Q_eq,synthesis_add,Q_eq,variation,inner_add_left,inner_add_right,inner_add_right,
    real_inner_self_eq_norm_sq (changeMap L d f),real_inner_comm (changeMap L d f)]
  ring

theorem B_nonneg (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (f : Signal L) : 0 ≤ B L h f f :=
  (mul_nonneg hL.gap_pos.le (sq_nonneg _)).trans (B_bound s b hL hh f)

theorem tiny.plus (hh : tiny h) (hd : tiny d) : Spectral.small (h+d) := by
  apply (norm_add_le h d).trans
  linarith [show ‖h‖ ≤ 1/20000 from hh,show ‖d‖ ≤ 1/20000 from hd]

theorem variation_tiny (s : SymbolLaws) (b : BaseTransform) (hL : long L)
    (hh : tiny h) (hd : tiny d) (f : Signal L) :
    |variation h d f| + ‖changeMap L d f‖^2 ≤ B L h f f := by
  have hplus := B_nonneg s b hL (hh.plus hd) f
  have hminus := B_nonneg s b hL (hh.plus (show tiny (-d) by simpa only [tiny,norm_neg] using hd)) f
  rw [B_eq,variation_eq] at hplus hminus
  rw [variation_neg,map_neg,neg_apply,norm_neg] at hminus
  rw [B_eq,← le_sub_iff_add_le,abs_le]
  constructor <;> linarith

theorem variation_bounds (s : SymbolLaws) (b : BaseTransform) (hL : long L)
    (hh : tiny h) (d : H) (f : Signal L) :
    |variation h d f| ≤ 20000 * ‖d‖ * B L h f f ∧
    ‖changeMap L d f‖^2 ≤ (20000 * ‖d‖)^2 * B L h f f := by
  by_cases hd : d = 0
  · simp [hd,variation]
  let t := 20000 * ‖d‖
  have ht : 0 < t := by unfold t; positivity
  have hd' : tiny (t⁻¹ • d) := by
    rw [tiny,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),← div_eq_inv_mul,
      div_le_iff₀ ht]
    unfold t
    linarith
  have hx := variation_tiny s b hL hh hd' f
  rw [variation_scale,abs_mul,abs_of_pos (inv_pos.mpr ht),map_smul,smul_apply,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),mul_pow,inv_pow] at hx
  constructor
  · apply (inv_mul_le_iff₀ ht).mp
    exact (le_add_of_nonneg_right (by positivity)).trans hx
  · apply (inv_mul_le_iff₀ (sq_pos_of_pos ht)).mp
    exact (le_add_of_nonneg_left (by positivity)).trans hx

def slope {L : ℝ} (h d : H) (f : Signal L) := variation h d f / ‖f‖^2

def tangentForm {L : ℝ} (h d : H) (r : ℝ) (g : Signal L) :=
  variation h d g - r * ⟪g,g⟫

theorem Principal.slope_mul (hf : Principal h f) (d : H) :
    slope h d f * ‖f‖^2 = variation h d f := by
  rw [slope,div_mul_cancel₀]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hf.nonzero)

theorem Principal.slope_bound (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : tiny h) (d : H) :
    |slope h d f| ≤ 160000 * ‖d‖ * gap L := by
  have hu := (variation_bounds s b hL hh d f).1
  rw [hf.loss,← hf.slope_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖f‖)] at hu
  have hn := hf.nonzero
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).mp
  apply hu.trans
  linarith [mul_le_mul_of_nonneg_right (first_bounds s b hL hh.small).2
    (mul_nonneg (norm_nonneg d) (sq_nonneg ‖f‖))]

theorem Principal.tangent_bound (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : tiny h) (d : H) (g : Signal L) :
    |tangentForm h d (slope h d f) g| ≤ 180000 * ‖d‖ * B L h g g := by
  rw [tangentForm,real_inner_self_eq_norm_sq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖g‖)]
  linarith [(variation_bounds s b hL hh d g).1,
    mul_le_mul_of_nonneg_right (hf.slope_bound s b hL hh d) (sq_nonneg ‖g‖),
    mul_le_mul_of_nonneg_left (B_bound s b hL hh.small g) (norm_nonneg d)]

end HeineShephard.Spectral
