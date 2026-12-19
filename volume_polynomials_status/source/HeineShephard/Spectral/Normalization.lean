module

public import HeineShephard.Spectral.Peak

/-! Elementary estimates for division by the square norm of the
short profile. A slightly larger ball leaves room at the boundary
for the second difference estimate. -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

def mass (h : H) := 1 + ‖h‖^2

def tangent {L : ℝ} (h d : H) (f : Signal L) :=
  (slope h d f - 2 * objective L h * ⟪h,d⟫) / mass h

variable {L : ℝ} {h k : H} {f : Signal L}

theorem mass_ge (h : H) : 1 ≤ mass h := by unfold mass; linarith [sq_nonneg ‖h‖]

theorem mass_pos (h : H) : 0 < mass h := lt_of_lt_of_le zero_lt_one (mass_ge h)

theorem mass_add (h d : H) :
    mass (h+d) = mass h + 2 * ⟪h,d⟫ + ‖d‖^2 := by
  rw [mass,mass,norm_add_sq_real]
  ring

theorem mass_objective (L : ℝ) (h : H) : mass h * objective L h = peak L h :=
  mul_div_cancel₀ _ (mass_pos h).ne'

theorem mass_tangent (h d : H) (f : Signal L) :
    mass h * tangent h d f = slope h d f - 2 * objective L h * ⟪h,d⟫ :=
  mul_div_cancel₀ _ (mass_pos h).ne'

theorem tangent_neg (h d : H) (f : Signal L) :
    tangent h (-d) f = -tangent h d f := by
  rw [tangent,tangent,slope_neg,inner_neg_right]
  ring

theorem tangent_eq (h k : H) (f : Signal L) :
    mass k * (objective L k - objective L h - tangent h (k-h) f + 2 * ‖k-h‖^2) =
      (peak L k - peak L h - slope h (k-h) f) +
      (2 * mass k - objective L h) * ‖k-h‖^2 -
      (mass k - mass h) * tangent h (k-h) f := by
  have he := mass_add h (k-h)
  rw [add_sub_cancel] at he
  linarith only [mass_objective L k,mass_objective L h,mass_tangent h (k-h) f,
    congrArg (fun x => x * objective L h) he]

theorem large.extend (hL : large L) (hh : ‖h‖ ≤ 4/L) : Spectral.tiny h := by
  apply hh.trans
  rw [div_le_iff₀ hL.pos]
  linarith [show (100000:ℝ) ≤ L from hL]

theorem search_extend (hL : long L) (hh : h ∈ search L) : ‖h‖ ≤ 4/L :=
  (mem_search.mp hh).trans (div_le_div_of_nonneg_right (by norm_num) hL.pos.le)

theorem large.gap_inv (hL : large L) : gap L ≤ 1/L := by
  rw [gap]
  exact one_div_le_one_div_of_le hL.pos (by nlinarith [show (100000:ℝ) ≤ L from hL])

theorem extended_sq (hh : ‖h‖ ≤ 4/L) : ‖h‖^2 ≤ 16 * gap L := by
  have hu := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rwa [div_pow,show (4:ℝ)^2 = 16 by norm_num,div_eq_mul_one_div 16] at hu

theorem mass_diff_bound (hh : ‖h‖ ≤ 4/L) (hk : ‖k‖ ≤ 4/L) :
    |mass k - mass h| ≤ 8 * (1/L) * ‖k-h‖ := by
  rw [mass,mass,add_sub_add_left_eq_sub,sq_sub_sq]
  rw [abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [div_eq_mul_one_div 4] at hh hk
  apply mul_le_mul _ (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by linarith [norm_nonneg h])
  linarith

theorem objective_bounds (s : SymbolLaws) (b : BaseTransform)
    (hL : large L) (hh : ‖h‖ ≤ 4/L) :
    2 - 40 * gap L ≤ objective L h ∧ objective L h ≤ 2 := by
  obtain ⟨hu,hv⟩ := peak_bounds s b hL.long (hL.extend hh).small
  change 2 - 40 * gap L ≤ peak L h / mass h ∧ peak L h / mass h ≤ 2
  rw [le_div_iff₀ (mass_pos h),div_le_iff₀ (mass_pos h),mass]
  have hp := hL.long.gap_pos
  constructor <;> linarith [extended_sq hh,sq_nonneg ‖h‖,mul_nonneg hp.le (sq_nonneg ‖h‖)]

theorem objective_abs (s : SymbolLaws) (b : BaseTransform)
    (hL : large L) (hh : ‖h‖ ≤ 4/L) : |objective L h| ≤ 2 := by
  obtain ⟨hu,hv⟩ := objective_bounds s b hL hh
  exact abs_le.mpr ⟨by linarith [hL.long.gap_small],hv⟩

theorem mass_diff_objective (s : SymbolLaws) (b : BaseTransform)
    (hL : large L) (hh : ‖h‖ ≤ 4/L) (hk : ‖k‖ ≤ 4/L) :
    |2 * mass k - objective L h| ≤ 72 * gap L := by
  obtain ⟨hu,hv⟩ := objective_bounds s b hL hh
  rw [mass,abs_le]
  constructor <;> linarith [extended_sq hk,sq_nonneg ‖k‖,hL.long.gap_pos]

theorem Principal.tangent_norm (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : large L) (hh : ‖h‖ ≤ 4/L) (d : H) :
    |tangent h d f| ≤ 160016 * (1/L) * ‖d‖ := by
  have hx : |2 * objective L h * ⟪h,d⟫| ≤ 4 * (4/L * ‖d‖) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hi := (abs_real_inner_le_norm h d).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg d))
    exact mul_le_mul (by linarith [objective_abs s b hL hh]) hi (abs_nonneg _) (by norm_num)
  apply (le_mul_of_one_le_left (abs_nonneg _) (mass_ge h)).trans
  rw [← abs_of_pos (mass_pos h),← abs_mul,mass_tangent]
  apply (abs_sub _ _).trans
  rw [div_eq_mul_one_div 4] at hx
  linarith only [hf.slope_bound s b hL.long (hL.extend hh) d,hx,
    mul_le_mul_of_nonneg_right hL.gap_inv (norm_nonneg d)]

end HeineShephard.Spectral
