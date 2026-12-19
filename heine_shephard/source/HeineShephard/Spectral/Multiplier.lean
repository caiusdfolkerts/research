module

public import HeineShephard.Spectral.BaseBound
public import HeineShephard.Spectral.Perturbation

/-! The Fourier weight of the deficit operator, uniformly over
small short-profile perturbations. -/

@[expose] public section
noncomputable section
open Real

namespace HeineShephard.Spectral

def deficit (h : H) (t : ℝ) := 2 - symbol h t

def small (h : H) : Prop := ‖h‖ ≤ 1/10000

theorem small_zero : small 0 := by norm_num [small]

variable {h k : H} {t : ℝ}

theorem small.compare (hh : small h) (t : ℝ) :
    |deficit h t - deficit 0 t| ≤ (1/1000) * weight t := by
  unfold small at hh
  rw [deficit,deficit,sub_sub_sub_cancel_left,abs_sub_comm]
  exact (symbol_compare h (by linarith) t).trans
    (mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg _))

theorem small.near (hh : small h) (s : SymbolLaws) (b : BaseTransform) (ht : |t| ≤ 1/4) :
    (3/5) * t^2 ≤ deficit h t := by
  have hb : (61/100) * t^2 ≤ deficit 0 t := base_near s b ht
  linarith [(abs_le.mp (hh.compare t)).1,weight_le_sq t,sq_nonneg t]

theorem small.far (hh : small h) (b : BaseTransform) (ht : 1/4 ≤ |t|) :
    1/100 ≤ deficit h t := by
  have hb : 1/50 ≤ deficit 0 t := base_far b ht
  linarith [(abs_le.mp (hh.compare t)).1,weight_le_one t]

theorem small.upper (hh : small h) (s : SymbolLaws) (b : BaseTransform) (t : ℝ) :
    deficit h t ≤ (3/4) * t^2 := by
  have hb : deficit 0 t ≤ (2/3) * t^2 := base_upper s b t
  linarith [(abs_le.mp (hh.compare t)).2,weight_le_sq t,sq_nonneg t]

theorem small.global_lower (hh : small h) (s : SymbolLaws) (b : BaseTransform) (t : ℝ) :
    (1/100) * weight t ≤ deficit h t := by
  rcases le_total |t| (1/4) with ht|ht
  · linarith [hh.near s b ht,weight_le_sq t,sq_nonneg t]
  · linarith [hh.far b ht,weight_le_one t]

theorem small.global_upper (hh : small h) (s : SymbolLaws) (b : BaseTransform) (t : ℝ) :
    deficit h t ≤ 2 * weight t := by
  have hp : deficit h t ≤ 2 := by rw [deficit, symbol_sq]; linarith [sq_nonneg ‖hat (profile h) t‖]
  rw [weight,mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min (by linarith [hh.upper s b t,sq_nonneg t]) (by linarith)

theorem small.relative (hh : small h) (hk : small k) (s : SymbolLaws) (b : BaseTransform) (t : ℝ) :
    deficit h t ≤ 200 * deficit k t := by
  linarith [hh.global_upper s b t,hk.global_lower s b t]

theorem small.lower_band (hh : small h) (s : SymbolLaws) (b : BaseTransform) {t₀ : ℝ}
    (h₀ : 0 ≤ t₀) (h₁ : t₀ ≤ 1/10) (ht : t₀ ≤ |t|) :
    (3/5) * t₀^2 ≤ deficit h t := by
  rcases le_total |t| (1/4) with h'|h'
  · have hu := pow_le_pow_left₀ h₀ ht 2
    rw [sq_abs] at hu
    linarith [hh.near s b h']
  · linarith [hh.far b h',pow_le_pow_left₀ h₀ h₁ 2]

end HeineShephard.Spectral
