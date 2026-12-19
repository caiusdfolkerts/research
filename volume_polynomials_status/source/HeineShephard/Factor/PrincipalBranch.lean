module

public import HeineShephard.Factor.SingularBranch
public import HeineShephard.Spectral.Search

/-!
# Characterizing the principal branch

The corrected eigen-equation makes the mean equal to one. Any solution
with Rayleigh quotient above 2 − 10/L² must then be the principal one.
Otherwise it is orthogonal to the principal vector, and subtracting
that vector contradicts the mean-zero gap.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Singular

variable {L : ℝ} {h : H} {f : Signal L}

theorem peak_quotient (hf : Principal h f) : quotient (synthesis L h) f = peak L h := by
  have hn := hf.nonzero
  rw [quotient, ← real_inner_self_eq_norm_sq, ← Q_eq, hf.diag, mul_div_cancel_right₀]
  positivity

theorem euler_peak (hf : Principal h f) : euler (mean L) (synthesis L h, f) = 0 := by
  ext v
  rw [euler_apply, peak_quotient hf, ← Q_eq, hf.Q, hf.normalized]
  simp

theorem local_max (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (hf : Principal h f) : IsLocalMax (quotient (synthesis L h)) f := by
  filter_upwards [eventually_ne_nhds hf.nonzero] with v hv
  change quotient (synthesis L h) v ≤ quotient (synthesis L h) f
  rw [peak_quotient hf, quotient, ← real_inner_self_eq_norm_sq, ← Q_eq, div_le_iff₀ (by positivity)]
  exact peak_upper s b hL hh v

theorem normal_of_euler (hf : euler (mean L) (synthesis L h, f) = 0)
    (hm : mean L f ≠ 0) : mean L f = 1 := by
  have hn : f ≠ 0 := fun he => hm (he ▸ map_zero _)
  have hx : euler (mean L) (synthesis L h, f) f = 0 := DFunLike.congr_fun hf f
  rw [euler_apply, quotient, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (by positivity), sub_self, zero_add] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hm)

theorem principal_of_euler (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (hf : euler (mean L) (synthesis L h, f) = 0)
    (hm : mean L f ≠ 0) (hq : 2 - 10 * gap L < quotient (synthesis L h) f) :
    Principal h f := by
  have hn := normal_of_euler hf hm
  let c := peak L h - quotient (synthesis L h) f
  have he (v : Signal L) : J L h f v = c * ⟪f,v⟫ := by
    have hx : euler (mean L) (synthesis L h, f) v = 0 := DFunLike.congr_fun hf v
    rw [euler_apply, ← Q_eq, hn, sub_self, zero_mul, add_zero] at hx
    rw [J_peak]
    unfold c
    linarith
  suffices hz : c = 0 from ⟨hn, fun v => by rw [he, hz, zero_mul]⟩
  by_contra hc
  obtain ⟨g,hg⟩ := principal_exists s b hL hh
  have ho : ⟪f,g⟫ = 0 := by
    have h' : c * ⟪f,g⟫ = 0 := by rw [← he, J_symm, hg.eigen]
    exact (mul_eq_zero.mp h').resolve_left hc
  have hgap := J_gap s b hL hh (f := f - g) (by rw [map_sub, hn, hg.normalized, sub_self])
  rw [map_sub (J L h), sub_apply, hg.eigen, sub_zero, he, inner_sub_right, ho, sub_zero,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, ho] at hgap
  have hpos := hL.gap_pos
  have hc' : c < 12 * gap L := by unfold c; linarith [(peak_bounds s b hL hh).2]
  have hf' : f ≠ 0 := fun h' => hm (h' ▸ map_zero _)
  linarith [mul_lt_mul_of_pos_right hc' (by positivity : 0 < ‖f‖^2),
    mul_nonneg hpos.le (sq_nonneg ‖g‖)]

theorem local_branch (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (hf : Principal h f) :
    ∃ u : (Signal L →L[ℝ] L2R) → Signal L,
      u (synthesis L h) = f ∧ AnalyticAt ℝ u (synthesis L h) ∧
      ∀ᶠ C in 𝓝 (synthesis L h), euler (mean L) (C, u C) = 0 := by
  apply exists_branch (mean L) (synthesis L h) hf.nonzero (local_max s b hL hh hf)
    (euler_peak hf) (solveEquiv s b hL hh)
  intro v w
  rw [solveEquiv_apply, corrected_eq, J_peak, Q_eq, peak_quotient hf]

end Singular

end HeineShephard.Spectral
