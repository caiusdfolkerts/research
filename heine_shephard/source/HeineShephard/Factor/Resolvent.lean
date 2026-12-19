module

public import HeineShephard.Factor.Symbol
public import HeineShephard.Factor.Terminal

/-!
# Removing the two real zeros without dividing at them

We solve r + θ² D r = K/μ on the half segment, with D the twice
iterated terminal primitive. The linearization in r at θ = 0 is the
identity. At the frequency θ the transform equation determines the
boundary derivative, giving the desired factorization simultaneously
at all complex frequencies, including both exceptional points.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Factor

open Filter Set
open scoped Topology

def normalized (p : Parameter) : Curve := (energy p)⁻¹ • K p.2

theorem normalized_analytic : AnalyticAt ℝ normalized 0 := by
  have hn : energy 0 ≠ 0 := by rw [energy_zero symbol_laws]; norm_num
  have hk : AnalyticAt ℝ (fun p : Parameter => K p.2) 0 :=
    (analytic_K 0).comp_of_eq (analyticAt_snd (p := (0 : Parameter))) rfl
  exact ((energy_analytic symbol_laws).inv hn).smul hk

theorem normalized_pair (p : Parameter) (w : ℂ) :
    paired (normalized p) w = hat (kernel p.2) w / (energy p : ℂ) := by
  rw [normalized, paired_smul, ← kernel_hat, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

theorem normalized_at_freq {p : Parameter} (h : energy p ≠ 0) :
    paired (normalized p) p.1 = 1 := by
  rw [normalized_pair, kernel_hat_real, ← show energy p = symbol p.2 p.1 from rfl, div_self]
  exact_mod_cast h

def solves (p : Parameter) (r : Curve) : Prop :=
  r = normalized p - p.1 ^ 2 • D r

def forcing (r : Curve) : Curve := r - D r

theorem exists_resolvent :
    ∃ r : Parameter → Curve, r 0 = normalized 0 ∧ AnalyticAt ℝ r 0 ∧
      ∀ᶠ p : Parameter in 𝓝 0, solves p (r p) := by
  let F : Parameter × Curve → Curve :=
    fun a => a.2 - (normalized a.1 - a.1.1 ^ 2 • D a.2)
  have ha : AnalyticAt ℝ F (0, normalized 0) := by
    have hn : AnalyticAt ℝ (fun a : Parameter × Curve => normalized a.1) (0, normalized 0) :=
      normalized_analytic.comp_of_eq (analyticAt_fst (p := ((0 : Parameter), normalized 0))) rfl
    have hc : AnalyticAt ℝ (fun a : Parameter × Curve => a.1.1 ^ 2) (0, normalized 0) :=
      (analyticAt_fst.comp analyticAt_fst).pow 2
    have hd : AnalyticAt ℝ (fun a : Parameter × Curve => D a.2) (0, normalized 0) :=
      (D.analyticAt _).comp analyticAt_snd
    exact analyticAt_snd.sub (hn.sub (hc.smul hd))
  have hz : F (0, normalized 0) = 0 := by simp [F]
  have hD : HasFDerivAt (fun r => F (0, r)) (ContinuousLinearMap.id ℝ Curve) (normalized 0) := by
    simp only [F, Prod.fst_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_smul, sub_zero]
    exact hasFDerivAt_sub_const _
  obtain ⟨U, V, r, hU, hu, _, _, hr, har, hvr, hsol⟩ :=
    ha.exists_analyticOnNhd_implicit hz (ContinuousLinearEquiv.refl ℝ Curve) hD
  refine ⟨r, hr, har _ hu, ?_⟩
  filter_upwards [hU.mem_nhds hu] with p hp
  exact sub_eq_zero.mp ((hsol p hp _ (hvr p hp)).mpr rfl)

theorem solves.paired_eq {p : Parameter} {r : Curve} (h : solves p r) (w : ℂ) :
    paired r w = paired (normalized p) w - (p.1 : ℂ)^2 * paired (D r) w := by
  have he := congrArg (fun q => paired q w) h
  simpa only [paired_sub, paired_smul, Complex.ofReal_pow] using he

theorem solves.boundary {p : Parameter} {r : Curve} (h : solves p r) (hp : energy p ≠ 0) :
    2 * (back r 0 : ℂ) = 1 := by
  have e := paired_D r p.1
  rw [h.paired_eq p.1, normalized_at_freq hp] at e
  linear_combination -e

theorem solves.transform {p : Parameter} {r : Curve} (h : solves p r) (hp : energy p ≠ 0)
    (w : ℂ) : (w ^ 2 - (p.1 : ℂ) ^ 2) * paired (D r) w = denom p w := by
  have e := paired_D r w
  rw [h.boundary hp, h.paired_eq w, normalized_pair] at e
  unfold denom
  unfold energy at e
  linear_combination e

theorem solves.product {p : Parameter} {r : Curve} (h : solves p r) (hp : energy p ≠ 0)
    (w : ℂ) : 1 - paired (forcing r) w = (1 + w ^ 2) * paired (D r) w := by
  rw [forcing, paired_sub]
  have e := paired_D r w
  rw [h.boundary hp] at e
  linear_combination -e

end HeineShephard.Spectral.Factor
