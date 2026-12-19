module

public import HeineShephard.Factor.Product
public import HeineShephard.Factor.Forcing
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# A compactly supported factor by analytic continuation of a fixed point

The closed set ∫|f| ≤ 9/20 is complete in the supremum norm. For
the constant short profile the bound on the forcing is 1/3, so the
correlation map preserves this set and contracts by 9/10. Its derivative
in f has norm at most 9/10 there. The analytic implicit function theorem
continues the solution to all nearby forcing terms.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Factor

open Set Filter
open scoped Topology NNReal

theorem T_lipschitz {f g : Curve} (hf : lOne f ≤ 9 / 20) (hg : lOne g ≤ 9 / 20) :
    ‖T f f - T g g‖ ≤ 9 / 10 * ‖f - g‖ := by
  have he : T f f - T g g = T f (f - g) + T (f - g) g := by
    rw [map_sub, map_sub, sub_apply]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((T_bound_left _ _).trans
    (mul_le_mul_of_nonneg_right hf (norm_nonneg _)))
    ((T_bound_right _ _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))) |>.trans_eq ?_)
  ring

theorem exists_at_base {q : Curve} (hq : lOne q ≤ 1 / 3) :
    ∃ f : Curve, lOne f ≤ 9 / 20 ∧ f = q + T f f := by
  let S : Set Curve := {f | lOne f ≤ 9 / 20}
  let F : Curve → Curve := fun f => q + T f f
  have hc : IsComplete S := (isClosed_le lOne_continuous continuous_const).isComplete
  have hm : MapsTo F S S := by
    intro f hf
    change lOne f ≤ 9 / 20 at hf
    refine (lOne_add q _).trans ?_
    have h := pow_le_pow_left₀ (lOne_nonneg _) hf 2
    linarith [lOne_T f]
  have hF : ContractingWith (9 / 10 : ℝ≥0) (hm.restrict F S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (q + T x.val x.val) (q + T y.val y.val) ≤ _ * dist x.val y.val
    rw [dist_add_left, dist_eq_norm, dist_eq_norm]
    simpa only [NNReal.coe_div, NNReal.coe_ofNat] using T_lipschitz x.property y.property
  have hqS : q ∈ S := hq.trans (by norm_num : (1 : ℝ) / 3 ≤ 9 / 20)
  obtain ⟨f, hf, h, _⟩ := ContractingWith.exists_fixedPoint' hc hm hF hqS (edist_ne_top _ _)
  exact ⟨f, hf, h.symm⟩

def slope (f : Curve) : Curve →L[ℝ] Curve := T f + T.flip f

theorem slope_apply (f g : Curve) : slope f g = T f g + T g f := rfl

theorem slope_small {f : Curve} (hf : lOne f ≤ 9 / 20) : ‖slope f‖ < 1 := by
  refine lt_of_le_of_lt ((slope f).opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 9 / 10) ?_)
    (by norm_num)
  intro g
  rw [slope_apply]
  refine (norm_add_le _ _).trans (add_le_add ((T_bound_left _ _).trans
    (mul_le_mul_of_nonneg_right hf (norm_nonneg _)))
    ((T_bound_right _ _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))) |>.trans_eq ?_)
  ring

theorem T_deriv (f : Curve) :
    HasFDerivAt (fun g => T g g) (slope f) f := by
  exact T.hasFDerivAt_of_bilinear (hasFDerivAt_id _) (hasFDerivAt_id _)

theorem exists_analytic_solution {q : Curve} (hq : lOne q ≤ 1 / 3) :
    ∃ a : Curve → Curve, AnalyticAt ℝ a q ∧
      ∀ᶠ u in 𝓝 q, a u = u + T (a u) (a u) ∧ lOne (a u) ≤ 1 / 2 := by
  obtain ⟨f, hf, he⟩ := exists_at_base hq
  let F : Curve × Curve → Curve := fun p => p.2 - (p.1 + T p.2 p.2)
  have ha : AnalyticAt ℝ F (q, f) := by
    have hT : AnalyticAt ℝ (fun p : Curve × Curve => T p.2 p.2) (q, f) :=
      (T.analyticAt_bilinear _).comp₂ analyticAt_snd analyticAt_snd
    exact analyticAt_snd.sub (analyticAt_fst.add hT)
  have hz : F (q, f) = 0 := sub_eq_zero.mpr he
  let L := ContinuousLinearEquiv.unitsEquiv ℝ Curve (Units.oneSub (slope f) (slope_small hf))
  have hD : HasFDerivAt (fun g => F (q, g)) (L : Curve →L[ℝ] Curve) f := by
    exact (hasFDerivAt_id f).sub ((T_deriv f).const_add q)
  obtain ⟨U, V, a, hU, hu, _, _, h0, har, hvr, hsol⟩ :=
    ha.exists_analyticOnNhd_implicit hz L hD
  have hc : ContinuousAt (fun u => lOne (a u)) q :=
    lOne_continuous.continuousAt.comp (har _ hu).continuousAt
  have hb : lOne (a q) < 1 / 2 := by rw [h0]; linarith
  refine ⟨a, har _ hu, ?_⟩
  filter_upwards [hU.mem_nhds hu, hc.eventually (gt_mem_nhds hb)] with u hu' hub
  exact ⟨sub_eq_zero.mp ((hsol u hu' _ (hvr u hu')).mpr rfl), hub.le⟩

end HeineShephard.Spectral.Factor
