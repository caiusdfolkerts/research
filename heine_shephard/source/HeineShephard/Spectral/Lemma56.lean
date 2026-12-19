module

public import HeineShephard.Spectral.Strict
public import HeineShephard.Factor.ObjectiveHessian
public import HeineShephard.Factor.Symbol

/-! # Lemma 5.6

The objective and both equations concern the same maximizing pair.
The representative of each member is continuous on its closed
interval and zero outside. The proof gives strict decrease as well
as strict positivity, including both endpoints. The constants below
are uniform and are chosen for convenience. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace HeineShephard.Spectral

open CurvatureEstimate

structure MaximizingPair (r : ℝ) (u v : ℝ → ℝ) : Prop where
  long : UnitEquation (lam r) r u v
  short : UnitEquation (lam r) 1 v u
  attained : (∫ x : ℝ, (conv u v x)^2) = lam r
  evenLong : Function.Even u
  evenShort : Function.Even v
  decreasingLong : StrictAntiOn u (Icc 0 r)
  decreasingShort : StrictAntiOn v (Icc 0 1)
  positiveLong : ∀ x ∈ Icc (-r) r, 0 < u x
  positiveShort : ∀ x ∈ Icc (-1:ℝ) 1, 0 < v x

theorem maximizing_pair {r : ℝ} {u v : ℝ → ℝ} (hr : 0 < r) (hq : 0 < lam r)
    (hu : UnitEquation (lam r) r u v) (hv : UnitEquation (lam r) 1 v u) :
    MaximizingPair r u v :=
  ⟨hu,hv,hu.integrated hv,hu.shape.even,hv.shape.even,hu.strict hv hq zero_lt_one,
    hv.strict hu hq hr,hu.positive hv hq,hv.positive hu hq⟩

/-- Lemma 5.6 with radius constant 3/2. On the whole ball the
operator norm of the difference between the Hessian and −4I is
bounded by ten to the eighteenth divided by 2r². -/
theorem lemma_5_6 :
    ∀ᶠ r : ℝ in atTop,
      (∃ h : H, ‖h‖ < (3/2) / r ∧ objective (2*r) h = lam r ∧
        (∀ k : H, objective (2*r) k ≤ objective (2*r) h) ∧
        (∀ k : H, ‖k‖ ≤ (3/2) / r → objective (2*r) k = lam r → k = h) ∧
        ∃ f : Signal (2*r), Principal h f ∧ ∃ u v : ℝ → ℝ,
          u =ᵐ[volume] normalize (translate r f.val) ∧
          v =ᵐ[volume] normalize (profile h) ∧ MaximizingPair r u v) ∧
      (∀ h : H, ‖h‖ ≤ (3/2) / r →
        AnalyticAt ℝ (objective (2*r)) h ∧
        hessianError (objective (2*r)) h ≤ (10^18 / 2) / r^2) := by
  filter_upwards [eventually_ge_atTop ((10:ℝ)^10),
    eventually_objective symbol_laws base_transform] with r hr ho
  have hl : regime (2*r) := by unfold regime; linarith
  have he : (3/2)/r = 3/(2*r) := by ring
  obtain ⟨h,hh,f,hf,hm,u,v,hu,hv,hq,hu',hv'⟩ :=
    optimal_pointwise symbol_laws base_transform hl
  have hu₀ (k : H) := objective_unique symbol_laws base_transform hl hh hm (k := k)
  have hv₀ := objective_interior symbol_laws base_transform hl hh hm
  have hg (k : H) := (objective_global_bound hl.large.long k).trans_eq hm.symm
  rw [show (2*r)/2 = r by ring] at hu hq hu' hv' hm
  refine ⟨⟨h,he.symm ▸ hv₀,hm,hg,?_,f,hf,u,v,hu,hv,
    maximizing_pair (by linarith) hq hu' hv'⟩,ho.2⟩
  intro k hk heq
  apply hu₀ k
  · rwa [mem_search,← he]
  · simpa using heq

end HeineShephard.Spectral
