module

public import HeineShephard.Analysis.BasePoles
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Local motion of a pole

The parameters are real and the frequency plane is complex. A simple
complex derivative gives an invertible real partial derivative on the
two-dimensional plane. Uniqueness will exclude spurious nearby poles.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open Filter Set Complex Poles
open scoped Topology ComplexConjugate

theorem denom_deriv_mirror (p : Parameter) (w : ℂ) :
    deriv (denom p) (-conj w) = -conj (deriv (denom p) w) := by
  have he : (fun z => denom p (-z)) = conj ∘ denom p ∘ conj := by
    ext1 z
    simpa only [Function.comp_apply, starRingEnd_self_apply] using denom_mirror p (conj z)
  have hd := congrArg (fun f : ℂ → ℂ => deriv f (conj w)) he
  rw [deriv_comp_neg, deriv_conj_conj, Function.comp_apply, Function.comp_apply,
    starRingEnd_self_apply] at hd
  exact neg_eq_iff_eq_neg.mp hd

theorem partial_deriv_continuous {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℂ → ℂ} {a : X} {w : ℂ}
    (ha : AnalyticAt ℝ (fun x : X × ℂ => f x.1 x.2) (a, w))
    (he : ∀ p, Differentiable ℂ (f p)) :
    ContinuousAt (fun x : X × ℂ => deriv (f x.1) x.2) (a, w) := by
  let g := fun x : X × ℂ => f x.1 x.2
  have hc : ContinuousAt (fun x => fderiv ℝ g x (0, 1)) (a, w) :=
    ha.fderiv.continuousAt.clm_apply continuousAt_const
  refine hc.congr ?_
  filter_upwards [ha.eventually_analyticAt] with x hx
  have hd : HasFDerivAt (fun z : ℂ => (x.1, z)) (ContinuousLinearMap.inr ℝ X ℂ) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id _)
  have h₁ := hx.differentiableAt.hasFDerivAt.comp x.2 hd
  have h₂ := (he x.1 x.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h₃ := h₁.unique h₂
  have h₄ := DFunLike.congr_fun h₃ (1 : ℂ)
  simpa [g] using h₄


structure PoleBranch (z : ℂ) (Z : Parameter → ℂ) : Prop where
  at_zero : Z 0 = z
  analytic : AnalyticAt ℝ Z 0
  simple : deriv (denom 0) z ≠ 0
  solves : ∀ᶠ p in 𝓝 0, denom p (Z p) = 0
  unique : ∀ᶠ x in 𝓝 ((0 : Parameter), z), denom x.1 x.2 = 0 → x.2 = Z x.1

theorem exists_pole_branch (s : SymbolLaws) (b : BaseTransform) {z : ℂ} (hz : IsFirstRoot z) :
    ∃ Z, PoleBranch z Z := by
  have hn : z ≠ 0 := fun h => hz.1.ne' (congrArg Complex.re h)
  have he := (denom_base_iff s b hn).mpr (Or.inr hz.2.2.1)
  have hd := denom_simple s b hn he
  let e : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd)
  have hd' : HasFDerivAt (denom 0) (e : ℂ →L[ℂ] ℂ) z :=
    (denom_entire s 0 z).hasDerivAt.hasFDerivAt
  obtain ⟨u, v, Z, hu, h₀, hv, hzv, hZ, hZa, hZv, hZu⟩ :=
    (denom_analytic s z).exists_analyticOnNhd_implicit he (e.restrictScalars ℝ)
      (hd'.restrictScalars ℝ)
  refine ⟨Z, hZ, hZa _ h₀, hd, ?_, ?_⟩
  · filter_upwards [hu.mem_nhds h₀] with p hp using (hZu p hp _ (hZv p hp)).mpr rfl
  · filter_upwards [(hu.prod hv).mem_nhds (show ((0 : Parameter), z) ∈ u ×ˢ v from
      ⟨h₀, hzv⟩)] with x hx using (hZu _ hx.1 _ hx.2).mp



variable {z : ℂ} {Z : Parameter → ℂ}

theorem PoleBranch.tendsto (h : PoleBranch z Z) : Tendsto Z (𝓝 0) (𝓝 z) :=
  h.at_zero ▸ h.analytic.continuousAt.tendsto

theorem PoleBranch.even (h : PoleBranch z Z) (s : SymbolLaws) :
    ∀ᶠ p in 𝓝 (0 : Parameter), Z (-p.1, p.2) = Z p := by
  have he : Tendsto (fun p : Parameter => (-p.1, p.2)) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun p : Parameter => (-p.1, p.2)) by fun_prop).tendsto'
      _ _ (by simp)
  filter_upwards [h.solves, (he.prodMk_nhds h.tendsto).eventually h.unique] with p hp hu
  exact (hu (by simpa [denom, symbol_even s] using hp)).symm

theorem PoleBranch.mirror_unique (h : PoleBranch z Z) :
    ∀ᶠ x in 𝓝 ((0 : Parameter), -conj z), denom x.1 x.2 = 0 → x.2 = -conj (Z x.1) := by
  have he : Tendsto (fun p : Parameter × ℂ => (p.1, -conj p.2))
      (𝓝 (0, -conj z)) (𝓝 (0, z)) :=
    (show Continuous (fun p : Parameter × ℂ => (p.1, -conj p.2)) by fun_prop).tendsto'
      _ _ (by simp)
  filter_upwards [he.eventually h.unique] with x hx h₀
  have h₁ : -conj x.2 = Z x.1 := hx (by simp [denom_mirror, h₀])
  rw [← h₁]
  simp

theorem PoleBranch.simple_near (h : PoleBranch z Z) (s : SymbolLaws) :
    ∀ᶠ p in 𝓝 0, deriv (denom p) (Z p) ≠ 0 :=
  (tendsto_id.prodMk_nhds h.tendsto).eventually
    ((partial_deriv_continuous (denom_analytic s z) (denom_entire s)).eventually_ne h.simple)

theorem PoleBranch.simple_mirror (h : PoleBranch z Z) (s : SymbolLaws) :
    ∀ᶠ p in 𝓝 0, deriv (denom p) (-conj (Z p)) ≠ 0 := by
  filter_upwards [h.simple_near s] with p hp
  simpa [denom_deriv_mirror] using hp

end HeineShephard.Spectral

