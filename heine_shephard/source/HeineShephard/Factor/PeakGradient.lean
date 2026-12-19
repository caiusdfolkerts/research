module

public import HeineShephard.Factor.Comparison
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The normalised partial derivative at the constant profile

For the short-profile maximization, the objective at z = 0 is
2/(1 + ‖h‖²). Multiply its partial derivative in h by
−(1 + ‖h‖²)²/4. On the entire slice z = 0 this is precisely the Riesz
map h ↦ ⟪h, ·⟫. In particular the implicit derivative is invertible
even in the infinite-dimensional profile space.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Peak

open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


def riesz [CompleteSpace E] : E ≃L[ℝ] (E →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv

theorem riesz_apply [CompleteSpace E] (h k : E) : riesz h k = ⟪h,k⟫ := rfl

def vertical : E →L[ℝ] (ℝ × E) := ContinuousLinearMap.inr ℝ ℝ E

def partialH (B : (ℝ × E) → ℝ) (p : (ℝ × E)) : (E →L[ℝ] ℝ) :=
  (fderiv ℝ B p).comp vertical

def weight (h : E) : ℝ := -(1 + ‖h‖^2)^2 / 4

def gradient (B : (ℝ × E) → ℝ) (p : (ℝ × E)) : (E →L[ℝ] ℝ) :=
  weight p.2 • partialH B p

theorem partialH_apply (B : (ℝ × E) → ℝ) (p : (ℝ × E)) (h : E) :
    partialH B p h = fderiv ℝ B p (0, h) := rfl

theorem gradient_apply (B : (ℝ × E) → ℝ) (p : (ℝ × E)) (h : E) :
    gradient B p h = weight p.2 * partialH B p h := rfl

theorem normSq_analytic (h : E) : AnalyticAt ℝ (fun x : E => ‖x‖^2) h := by
  have ha : AnalyticAt ℝ (fun x : E => ⟪x,x⟫) h :=
    ((innerSL ℝ (E := E)).analyticAt_bilinear _).comp₂ analyticAt_id analyticAt_id
  simpa only [real_inner_self_eq_norm_sq] using ha

theorem weight_analytic (h : E) : AnalyticAt ℝ weight h :=
  (((analyticAt_const.add (normSq_analytic h)).pow 2).neg).div analyticAt_const (by norm_num)

variable {B : (ℝ × E) → ℝ}

def restrictVertical : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (vertical (E := E))

private theorem analytic_post {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} (L : Y →L[ℝ] Z) (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (fun x => L (f x)) 0 := (L.analyticAt _).comp hf

theorem partialH_analytic (ha : AnalyticAt ℝ B 0) : AnalyticAt ℝ (partialH B) 0 :=
  analytic_post (Y := (ℝ × E) →L[ℝ] ℝ) (Z := E →L[ℝ] ℝ)
    (restrictVertical (E := E)) ha.fderiv

private theorem smul_analytic {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (ℝ × E) → ℝ} {g : (ℝ × E) → F} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (fun p => f p • g p) 0 := hf.smul hg

theorem gradient_analytic (ha : AnalyticAt ℝ B 0) : AnalyticAt ℝ (gradient B) 0 := by
  have hw : AnalyticAt ℝ (fun p : (ℝ × E) => weight p.2) 0 :=
    (weight_analytic 0).comp_of_eq (analyticAt_snd (p := (0 : (ℝ × E)))) rfl
  exact smul_analytic hw (partialH_analytic ha)

theorem line_deriv (h k : E) (t : ℝ) : HasDerivAt (fun u : ℝ => h + u • k) k t := by
  simpa using ((hasDerivAt_id' t).smul_const k).const_add h

theorem along_deriv (z : ℝ) (h k : E) (t : ℝ)
    (ha : DifferentiableAt ℝ B (z, h + t • k)) :
    HasDerivAt (fun u : ℝ => B (z, h + u • k)) (partialH B (z, h + t • k) k) t :=
  ha.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (line_deriv h k t))

variable [CompleteSpace E]

theorem gradient_at_zero (ha : AnalyticAt ℝ B 0)
    (he : ∀ᶠ h : E in 𝓝 0, B (0,h) = 2 / (1 + ‖h‖^2)) :
    ∀ᶠ h : E in 𝓝 0, gradient B (0,h) = riesz h := by
  have ht : Tendsto (fun h : E => ((0 : ℝ), h)) (𝓝 0) (𝓝 (0 : (ℝ × E))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually ha.eventually_analyticAt, eventually_eventually_nhds.mpr he]
    with h hB hh
  ext k
  have hD : HasDerivAt (fun t : ℝ => B (0, h + t • k)) (partialH B (0,h) k) 0 := by
    have h0 : DifferentiableAt ℝ B (0, h + (0 : ℝ) • k) := by simpa using hB.differentiableAt
    simpa using along_deriv 0 h k 0 h0
  have ht' : Tendsto (fun t : ℝ => h + t • k) (𝓝 0) (𝓝 h) := by
    simpa using (line_deriv h k 0).continuousAt.tendsto
  have eq : (fun t : ℝ => B (0, h + t • k)) =ᶠ[𝓝 0] (fun t => 2 / (1 + ‖h + t • k‖^2)) :=
    ht'.eventually hh
  have hf := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).div
    ((line_deriv h k 0).norm_sq.const_add 1) (by dsimp; positivity)
  have hd := hD.unique (hf.congr_of_eventuallyEq eq)
  simp only [zero_smul, add_zero] at hd
  rw [gradient_apply, riesz_apply, hd, weight]
  field_simp
  ring

theorem gradient_deriv (ha : AnalyticAt ℝ B 0)
    (he : ∀ᶠ h : E in 𝓝 0, B (0,h) = 2 / (1 + ‖h‖^2)) :
    HasFDerivAt (fun h => gradient B (0,h)) (riesz (E := E)).toContinuousLinearMap 0 := by
  have eq : (fun h => gradient B (0,h)) =ᶠ[𝓝 (0 : E)] (riesz (E := E)).toContinuousLinearMap :=
    gradient_at_zero ha he
  exact eq.hasFDerivAt_iff.mpr (ContinuousLinearMap.hasFDerivAt _)

theorem exists_stationary (ha : AnalyticAt ℝ B 0)
    (he : ∀ᶠ h : E in 𝓝 0, B (0,h) = 2 / (1 + ‖h‖^2)) :
    ∃ g : ℝ → E, g 0 = 0 ∧ AnalyticAt ℝ g 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℝ), gradient B (z,g z) = 0 := by
  have hg : AnalyticAt ℝ (gradient B) ((0 : ℝ), (0 : E)) := gradient_analytic ha
  have hz : gradient B (0,0) = 0 := (gradient_at_zero ha he).self_of_nhds.trans (map_zero _)
  obtain ⟨U, V, g, hU, hu, _, _, h0, har, hvr, hsol⟩ :=
    hg.exists_analyticOnNhd_implicit hz riesz (gradient_deriv ha he)
  refine ⟨g, h0, har _ hu, ?_⟩
  filter_upwards [hU.mem_nhds hu] with z hz
  exact (hsol z hz _ (hvr z hz)).mpr rfl

end HeineShephard.Spectral.Peak
