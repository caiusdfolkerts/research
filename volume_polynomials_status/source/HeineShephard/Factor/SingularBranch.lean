module

public import HeineShephard.Factor.PeakGradient
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Analytic continuation of a singular vector with fixed mean

Write the eigenvalue as the Rayleigh quotient and impose the
normalization by adding a rank-one term to the Euler equation. At a
maximizer the quotient has zero first derivative. The partial derivative
of the resulting equation is exactly the corrected gap form.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Singular

open Set Filter
open scoped Topology RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def quotient (A : E →L[ℝ] F) (f : E) : ℝ := ‖A f‖^2 / ‖f‖^2

def euler (m : E →L[ℝ] ℝ) (p : (E →L[ℝ] F) × E) : E →L[ℝ] ℝ :=
  quotient p.1 p.2 • innerSL ℝ p.2 - (innerSL ℝ (p.1 p.2)).comp p.1 + (m p.2 - 1) • m

theorem euler_apply (m : E →L[ℝ] ℝ) (A : E →L[ℝ] F) (f g : E) :
    euler m (A,f) g = quotient A f * ⟪f,g⟫ - ⟪A f,A g⟫ + (m f - 1) * m g := rfl

theorem evaluation_analytic (A : E →L[ℝ] F) (f : E) :
    AnalyticAt ℝ (fun p : (E →L[ℝ] F) × E => p.1 p.2) (A,f) :=
  ((ContinuousLinearMap.apply ℝ F (E' := E)).analyticAt_bilinear _).comp₂
    analyticAt_snd analyticAt_fst

theorem quotient_analytic (A : E →L[ℝ] F) {f : E} (hf : f ≠ 0) :
    AnalyticAt ℝ (fun p : (E →L[ℝ] F) × E => quotient p.1 p.2) (A,f) := by
  have hn := (Peak.normSq_analytic (A f)).comp_of_eq (evaluation_analytic A f) rfl
  have hd := (Peak.normSq_analytic f).comp_of_eq (analyticAt_snd (p := (A,f))) rfl
  exact hn.div hd (by exact pow_ne_zero _ (norm_ne_zero_iff.mpr hf))

private theorem analytic_inner {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {u : X → G} {x : X}
    (hu : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun p => innerSL ℝ (u p)) x :=
  ((innerSL ℝ (E := G)).analyticAt _).comp hu

private theorem analytic_scale {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {u : X → ℝ} {v : X → G} {x : X}
    (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun p => u p • v p) x := hu.smul hv

theorem euler_analytic (m : E →L[ℝ] ℝ) (A : E →L[ℝ] F) {f : E} (hf : f ≠ 0) :
    AnalyticAt ℝ (euler m) (A,f) := by
  have hu := analytic_scale (quotient_analytic A hf)
    (analytic_inner (analyticAt_snd (p := (A,f))))
  have hv : AnalyticAt ℝ (fun p : (E →L[ℝ] F) × E =>
      (innerSL ℝ (p.1 p.2)).comp p.1) (A,f) :=
    ((ContinuousLinearMap.compL ℝ E F ℝ).analyticAt_bilinear _).comp₂
      (analytic_inner (evaluation_analytic A f)) analyticAt_fst
  have hw : AnalyticAt ℝ (fun p : (E →L[ℝ] F) × E => m p.2 - 1) (A,f) :=
    ((m.analyticAt _).comp analyticAt_snd).sub analyticAt_const
  exact (hu.sub hv).add (analytic_scale hw analyticAt_const)

private theorem derivative_zero_scale {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : X → ℝ} {x : X}
    (hu : HasFDerivAt u (0 : X →L[ℝ] ℝ) x) (hz : u x = 0) (v : X →L[ℝ] Y) :
    HasFDerivAt (fun p => u p • v p) (0 : X →L[ℝ] Y) x := by
  simpa only [hz, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero] using!
    hu.smul v.hasFDerivAt

theorem euler_deriv (m : E →L[ℝ] ℝ) (A : E →L[ℝ] F) {f : E} (hf : f ≠ 0)
    (hmax : IsLocalMax (quotient A) f)
    (L : E ≃L[ℝ] (E →L[ℝ] ℝ))
    (hL : ∀ v w, L v w = quotient A f * ⟪v,w⟫ - ⟪A v,A w⟫ + m v * m w) :
    HasFDerivAt (fun g => euler m (A,g)) L.toContinuousLinearMap f := by
  have ha : AnalyticAt ℝ (quotient A) f := (quotient_analytic A hf).curry_right
  have hd := ha.differentiableAt.hasFDerivAt
  rw [hmax.fderiv_eq_zero] at hd
  have hz := derivative_zero_scale (hd.sub_const (quotient A f)) (sub_self _)
    (innerSL ℝ (E := E))
  have he : (fun g => euler m (A,g)) = (fun g =>
      (L.toContinuousLinearMap g - m) + (quotient A g - quotient A f) • innerSL ℝ g) := by
    funext g
    ext w
    change euler m (A,g) w = L g w - m w + (quotient A g - quotient A f) * ⟪g,w⟫
    rw [euler_apply, hL]
    ring
  rw [he]
  simpa only [add_zero] using! (L.toContinuousLinearMap.hasFDerivAt.sub_const m).add hz

variable [CompleteSpace E] [CompleteSpace F]

theorem exists_branch (m : E →L[ℝ] ℝ) (A : E →L[ℝ] F) {f : E} (hf : f ≠ 0)
    (hmax : IsLocalMax (quotient A) f) (hz : euler m (A,f) = 0)
    (L : E ≃L[ℝ] (E →L[ℝ] ℝ))
    (hL : ∀ v w, L v w = quotient A f * ⟪v,w⟫ - ⟪A v,A w⟫ + m v * m w) :
    ∃ u : (E →L[ℝ] F) → E, u A = f ∧ AnalyticAt ℝ u A ∧
      ∀ᶠ C in 𝓝 A, euler m (C, u C) = 0 := by
  obtain ⟨U,V,u,hU,hu,_,_,h0,har,hvr,hsol⟩ :=
    (euler_analytic m A hf).exists_analyticOnNhd_implicit hz L (euler_deriv m A hf hmax L hL)
  refine ⟨u, h0, har _ hu, ?_⟩
  filter_upwards [hU.mem_nhds hu] with C hc
  exact (hsol C hc _ (hvr C hc)).mpr rfl

end HeineShephard.Spectral.Singular
