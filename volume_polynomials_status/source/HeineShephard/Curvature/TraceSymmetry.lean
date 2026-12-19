module

public import HeineShephard.Curvature.ClassicalFormula
public import HeineShephard.Curvature.FirstArea
public import PaperLib.Geometry.Convex.MixedVolume.SmoothSymmetry
public import PaperLib.Geometry.Convex.MixedVolume.Properties

/-!
# Self-adjointness of the trace of the tangential Hessian

The mixed volume with the remaining arguments equal to balls gives the
trace pairing, including the factor d − 1. Symmetry and decomposition of
C² data as differences of strictly convex supports give self-adjointness.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open ConvexBody MeasureTheory
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {F G : Euclid d → ℝ} {K L : EBody d}

def traceDensity (F : Euclid d → ℝ) (u : Sphere d) : ℝ :=
  LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ (tangentialHessian F u.val)

theorem traceDensity_extension (p : MvPolynomial (Fin d) ℝ) (u : Sphere d) :
    traceDensity (extension p) u = traceValue p u :=
  (traceValue_eq_trace p u).symm

private theorem mixed_trace (hd : 2 ≤ d) (F : Euclid d → ℝ) (u : Sphere d) :
    LinearMap.mixedDiscriminant
      (fun j : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ) =>
        if j.val = 0 then tangentialHessian F u.val else LinearMap.id) =
    (1 / ((d - 1 : ℕ) : ℝ)) * traceDensity F u := by
  have he := finrank_orth_span_sphere (by omega : 1 ≤ d) u
  have hm : 1 ≤ Module.finrank ℝ (ℝ ∙ u.val)ᗮ := by rw [he]; omega
  rw [LinearMap.mixedDiscriminant_if_zero_id hm, he]
  rfl

theorem continuous_traceDensity (hd : 2 ≤ d)
    (hc : ContDiffOn ℝ 2 F ({0}ᶜ : Set (Euclid d)))
    (hh : ∀ x (r : ℝ), 0 ≤ r → F (r • x) = r * F x) :
    Continuous (traceDensity F) := by
  let H := fun j : Fin (d - 1) => if j.val = 0 then F else (unitBall d).innerSupportFun
  have hH (j : Fin (d - 1)) : ContDiffOn ℝ 2 (H j) ({0}ᶜ : Set (Euclid d)) := by
    unfold H
    split
    · exact hc
    · exact (isC2Plus_iff.mp (isC2Plus_unitBall d)).1
  have hhom (j : Fin (d - 1)) (v : Euclid d) (r : ℝ) (hr : 0 ≤ r) :
      H j (r • v) = r * H j v := by
    unfold H
    split
    · exact hh v r hr
    · exact innerSupportFun_smul_of_nonneg _ _ hr
  have he (u : Sphere d) :
      traceDensity F u = ((d - 1 : ℕ) : ℝ) * LinearMap.mixedDiscriminant
        (fun j => tangentialHessian (H (finCongr
          (finrank_orth_span_sphere (by omega : 1 ≤ d) u) j)) u.val) := by
    have ht (j : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ)) :
        tangentialHessian (H (finCongr
          (finrank_orth_span_sphere (by omega : 1 ≤ d) u) j)) u.val =
        if j.val = 0 then tangentialHessian F u.val else LinearMap.id := by
      by_cases hj : j.val = 0 <;> simp [H, hj, tangentialHessian_unitBall]
    simp_rw [ht, mixed_trace hd, ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr
      (by omega : d - 1 ≠ 0) : ((d - 1 : ℕ) : ℝ) ≠ 0), one_mul]
  rw [funext he]
  exact continuous_const.mul
    (continuous_mixedDiscriminant_tangentialHessian (by omega : 1 ≤ d) hH hhom)

def withBalls (K L : EBody d) (i : Fin d) : EBody d :=
  if i.val = 0 then K else if i.val = 1 then L else unitBall d

theorem mixedVolume_withBalls_comm (hd : 2 ≤ d) (K L : EBody d) :
    mixedVolume (withBalls K L) = mixedVolume (withBalls L K) := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have he : withBalls L K = withBalls K L ∘ Equiv.swap a b := by
    funext i
    by_cases ha : i = a
    · simp only [ha, Function.comp_apply, Equiv.swap_apply_left]
      simp [withBalls, a, b]
    by_cases hb : i = b
    · simp only [hb, Function.comp_apply, Equiv.swap_apply_right]
      simp [withBalls, a, b]
    have hi : i.val ≠ 0 := fun h => ha (Fin.ext h)
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha hb]
    simp [withBalls, hi, show i.val ≠ 1 from fun h => hb (Fin.ext h)]
  rw [he, mixedVolume_comp_perm]

theorem mixedVolume_trace (hd : 2 ≤ d) (K : EBody d) (hL : L.IsC2Plus) :
    (∫ u : Sphere d, support K u * traceDensity L.innerSupportFun u ∂σ d) =
      ((d - 1 : ℕ) : ℝ) * ((kappa d)⁻¹ * mixedVolume (withBalls K L)) := by
  have h₁ : 1 ≤ d := by omega
  have hc (i : Fin d) (hi : i.val ≠ 0) : (withBalls K L i).IsC2Plus := by
    rw [withBalls, ite_eq_right hi]
    split
    · exact hL
    · exact isC2Plus_unitBall _
  have he (u : Sphere d) :
      (withBalls K L ⟨0, h₁⟩).innerSupportFun u.val *
        LinearMap.mixedDiscriminant
          (fun j => tangentialHessian (withBalls K L (tailIdx h₁ u j)).innerSupportFun u.val) =
        (1 / ((d - 1 : ℕ) : ℝ)) * (support K u * traceDensity L.innerSupportFun u) := by
    have ht (j : Fin (Module.finrank ℝ (ℝ ∙ u.val)ᗮ)) :
        tangentialHessian (withBalls K L (tailIdx h₁ u j)).innerSupportFun u.val =
          if j.val = 0 then tangentialHessian L.innerSupportFun u.val else LinearMap.id := by
      by_cases hj : j.val = 0 <;> simp [withBalls, hj, tangentialHessian_unitBall]
    simp_rw [ht, mixed_trace hd]
    rw [mul_left_comm]
    rfl
  rw [integral_normalize h₁, mixedVolume_eq_integral_of_isC2Plus h₁ hc]
  simp_rw [he, integral_const_mul]
  have hn : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private def TraceSymmetric (F G : Euclid d → ℝ) : Prop :=
  (∫ u : Sphere d, F u.val * traceDensity G u ∂σ d) =
    ∫ u : Sphere d, G u.val * traceDensity F u ∂σ d

private theorem traceSymmetric_extension (hd : 2 ≤ d)
    (hc : ContDiffOn ℝ 2 F ({0}ᶜ : Set (Euclid d)))
    (hh : ∀ x (r : ℝ), 0 ≤ r → F (r • x) = r * F x)
    (gc : ContDiffOn ℝ 2 G ({0}ᶜ : Set (Euclid d)))
    (gh : ∀ x (r : ℝ), 0 ≤ r → G (r • x) = r * G x)
    (h : ∀ L : EBody d, L.IsC2Plus → TraceSymmetric G L.innerSupportFun) :
    TraceSymmetric F G := by
  obtain ⟨A, B, hA, hB, he⟩ := exists_isC2Plus_sub_eq hc hh
  have htr (u : Sphere d) :
      traceDensity F u = traceDensity A.innerSupportFun u - traceDensity B.innerSupportFun u := by
    have ha : A.innerSupportFun = fun x => F x + B.innerSupportFun x := by
      funext x
      rw [he, sub_add_cancel]
    unfold traceDensity
    rw [ha, tangentialHessian_add_of_contDiffOn hc (isC2Plus_iff.mp hB).1 (sphere_ne_zero u),
      map_add, add_sub_cancel_right]
  have ih (M : EBody d) :
      Integrable (fun u : Sphere d => M.innerSupportFun u.val * traceDensity G u) (σ d) :=
    ((continuous_spherical_support M).mul (continuous_traceDensity hd gc gh)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have ig (M : EBody d) (hm : M.IsC2Plus) :
      Integrable (fun u : Sphere d => G u.val * traceDensity M.innerSupportFun u) (σ d) :=
    ((gc.continuousOn.comp_continuous continuous_subtype_val sphere_ne_zero).mul
      (continuous_traceDensity hd (isC2Plus_iff.mp hm).1
        (fun x _ hr => M.innerSupportFun_smul_of_nonneg x hr))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
  unfold TraceSymmetric
  simp_rw [he, htr, sub_mul, mul_sub]
  rw [integral_sub (ih A) (ih B), integral_sub (ig A hA) (ig B hB)]
  exact congrArg₂ (· - ·) (Eq.symm (h A hA)) (Eq.symm (h B hB))

theorem trace_symmetric (hd : 2 ≤ d)
    (hc : ContDiffOn ℝ 2 F ({0}ᶜ : Set (Euclid d)))
    (hh : ∀ x (r : ℝ), 0 ≤ r → F (r • x) = r * F x)
    (gc : ContDiffOn ℝ 2 G ({0}ᶜ : Set (Euclid d)))
    (gh : ∀ x (r : ℝ), 0 ≤ r → G (r • x) = r * G x) :
    (∫ u : Sphere d, F u.val * traceDensity G u ∂σ d) =
      ∫ u : Sphere d, G u.val * traceDensity F u ∂σ d := by
  apply traceSymmetric_extension hd hc hh gc gh
  intro A hA
  apply traceSymmetric_extension hd gc gh (isC2Plus_iff.mp hA).1
    (fun x _ hr => A.innerSupportFun_smul_of_nonneg x hr)
  intro B hB
  exact (mixedVolume_trace hd A hB).trans
    ((mixedVolume_withBalls_comm hd A B) ▸ (mixedVolume_trace hd B hA).symm)

end HeineShephard.Curvature
