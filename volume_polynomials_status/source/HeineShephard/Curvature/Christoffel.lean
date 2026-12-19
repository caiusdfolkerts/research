module

public import HeineShephard.Curvature.Distribution
public import HeineShephard.Curvature.RecoveryUniform

/-!
# The translation ambiguity in the Christoffel problem

The mixed-volume characterization of the measure gives translation
invariance for arbitrary bodies. Recovery outside degree one then implies
that two bodies with the same measure differ by a translation.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory MvPolynomial ConvexBody VolumePolynomials
open scoped Pointwise RealInnerProductSpace

variable {d : ℕ} {K L : EBody d} {μ ν : FiniteMeasure (Sphere d)}

theorem isCurvatureMeasure_iff_mixedVolume (hd : 2 ≤ d) :
    IsCurvatureMeasure K μ ↔ ∀ M : EBody d,
      (∫ u, support M u ∂(μ : Measure (Sphere d))) =
        ((d - 1 : ℕ) : ℝ) * ((kappa d)⁻¹ * mixedVolume (withBalls K M)) := by
  refine ⟨fun h => h.mixedVolume_pairing hd, ?_⟩
  intro h l p hp
  obtain ⟨ν, hν, _⟩ := exists_unique_curvatureMeasure hd K
  obtain ⟨A, B, _, _, he⟩ := exists_isC2Plus_sub_eq (contDiffOn_extension p) (extension_hom p)
  have hf (u : Sphere d) : sphereEval p u = support A u - support B u := by
    rw [sphereEval_apply, ← extension_sphere, he]
    rfl
  have hi (M : EBody d) (ρ : FiniteMeasure (Sphere d)) :
      Integrable (support M) (ρ : Measure (Sphere d)) :=
    (continuous_spherical_support M).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← hν l p hp]
  simp_rw [hf]
  rw [integral_sub (hi A μ) (hi B μ), integral_sub (hi A ν) (hi B ν), h A, h B,
    hν.mixedVolume_pairing hd A, hν.mixedVolume_pairing hd B]

theorem IsCurvatureMeasure.translate (h : IsCurvatureMeasure K μ) (hd : 2 ≤ d)
    (x : Euclid d) : IsCurvatureMeasure (translateBody x K) μ := by
  rw [isCurvatureMeasure_iff_mixedVolume hd]
  intro M
  have he : withBalls (translateBody x K) M =
      fun i => (if i.val = 0 then x else 0) +ᵥ withBalls K M i := by
    have ht : translateBody x K = x +ᵥ K := by
      apply ConvexBody.ext
      rw [coe_translateBody, ConvexBody.coe_vadd]
    funext i
    by_cases hi : i.val = 0 <;> simp [withBalls, hi, ht]
  rw [he, mixedVolume_vadd, h.mixedVolume_pairing hd]

theorem eq_center_of_measure (hd : 2 ≤ d) (hK : IsCurvatureMeasure K μ)
    (hL : IsCurvatureMeasure L μ) : center K = center L := by
  obtain ⟨B, hB⟩ := Tables.exists_valid hd
  apply hB.bodyMoments_injective (centered_center hB.pos K) (centered_center hB.pos L)
  funext a
  exact ((hK.translate hd (-steiner K)).moment (hB.harmonic a)).symm.trans
    ((hL.translate hd (-steiner L)).moment (hB.harmonic a))

theorem IsCurvatureMeasure.eq_iff_center (hK : IsCurvatureMeasure K μ)
    (hL : IsCurvatureMeasure L ν) (hd : 2 ≤ d) :
    μ = ν ↔ center K = center L := by
  constructor
  · rintro rfl
    exact eq_center_of_measure hd hK hL
  intro h
  have hm : IsCurvatureMeasure (center L) μ := h ▸ hK.translate hd (-steiner K)
  exact hm.unique (by omega) (hL.translate hd (-steiner L))

theorem IsCurvatureMeasure.eq_iff_translate (hK : IsCurvatureMeasure K μ)
    (hL : IsCurvatureMeasure L ν) (hd : 2 ≤ d) :
    μ = ν ↔ ∃ x : Euclid d, L = translateBody x K := by
  constructor
  · intro h
    have he := (hK.eq_iff_center hL hd).mp h
    refine ⟨steiner L - steiner K, support_ext fun u => ?_⟩
    have hu := congrArg (fun M => support M u) he
    simp only [support_center] at hu
    rw [support_translate, inner_sub_left]
    linarith
  · rintro ⟨x, rfl⟩
    exact (hK.translate hd x).unique (by omega) hL

end HeineShephard.Curvature
