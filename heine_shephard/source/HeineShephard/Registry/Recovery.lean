module

public import HeineShephard.Curvature.RecoveryUniform
public import HeineShephard.Curvature.Center
public import HeineShephard.Certificates.Characterization

/-!
# Explicit interpretation of the finite curvature systems

These lemmas connect the computed tables to the rotation integral on actual
polynomials. They also relate finite real assignments, the restrictions of an
infinite array, and the geometric meaning of that array. The statement file
can therefore use the equations themselves without importing harmonic theory.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial VolumePolynomials Filter MeasureTheory Matrix.OrthogonalGroup
open scoped Topology Matrix

variable {d n : ℕ} {B : Tables d}

theorem sphere_probability (hd : 0 < d) : IsProbabilityMeasure (σ d) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  infer_instance

theorem Tables.Valid.harmonic_average (hb : B.Valid) (k l : ℕ) (b : Fin (B.count l))
    (u : Sphere d) :
    (B.mass k : ℝ)⁻¹ * (∫ U : Rotation d, peak U ^ k *
      eval (U.val *ᵥ u.val.ofLp) (castPoly (B.H l b)) ∂haar d) =
        (B.multiplier k l : ℝ) * eval u.val (castPoly (B.H l b)) := by
  have h := average_harmonic hb.dimension k ((hb.basis l).element b) u
  rw [hb.mass k, hb.multiplier k l]
  simpa only [average, RationalBasis.element_apply, value, coe_actSphere,
    toLinearIsometryEquiv_apply, WithLp.ofLp_toLp] using h

/-- The harmonic pairing (4.2) expressed without a harmonic-space predicate. -/
theorem trace_iff_pairings (K : EBody d) (μ : FiniteMeasure (Sphere d)) :
    IsCurvatureMeasure K μ ↔
    ∀ (l : ℕ) (q : MvPolynomial (Fin d) ℝ), q.IsHomogeneous l →
      (∑ i, pderiv i (pderiv i q)) = 0 →
      (∫ u, eval u.val q ∂(μ : Measure (Sphere d))) =
        (traceFactor d l : ℝ) * ∫ u : Sphere d, eval u.val q * support K u ∂σ d := by
  simp only [IsCurvatureMeasure, mem_harmonicSubmodule_iff, laplacian_apply, sphereEval_apply,
    and_imp]

theorem Tables.finite_completion (B : Tables d) (c : Coefficients n d) :
    (∀ s, ∃ w : B.Var n s → ℝ, B.coeffPart w = c ∧ B.Allowed w) ↔
      ∃ y : B.Moments n, ∀ s, B.Allowed (B.restrict s c y) := by
  simp only [← B.feasible_iff_finite, B.all_feasible_iff_compatible, Tables.Compatible,
    B.passes_iff_allowed]

theorem Tables.Valid.normalized_criterion (hb : B.Valid) (c : Coefficients n d)
    (hn : ∀ i, 0 ≤ c i) (hne : c ≠ 0) :
    let z := (∑ i, c i)⁻¹ • c
    c ∈ VolumeLocus n d ↔ ∀ s, ∃ w : B.Var n s → ℝ, B.coeffPart w = z ∧ B.Allowed w := by
  have hs : 0 < ∑ i, c i := by
    apply Finset.sum_pos' (fun i _ => hn i)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, (Finset.mem_univ i), (hn i).lt_of_ne (Ne.symm hi)⟩
  simp only [← B.feasible_iff_finite, all_levels hb]
  exact normalize_iff hb.pos hs

theorem Tables.Valid.of_restricted (hb : B.Valid) (c : Coefficients n d)
    (y : B.Moments n) (h : ∀ s, B.Allowed (B.restrict s c y)) :
    ∃! K : Fin n → EBody d,
      (∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → evaluate c t =
        (kappa d)⁻¹ * volume.real ((∑ i, t i • K i : EBody d) : Set (Euclid d))) ∧
      (∀ i, WithinRadius (K i) ∧ steiner (K i) = 0 ∧
        ∃ μ : FiniteMeasure (Sphere d), IsCurvatureMeasure (K i) μ ∧
          ∀ a : B.Mode, (∫ u, value (B.basisPoly a) u ∂(μ : Measure (Sphere d))) = y i a) ∧
      (∀ i k (u : Sphere d), |eval u.val (B.candidate (y i) k) - support (K i) u| ≤
        (radius d : ℝ) * Real.sqrt (B.errorSq k : ℝ)) ∧
      TendstoUniformly (fun k (x : Fin n × Sphere d) => eval x.2.val (B.candidate (y x.1) k))
        (fun x => Curvature.support (K x.1) x.2) atTop := by
  have hc : B.Compatible c y := fun s => (B.passes_iff_allowed (s := s)).mpr (h s)
  obtain ⟨K, hK, hu⟩ := hc.unique_realization hb
  refine ⟨K, ⟨?_, ?_, hK.candidate_error hb, hK.uniform_recovery hb⟩, ?_⟩
  · intro t ht
    rw [← hK.1, eval_normalized K t ht]
  · intro i
    obtain ⟨hr, h0, hμ⟩ := hK.2 i
    exact ⟨hr, (centered_iff hb.pos _).mp h0, hμ⟩
  · rintro L ⟨he, hm, -⟩
    apply hu L
    constructor
    · apply coefficients_eq_of_evaluate_nonneg
      intro t ht
      exact (eval_normalized L t ht).trans (he t ht).symm
    · intro i
      obtain ⟨hr, h0, hμ⟩ := hm i
      exact ⟨hr, (centered_iff hb.pos _).mpr h0, hμ⟩

end HeineShephard.Curvature
