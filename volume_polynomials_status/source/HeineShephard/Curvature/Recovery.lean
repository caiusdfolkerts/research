module

public import HeineShephard.Curvature.PairingLimits

/-!
# Identification and uniqueness of the recovered bodies

Orthogonality extracts each fixed coefficient from (4.6). Along the
common subsequence the support pairings converge, whereas the multiplier
tends to one. This identifies every compatible array with the moments
of a realizing tuple and shows that the centered tuple is unique.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature.Tables

open MeasureTheory Filter MvPolynomial VolumePolynomials
open scoped Topology

variable {n d : ℕ} {B : Tables d} {K L : EBody d} {k : ℕ} {y : B.Mode → ℝ}

theorem Valid.orthogonal (hB : B.Valid) {a b : B.Mode} (hne : a ≠ b) :
    (∫ u, value (B.basisPoly a) u * value (B.basisPoly b) u ∂σ d) = 0 := by
  by_cases hl : a.val.1 = b.val.1
  · rcases a with ⟨⟨l, i⟩, ha⟩
    rcases b with ⟨⟨m, j⟩, hb⟩
    change l = m at hl
    subst m
    have hij : i ≠ j := by intro hij; subst j; exact hne rfl
    rw [integral_value_mul hB.pos, Tables.basisPoly, Tables.basisPoly, (hB.basis l).orthogonal i j ha.2 hb.2 hij, Rat.cast_zero]
  · exact integral_harmonic_mul (hB.harmonic a) (hB.harmonic b) hl

theorem pairing_candidate (hs : Supports K (B.candidate y k)) (p : Poly d) :
    pairing p (support K) =
      ∑ a ∈ B.active k, ((B.weight k a : ℝ) * y a) *
        ∫ u, value p u * value (B.basisPoly a) u ∂σ d := by
  have he (u : Sphere d) : value p u * support K u =
      ∑ a ∈ B.active k, ((B.weight k a : ℝ) * y a) *
        (value p u * value (B.basisPoly a) u) := by
    rw [support, hs, candidate, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, eval_C, mul_left_comm]
    rfl
  unfold pairing
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
  simp only [integral_const_mul]

theorem Valid.candidate_moment (hB : B.Valid) (hs : Supports K (B.candidate y k)) (a : B.Mode)
    (ha : a.val.1 ≤ k) :
    B.bodyMoments K a = (B.multiplier k a.val.1 : ℝ) * y a := by
  rw [bodyMoments, moment, pairing_candidate hs, Finset.sum_eq_single_of_mem a (B.mem_active.mpr ha)]
  · have he : (∫ u, value (B.basisPoly a) u * value (B.basisPoly a) u ∂σ d) =
        (B.gamma a : ℝ) := by
      rw [integral_value_mul hB.pos, Tables.gamma, sq]
    rw [he, Tables.weight, Rat.cast_div, Rat.cast_mul]
    have h₁ := (hB.gamma a).ne'
    have h₂ := hB.factor a
    field_simp
  · intro b _ hb
    rw [hB.orthogonal hb.symm, mul_zero]

theorem Valid.candidate_centered (hB : B.Valid) (hs : Supports K (B.candidate y k)) :
    Centered K := by
  intro u
  rw [(hB.basis 1).projection_eq hB.pos (continuous_spherical_support K)]
  apply Finset.sum_eq_zero
  intro b _
  have hzero : pairing (B.H 1 b) (support K) = 0 := by
    rw [pairing_candidate hs]
    apply Finset.sum_eq_zero
    intro a _
    rw [integral_harmonic_mul ((hB.basis 1).harmonic b b.isLt)
      (hB.harmonic a) a.property.1.symm, mul_zero]
  rw [hzero, zero_div, zero_mul]

theorem Valid.bodyMoments_injective (hB : B.Valid) (hK : Centered K) (hL : Centered L)
    (h : B.bodyMoments K = B.bodyMoments L) : K = L := by
  apply support_ext
  intro u
  have ht (k : ℕ) : smooth hB.pos k K = smooth hB.pos k L := by
    apply Supports.unique (hB.candidate_supports hK k)
    rw [h]
    exact hB.candidate_supports hL k
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_smooth_point hB.pos K u)
    (tendsto_smooth_point hB.pos L u) (Eventually.of_forall fun k => by simp only [ht])

theorem Valid.limit_moments (hB : B.Valid) {G : ℕ → EBody d} {φ : ℕ → ℕ}
    (ht : Tendsto G atTop (𝓝 K)) (hφ : Tendsto φ atTop atTop)
    (hs : ∀ k, Supports (G k) (B.candidate y (φ k))) :
    Centered K ∧ B.bodyMoments K = y := by
  constructor
  · intro u
    refine tendsto_nhds_unique_of_eventuallyEq
      (tendsto_support_integral hB.pos ht (continuous_zonal 1 u)) tendsto_const_nhds ?_
    exact Eventually.of_forall fun k => hB.candidate_centered (hs k) u
  · funext a
    have hm : Tendsto (fun k => B.bodyMoments (G k) a) atTop (𝓝 (B.bodyMoments K a)) :=
      (tendsto_support_integral hB.pos ht (continuous_value (B.basisPoly a))).const_mul _
    have hm' : Tendsto (fun k => (B.multiplier (φ k) a.val.1 : ℝ) * y a)
        atTop (𝓝 (y a)) := by
      simpa only [one_mul, Function.comp_apply] using
        ((hB.tendsto_multiplier a.val.1).comp hφ).mul_const (y a)
    apply tendsto_nhds_unique_of_eventuallyEq hm hm'
    filter_upwards [hφ.eventually (eventually_ge_atTop a.val.1)] with k hk
    exact hB.candidate_moment (hs k) a hk

theorem Compatible.recover {c : Coefficients n d} {y : B.Moments n}
    (h : B.Compatible c y) (hB : B.Valid) :
    ∃! K : Fin n → EBody d, normalized K = c ∧
      ∀ i, WithinRadius (K i) ∧ Centered (K i) ∧ B.bodyMoments (K i) = y i := by
  obtain ⟨K, hK, hc, φ, L, hφ, hL, _, hs⟩ :=
    h.select hB.pos hB.dense hB.tendsto_errorSq
  have hr (i : Fin n) : Centered (K i) ∧ B.bodyMoments (K i) = y i :=
    hB.limit_moments (tendsto_pi_nhds.mp hL i) hφ (fun k => hs k i)
  refine ⟨K, ⟨hc, fun i => ⟨hK i, hr i⟩⟩, ?_⟩
  rintro J ⟨_, hJ⟩
  funext i
  exact hB.bodyMoments_injective (hJ i).2.1 (hr i).1 ((hJ i).2.2.trans (hr i).2.symm)

end HeineShephard.Curvature.Tables
