module

public import HeineShephard.Certificates.Levels
public import VolumePolynomials.ClosedVolumeLocus
public import VolumePolynomials.QuadraticSeparation

/-!
# Exact rational balls and homogeneous inequalities

We use the full family of rational closed balls missing C, including all
strictly smaller radii. The norm on coefficient vectors is Euclidean,
regardless of the norm used in the ambient definition of convex bodies.
-/

@[expose] public section

noncomputable section

namespace HeineShephard

open VolumePolynomials QuadraticSeparation MvPolynomial Set Metric

variable {n d : ℕ}

abbrev Center (n d : ℕ) := MultiIndex n d → ℚ

theorem normalized_closed (n : ℕ) (hd : 0 < d) : IsClosed (Normalized n d) :=
  (isClosed_volumeLocus n d hd).inter
    (isClosed_eq (continuous_coefficientSum n d) continuous_const)

theorem normalized_compact (n : ℕ) (hd : 0 < d) : IsCompact (Normalized n d) := by
  refine (isCompact_univ_pi (fun _ : MultiIndex n d =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset (normalized_closed n hd) ?_
  intro c hc i _
  have hs := (mem_normalized.mp hc).1
  exact ⟨hs.1 i, hs.coord_le_one i⟩

/-- The set B of Theorem 3, using a closed Euclidean ball. -/
def ExteriorBall (a : Center n d) (r : ℚ) : Prop :=
  0 < r ∧ Disjoint (closedBall (ofRat a) (r : ℝ))
    ((WithLp.toLp 2) '' Normalized n d)

theorem exteriorBall_iff {a : Center n d} {r : ℚ} :
    ExteriorBall a r ↔ 0 < r ∧
      ∀ c ∈ Normalized n d, (r : ℝ) < dist (WithLp.toLp 2 c) (ofRat a) := by
  rw [ExteriorBall, Set.disjoint_left]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h c hc
    exact lt_of_not_ge fun hn => h (mem_closedBall.mpr hn) ⟨c, hc, rfl⟩
  · rintro h _ hx ⟨c, hc, rfl⟩
    exact (h c hc).not_ge (mem_closedBall.mp hx)

/-- The polynomial p_{a,r} to be certified in the ordinary coefficient variables. -/
def ballPolynomial (a : Center n d) (r : ℚ) : MvPolynomial (MultiIndex n d) ℚ :=
  (∑ i, (X i - C (a i)) ^ 2) - C (r ^ 2)

theorem eval_ballPolynomial (a : Center n d) (r : ℚ) (c : Coefficients n d) :
    eval₂ (algebraMap ℚ ℝ) c (ballPolynomial a r) =
      dist (WithLp.toLp 2 c) (ofRat a) ^ 2 - (r : ℝ) ^ 2 := by
  rw [dist_eq_norm, real_norm_sq_eq]
  change eval₂Hom (algebraMap ℚ ℝ) c _ = _
  simp only [ballPolynomial, map_sub, map_sum, map_pow, eval₂Hom_C, eval₂Hom_X',
    PiLp.sub_apply, ofRat_apply]
  rfl

theorem ball_iff_positive (a : Center n d) {r : ℚ} (hr : 0 < r) :
    ExteriorBall a r ↔
      ∀ c ∈ Normalized n d, 0 < eval₂ (algebraMap ℚ ℝ) c (ballPolynomial a r) := by
  rw [exteriorBall_iff, and_iff_right hr]
  simp only [eval_ballPolynomial, sub_pos, sq_lt_sq₀ (Rat.cast_nonneg.mpr hr.le) dist_nonneg]

theorem rational_ball_separation (hd : 0 < d) {c : Coefficients n d}
    (hc : c ∉ Normalized n d) :
    ∃ (a : Center n d) (r : ℚ), ExteriorBall a r ∧ dist (WithLp.toLp 2 c) (ofRat a) < (r : ℝ) := by
  let x := WithLp.toLp 2 c
  have hclosed : IsClosed ((WithLp.toLp 2) '' Normalized n d) :=
    ((normalized_compact n hd).image (PiLp.continuous_toLp 2 _)).isClosed
  have hx : x ∉ (WithLp.toLp 2) '' Normalized n d := by
    rintro ⟨y, hy, he⟩
    have he' : y = c := congrArg WithLp.ofLp he
    exact hc (he' ▸ hy)
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hx
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp denseRange_ofRat x (ε / 4) (by positivity)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  refine ⟨a, r, exteriorBall_iff.mpr ⟨Rat.cast_pos.mp (by linarith : (0 : ℝ) < r), ?_⟩,
    ha.trans hr⟩
  intro y hy
  have hy' : ε ≤ dist x (WithLp.toLp 2 y) := by
    by_contra! h
    exact he (by rw [mem_ball, dist_comm]; exact h) ⟨y, hy, rfl⟩
  have ht := dist_triangle x (ofRat a) (WithLp.toLp 2 y)
  rw [dist_comm (ofRat a)] at ht
  linarith

theorem normalize_iff (hd : 0 < d) {c : Coefficients n d} (hpos : 0 < ∑ i, c i) :
    c ∈ VolumeLocus n d ↔ (∑ i, c i)⁻¹ • c ∈ Normalized n d := by
  constructor
  · intro h
    refine ⟨smul_mem_volumeLocus hd h (inv_pos.mpr hpos).le, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
  · intro h
    simpa only [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] using
      smul_mem_volumeLocus hd h.1 hpos.le

/-- Every failed nonnegative instance strictly violates a rational homogeneous
inequality with a closed ball missing the normalized locus. -/
theorem strict_separation (hd : 0 < d) {c : Coefficients n d}
    (hn : ∀ i, 0 ≤ c i) (h : c ∉ VolumeLocus n d) :
    ∃ (a : Center n d) (r : ℚ), ExteriorBall a r ∧ quadratic a r (WithLp.toLp 2 c) < 0 := by
  have hne : WithLp.toLp 2 c ≠ 0 := by
    intro hc
    have hz : c = 0 := congrArg WithLp.ofLp hc
    exact h (hz.symm ▸ zero_mem_volumeLocus hd)
  have hs := total_pos hn hne
  obtain ⟨a, r, ha, hr⟩ := rational_ball_separation hd (mt (normalize_iff hd hs).mpr h)
  refine ⟨a, r, ha, ?_⟩
  rw [quadratic_eq_normalized _ _ _ hs.ne']
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hs)
    (sub_neg.mpr ((sq_lt_sq₀ dist_nonneg (Rat.cast_nonneg.mpr ha.1.le)).mpr hr))

theorem quadratic_criterion (hd : 0 < d) (c : Coefficients n d) :
    c ∈ VolumeLocus n d ↔ (∀ i, 0 ≤ c i) ∧
      ∀ (a : Center n d) (r : ℚ), ExteriorBall a r →
        0 ≤ quadratic a r (WithLp.toLp 2 c) := by
  constructor
  · intro h
    have hn : ∀ i, 0 ≤ c i := by obtain ⟨K, hK⟩ := h; exact hK.coefficients_nonnegative
    refine ⟨hn, fun a r ha => ?_⟩
    by_cases hz : WithLp.toLp 2 c = 0
    · rw [hz, quadratic_zero]
    have hs := total_pos hn hz
    have hdist := (exteriorBall_iff.mp ha).2 _ ((normalize_iff hd hs).mp h)
    rw [quadratic_eq_normalized _ _ _ hs.ne']
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
      ((sq_le_sq₀ (Rat.cast_nonneg.mpr ha.1.le) dist_nonneg).mpr hdist.le))
  · rintro ⟨hn, h⟩
    by_contra hc
    obtain ⟨a, r, ha, hr⟩ := strict_separation hd hn hc
    exact hr.not_ge (h a r ha)

/-- Equation (1.2) in ordinary coefficients, for every real input c. -/
theorem equation_1_2 (hd : 0 < d) (c : Coefficients n d) :
    c ∈ VolumeLocus n d ↔ (∀ i, 0 ≤ c i) ∧
      ∀ (a : Center n d) (r : ℚ), ExteriorBall a r →
        (r : ℝ) ^ 2 * (∑ i, c i) ^ 2 ≤ ∑ i, (c i - (∑ j, c j) * (a i : ℝ)) ^ 2 := by
  rw [quadratic_criterion hd]
  simp only [quadratic_eq_sum, sub_nonneg]
  rfl

end HeineShephard
