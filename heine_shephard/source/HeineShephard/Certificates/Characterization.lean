module

public import HeineShephard.Certificates.Balls
public import HeineShephard.Curvature.CurvatureCompletion
public import HeineShephard.Uniform.Enumeration

/-!
# Curvature characterization and finite rational witnesses

This joins the compactness and recovery proof to the rational
Positivstellensatz. The same chosen tables work for every input polynomial,
level and coefficient vector. Independence of the choice of valid rational
basis follows from the two implications for each such basis separately.
-/

@[expose] public section
noncomputable section

namespace HeineShephard

open VolumePolynomials MvPolynomial Curvature Certificates
variable {n d : ℕ} {B : Tables d}

theorem all_levels (hB : B.Valid) (c : Coefficients n d) :
    (∀ s, B.Feasible c s) ↔ c ∈ Normalized n d :=
  (hB.all_feasible_iff c).trans mem_normalized.symm

/-- Theorem 1(iii), including recovery of the centered bodies. -/
theorem curvature_criterion (hd : 2 ≤ d) :
    ∃ B : Tables d, B.Valid ∧ ∀ n (c : Coefficients n d),
      (∀ i, 0 ≤ c i) → c ≠ 0 →
      let z := (∑ i, c i)⁻¹ • c
      (c ∈ VolumeLocus n d ↔ ∀ s, B.Feasible z s) ∧
      ((∀ s, B.Feasible z s) ↔ ∃ y, B.Compatible z y) ∧
      ∀ y, B.Compatible z y ↔ ∃! K, B.RealizesMoments z y K := by
  obtain ⟨B, hB⟩ := Tables.exists_valid hd
  refine ⟨B, hB, fun n c hn hne => ?_⟩
  have hs : 0 < ∑ i, c i := by
    apply Finset.sum_pos' (fun i _ => hn i)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_univ i, (hn i).lt_of_ne (Ne.symm hi)⟩
  let z := (∑ i, c i)⁻¹ • c
  have hz : InSimplex z :=
    ⟨fun i => mul_nonneg (inv_pos.mpr hs).le (hn i), by
      simp only [z, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']⟩
  exact ⟨(normalize_iff hB.pos hs).trans (all_levels hB z).symm,
    B.all_feasible_iff_compatible z,
    fun y => hB.compatible_iff.trans (and_iff_right hz)⟩

theorem basis_certificate_iff (hB : B.Valid) (p : MvPolynomial (MultiIndex n d) ℚ) :
    B.HasCertificate p ↔
      ∀ c ∈ Normalized n d, 0 < eval₂ (algebraMap ℚ ℝ) c p := by
  rw [B.certificate_iff_positive]
  simp only [all_levels hB]

/-- For d ≥ 2 use the finite systems (4.5), (4.7), (4.8).
In dimension one there are no moment variables. -/
def CurvatureCertificate {n : ℕ} : {d : ℕ} → MvPolynomial (MultiIndex n d) ℚ → Prop
  | 0, _ => False
  | 1, p => Certified (linearSystem n) p
  | k + 2, p => ∃ B : Tables (k + 2), B.Valid ∧ B.HasCertificate p

/-- Lemma 4.3, all positive dimensions, no free geometric assumptions. -/
theorem curvature_certificate_iff (hd : 0 < d) (p : MvPolynomial (MultiIndex n d) ℚ) :
    CurvatureCertificate p ↔
      ∀ c ∈ Normalized n d, 0 < eval₂ (algebraMap ℚ ℝ) c p := by
  match d with
  | 0 => omega
  | 1 => exact linear_certificate_iff p
  | k + 2 =>
    obtain ⟨B, hB⟩ := Tables.exists_valid (d := k + 2) (by omega)
    exact ⟨fun ⟨_, h, hp⟩ => (basis_certificate_iff h p).mp hp,
      fun h => ⟨B, hB, (basis_certificate_iff hB p).mpr h⟩⟩

theorem any_valid_basis (hB : B.Valid) (p : MvPolynomial (MultiIndex n d) ℚ) :
    CurvatureCertificate p ↔ B.HasCertificate p :=
  (curvature_certificate_iff hB.pos p).trans (basis_certificate_iff hB p).symm

theorem certified_ball_iff (hd : 0 < d) (a : Center n d) (r : ℚ) :
    ExteriorBall a r ↔ 0 < r ∧ CurvatureCertificate (ballPolynomial a r) := by
  constructor
  · intro h
    exact ⟨h.1, (curvature_certificate_iff hd _).mpr ((ball_iff_positive a h.1).mp h)⟩
  · rintro ⟨hr, h⟩
    exact (ball_iff_positive a hr).mpr ((curvature_certificate_iff hd _).mp h)

/-- A failed rational input is witnessed either by a negative entry
or by a violated certified ball inequality, tested entirely over ℚ. -/
theorem rational_nonmember_iff (hd : 0 < d) (q : Center n d) :
    (fun i => (q i : ℝ)) ∉ VolumeLocus n d ↔ (∃ i, q i < 0) ∨
      ∃ (a : Center n d) (r : ℚ), 0 < r ∧ CurvatureCertificate (ballPolynomial a r) ∧
        (∑ i, (q i - (∑ j, q j) * a i) ^ 2) < r ^ 2 * (∑ j, q j) ^ 2 := by
  rw [equation_1_2 hd]
  simp only [certified_ball_iff hd, not_and_or, not_forall, not_le, exists_prop, Rat.cast_lt_zero]
  simp only [and_assoc]
  refine or_congr Iff.rfl (exists_congr fun a => exists_congr fun r =>
    and_congr_right fun _ => and_congr_right fun _ => ?_)
  norm_cast

end HeineShephard
