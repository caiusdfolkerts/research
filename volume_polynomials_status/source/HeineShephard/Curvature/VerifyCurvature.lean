module

public import HeineShephard.Curvature.VerifyFinite
public import HeineShephard.Curvature.EffectiveTables
public import HeineShephard.Certificates.Characterization

/-!
# The finite rational proof checker at curvature levels

The system data and target are serialized separately from the candidate
witness. The primitive-recursive verifier accepts a finite witness at some
level exactly for the polynomials in Lemma 4.3, including dimension one.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature.Checker

open MvPolynomial Certificates VolumePolynomials

variable {d n : ℕ}

/-- Finite input for the checker, using the fixed rational harmonic tables. -/
def levelInput {n : ℕ} : {d : ℕ} → MvPolynomial (MultiIndex n d) ℚ → ℕ → Input
  | 1, p, _ => package (linearSystem n) p
  | d, p, s => package ((Data.tables d).system n s) (rename Sum.inl p)

theorem certificate_iff_check (hd : 0 < d) (p : MvPolynomial (MultiIndex n d) ℚ) :
    CurvatureCertificate p ↔
      ∃ s w, verify (levelInput p s).1 (levelInput p s).2 w = true := by
  match d with
  | 0 => omega
  | 1 => simp only [CurvatureCertificate, levelInput, package_iff, exists_const]
  | k + 2 =>
    rw [any_valid_basis (Data.tables_valid (by omega : 2 ≤ k + 2))]
    simp only [Tables.HasCertificate, levelInput, package_iff]

theorem positivity_iff_check (hd : 0 < d) (p : MvPolynomial (MultiIndex n d) ℚ) :
    (∀ c ∈ Normalized n d, 0 < eval₂ (algebraMap ℚ ℝ) c p) ↔
      ∃ s w, verify (levelInput p s).1 (levelInput p s).2 w = true :=
  (curvature_certificate_iff hd p).symm.trans (certificate_iff_check hd p)

theorem exterior_iff_check (hd : 0 < d) (a : Center n d) (r : ℚ) :
    ExteriorBall a r ↔ 0 < r ∧
      ∃ s w, verify (levelInput (ballPolynomial a r) s).1
        (levelInput (ballPolynomial a r) s).2 w = true := by
  rw [certified_ball_iff hd, certificate_iff_check hd]

end HeineShephard.Curvature.Checker
