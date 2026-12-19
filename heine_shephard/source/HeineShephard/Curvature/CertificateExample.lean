module

public import HeineShephard.Curvature.CertificateRejection

/-!
# A concrete test of the rational checker

In dimension one with one coefficient c, the normalized slice is c = 1.
For the ball of radius 1/2 about zero the margin 3/4 is certified by
c² − 1/4 − 3/4 = (c − 1)² + (1² + 1²)(c − 1).
The same proposed identity with a different margin fails.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

def oneVariableTrial (δ : ℚ) : Trial :=
  (0, δ, [minus (atom (coeffName [1])) (const 1)], [[], [const 1, const 1]])

theorem oneVariableTrial_iff (δ : ℚ) :
    CheckBall ((1, 1, [], 1 / 2), oneVariableTrial δ) ↔ δ = 3 / 4 := by
  have hi : Data.indices 1 1 = [[1]] := by decide
  simp only [CheckBall, oneVariableTrial, test, compile, ite_true, verify_iff, Accept,
    linearGenerators, simplex, sumCoeff, squaresCoeff, ballTarget, hi, total, Data.coordinate,
    List.flatMap_cons, List.map_cons, List.flatMap_nil, List.map_nil, List.append_nil,
    List.getD_nil, List.sum_cons, List.sum_nil, weighted, squares, equal_iff]
  simp [List.range_succ, List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨_, h⟩
    have he := congrArg (MvPolynomial.eval fun _ : ℕ => (0 : ℚ)) h
    simp at he
    linarith
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    have h : MvPolynomial.C (2 ^ 2 : ℚ)⁻¹ + MvPolynomial.C (3 / 4 : ℚ) =
        (1 : MvPolynomial ℕ ℚ) := by rw [← map_add]; norm_num
    linear_combination -h

end HeineShephard.Curvature.Checker
