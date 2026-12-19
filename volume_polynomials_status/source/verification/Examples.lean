module

import HeineShephard.Curvature.CertificateExample
meta import HeineShephard.Curvature.CertificateExample
meta import HeineShephard.Curvature.CertificateEnumeration

/-! # A certificate and a near miss

For the one point slice c = 1 the closed ball of radius 1/2 about 0
is disjoint. Its target is c² − 1/4. The witnesses on these two trials
are identical except for the constant margin. The theorem proves the
test is exact, independently of the two execution checks below.
-/

open HeineShephard.Curvature.Checker

example (δ : ℚ) :
    CheckBall ((1, 1, [], 1 / 2), oneVariableTrial δ) ↔ δ = 3 / 4 :=
  oneVariableTrial_iff δ

#guard test 1 1 (ballTarget 1 1 [] (1 / 2)) (oneVariableTrial (3 / 4))
#guard !(test 1 1 (ballTarget 1 1 [] (1 / 2)) (oneVariableTrial 1))
