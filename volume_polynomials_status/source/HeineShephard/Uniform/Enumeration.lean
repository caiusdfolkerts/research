module

public import HeineShephard.Uniform.Nets

/-! # Uniform recursive enumerability in Theorem 3

The two dimensions are inputs to a single semidecision procedure.
All rational entries are coded by triples (u,v,w) of natural numbers
denoting (u-v)/(w+1). Every rational centre and every radius has a code.
-/

@[expose] public section

namespace HeineShephard.Uniform

open MixedVolume Represented VolumePolynomials

abbrev Datum := ℕ × ℕ × List ℚ × ℚ
abbrev BallCode := ℕ × ℕ × List RationalCode.Code × RationalCode.Code

def InFamily (p : BallCode) : Prop :=
  0 < p.1 ∧ 0 < p.2.1 ∧
  ExteriorBall (coefficients p.1 p.2.1 (p.2.2.1.map RationalCode.eval))
    (RationalCode.eval p.2.2.2)

theorem all_centers {n d : ℕ} (a : Center n d) (r : ℚ) :
    ∃ l : List RationalCode.Code, ∃ t : RationalCode.Code,
      coefficients n d (l.map RationalCode.eval) = a ∧ RationalCode.eval t = r := by
  obtain ⟨w, hw⟩ := coefficients_surjective n d a
  obtain ⟨l, hl⟩ := Representation.onto w
  obtain ⟨t, ht⟩ := RationalCode.eval_surjective r
  exact ⟨l, t, (congrArg (coefficients n d) hl).trans hw, ht⟩

def AtScale (p : Datum × ℕ) : Prop :=
  0 < p.1.1 ∧ 0 < p.1.2.1 ∧ 0 < p.1.2.2.2 ∧
    FiniteTest p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2

theorem atScale_effective : EffectivePred AtScale := by
  have hn : PrimitivePred (fun p : Datum × ℕ => 0 < p.1.1) := by fun_prop
  have hd : PrimitivePred (fun p : Datum × ℕ => 0 < p.1.2.1) := by fun_prop
  refine hn.effective.and (hd.effective.and ?_)
  fun_prop

/-- A single recursively enumerable predicate for precisely the rational
closed balls disjoint from the normalized slice, in all positive dimensions. -/
theorem exterior_balls_re : REPred InFamily := by
  have h : REPred (fun c : BallCode => ∃ k, AtScale (decode (α := Datum) c, k)) :=
    effective_exists_re atScale_effective
  apply h.of_eq
  rintro ⟨n, d, l, t⟩
  change (∃ k, 0 < n ∧ 0 < d ∧ 0 < RationalCode.eval t ∧
    FiniteTest n d (l.map RationalCode.eval) (RationalCode.eval t) k) ↔
    0 < n ∧ 0 < d ∧ ExteriorBall (coefficients n d (l.map RationalCode.eval))
      (RationalCode.eval t)
  by_cases hd : 0 < d
  · simp only [exteriorBall_iff_finite hd, test_iff, exists_and_left]
  · simp [hd]

end HeineShephard.Uniform
