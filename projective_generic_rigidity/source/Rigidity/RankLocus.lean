module
public import Rigidity.ComponentDensity
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open LinearMap Module MvPolynomial
variable {I E W : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]

private theorem linearPolynomial (f : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ p : MvPolynomial I ℝ, ∀ y, eval y p = f y := by
  classical
  refine ⟨∑ i, X i * C (f (Pi.single i 1)), fun y => ?_⟩
  have eq : ∑ i, y i • (Pi.single i 1 : I → ℝ) = y := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa using congrArg f eq

/-- Compress a family of operators to a square map on the image at x.
Its determinant certifies a rank lower bound wherever it is nonzero. -/
theorem kernelMinor (A : (I → ℝ) →ₗ[ℝ] E →ₗ[ℝ] W) (x : I → ℝ) :
    ∃ p : MvPolynomial I ℝ, eval x p ≠ 0 ∧
      ∀ y, eval y p ≠ 0 → finrank ℝ (ker (A y)) ≤ finrank ℝ (ker (A x)) := by
  classical
  let R := LinearMap.range (A x)
  obtain ⟨s,hs⟩ := (A x).rangeRestrict.exists_rightInverse_of_surjective (A x).range_rangeRestrict
  obtain ⟨t,ht⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  let B : (I → ℝ) →ₗ[ℝ] Module.End ℝ R :=
    { toFun := fun y => t.comp ((A y).comp s)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have bx : B x = 1 := by
    have eq : (A x).comp s = R.subtype := by
      exact congrArg (fun g => R.subtype.comp g) hs
    change t.comp ((A x).comp s) = _
    rw [eq, ht]
    rfl
  let b := finBasis ℝ R
  let entry (i j : Fin (finrank ℝ R)) : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => toMatrix b b (B y) i j
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  choose p hp using fun i j => linearPolynomial (entry i j)
  let M := Matrix.of p
  have detEval (y : I → ℝ) : eval y M.det = (B y).det := by
    rw [RingHom.map_det, ← det_toMatrix b]
    congr 1
    ext i j
    exact hp i j y
  refine ⟨M.det, by rw [detEval, bx, map_one]; exact one_ne_zero, ?_⟩
  intro y hy
  simp only [detEval, ne_eq, det_eq_zero_iff_ker_ne_bot, not_not] at hy
  have inj : Function.Injective ((A y).rangeRestrict.comp s) := by
    intro u v huv
    exact (ker_eq_bot.mp hy) (congrArg t (congrArg Subtype.val huv))
  have le : finrank ℝ (LinearMap.range (A x)) ≤ finrank ℝ (LinearMap.range (A y)) :=
    LinearMap.finrank_le_finrank_of_injective inj
  have hx := (A x).finrank_range_add_finrank_ker
  have hy' := (A y).finrank_range_add_finrank_ker
  omega

end ProjectiveRigidity
