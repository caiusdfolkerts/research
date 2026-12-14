module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveRigidity
open scoped RealInnerProductSpace
open Finset

/-- Lemma 3.4. For a symmetric stress supported on bars and in equilibrium,
the vertex radial velocities do zero work against its row sums. -/
theorem stressWork {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p u : V → E) (S : V → V → ℝ) (symm : ∀ i j, S i j = S j i)
    (equilibrium : ∀ i, ∑ j, S i j • p j = 0)
    (bars : ∀ i j, S i j ≠ 0 → ⟪p i-p j, u i-u j⟫ = 0) :
    ∑ i, (∑ j, S i j) * ⟪p i,u i⟫ = 0 := by
  have mixed : ∑ i, ∑ j, S i j * ⟪p j,u i⟫ = 0 := by
    apply sum_eq_zero
    intro i _
    simpa [sum_inner, real_inner_smul_left] using
      congrArg (fun x => ⟪x,u i⟫) (equilibrium i)
  have flip (f : V → V → ℝ) :
      ∑ i, ∑ j, S i j*f i j = ∑ i, ∑ j, S i j*f j i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm]
  have total : ∑ i, ∑ j, S i j * ⟪p i-p j,u i-u j⟫ = 0 := by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases h : S i j = 0
    · simp [h]
    · simp [bars i j h]
  simp only [inner_sub_left, inner_sub_right, mul_sub, sum_sub_distrib] at total
  have h₁ := flip (fun i _ => ⟪p i,u i⟫)
  have h₂ := flip (fun i j => ⟪p i,u j⟫)
  simp only [sum_mul]
  linarith

end ProjectiveRigidity
