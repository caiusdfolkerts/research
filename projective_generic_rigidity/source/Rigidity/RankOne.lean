module
public import Rigidity.Stress

@[expose] public section
namespace ProjectiveRigidity
open scoped RealInnerProductSpace
open Finset

/-- Translation step of Lemma 4.1. The row sums of the virtual stress at z
are Mz by compatible polarization. The spectral hypothesis is Lemma 3.2. -/
theorem rankOneTranslation {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p u : V → E) (M virtual : V → V → ℝ)
    (edge : V → V → Prop)
    (bars : ∀ i j, edge i j → ⟪p i-p j,u i-u j⟫ = 0)
    (symmM : ∀ i j, M i j = M j i) (symmV : ∀ i j, virtual i j = virtual j i)
    (eqM : ∀ i, ∑ j, M i j • p j = 0) (eqV : ∀ i, ∑ j, virtual i j • p j = 0)
    (supportM : ∀ i j, i ≠ j → M i j ≠ 0 → edge i j)
    (supportV : ∀ i j, i ≠ j → virtual i j ≠ 0 → edge i j)
    (polarize : ∀ i, ∑ j, virtual i j = ∑ j, M i j * ⟪p j,u j⟫)
    (spectral : ∀ z : V → ℝ, (∑ i, (∑ j, M i j)*z i) = 0 →
      (∑ i, (∑ j, M i j*z j)*z i) = 0 → ∃ t : E, ∀ i, z i = ⟪p i,t⟫) :
    ∃ t : E, (∀ i, ⟪p i,u i - t⟫ = 0) ∧
      ∀ i j, edge i j → ⟪p i-p j,(u i-t)-(u j-t)⟫ = 0 := by
  have work (S : V → V → ℝ) (s : ∀ i j, S i j = S j i)
      (e : ∀ i, ∑ j, S i j • p j = 0)
      (supp : ∀ i j, i ≠ j → S i j ≠ 0 → edge i j) :=
    stressWork p u S s e (fun i j hij => by
      by_cases h : i = j
      · simp [h]
      · exact bars i j (supp i j h hij))
  have h₁ := work M symmM eqM supportM
  have h₂ := work virtual symmV eqV supportV
  simp_rw [polarize] at h₂
  obtain ⟨t,ht⟩ := spectral _ h₁ h₂
  exact ⟨t, fun i => by simp [inner_sub_right, ht i], fun i j h => by simpa using bars i j h⟩
end ProjectiveRigidity
