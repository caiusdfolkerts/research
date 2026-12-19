module

public import HeineShephard.Planar.Decision

/-! # Projection to the off-diagonal entries, without taking a closure -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open VolumePolynomials TauCeti
namespace HeineShephard.Planar
open Projection

variable {n : ℕ} {σ : Type}

/-- Any specified list of mixed areas, with no restriction on the other entries. -/
def entryProjection (p q : σ → Fin n) :=
  {x : σ → ℝ | ∃ K : Tuple n, ∀ i, mixedMatrix K (p i) (q i) = x i}

theorem entryProjection_iff (hn : 0 < n) (p q : σ → Fin n) (x : σ → ℝ) :
    x ∈ entryProjection p q ↔
      ∃ B : Mat n, OrderedGram B ∧ ∀ i, B (p i) (q i) = x i := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨_,mixedMatrix_gram K hn,h⟩
  · rintro ⟨B,hB,h⟩
    obtain ⟨K,rfl⟩ := hB.realize
    exact ⟨K,h⟩

theorem entryProjection_Q [Finite σ] (hn : 0 < n) (p q : σ → Fin n) :
    IsSemialgebraicOverQ (entryProjection p q) := by
  apply RationalSigns.controlled_iff.mp
  change SA (fun x => x ∈ entryProjection p q)
  simp_rw [entryProjection_iff hn]
  apply SA.existsMat
  apply SA.and
  · exact orderedGram_projection fun i j => Sum.inr (i,j)
  · exact SA.all fun i => (PF.coord _).eq (PF.coord _)

abbrev AboveDiagonal (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def offDiagonalProjection (n : ℕ) :=
  entryProjection (fun p : AboveDiagonal n => p.val.1) (fun p => p.val.2)

theorem offDiagonal_Q (hn : 0 < n) : IsSemialgebraicOverQ (offDiagonalProjection n) :=
  entryProjection_Q hn _ _

theorem offDiagonal_semialgebraic (hn : 0 < n) : IsSemialgebraic (offDiagonalProjection n) :=
  RationalSigns.semialgebraic (offDiagonal_Q hn)

end HeineShephard.Planar
