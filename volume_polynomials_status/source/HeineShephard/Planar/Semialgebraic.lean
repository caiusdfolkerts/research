module

public import HeineShephard.Planar.MixedArea
public import HeineShephard.Planar.Projection

/-! # The planar coefficient locus is semialgebraic

The constraints are exactly (3.2)–(3.3) over ℚ. After their projection, a second
projection relates the resulting matrices to the original coefficient
coordinates, by polynomial agreement on the full nonnegative orthant.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open VolumePolynomials TauCeti
namespace HeineShephard.Planar
open Projection

variable {n : ℕ}

theorem orderedGram_projection {σ : Type} [Finite σ] (indices : Fin n → Fin n → σ) :
    SA (fun x : σ → ℝ => OrderedGram (Matrix.of fun i j => x (indices i j))) := by
  unfold OrderedGram
  apply SA.some
  intro split
  apply SA.existsVec
  apply SA.existsVec
  apply SA.existsRows
  apply SA.existsReal
  simp only [Function.comp_apply, Matrix.of_apply]
  refine SA.and ?_ (SA.and ?_ (SA.and ?_ (SA.and ?_ (SA.and ?_ (SA.and ?_
    (SA.and ?_ (SA.and ?_ ?_)))))))
  · exact SA.all fun i => PF.zero.le (PF.coord _)
  · exact SA.all fun k => PF.zero.le (PF.coord _)
  · exact PF.one.neg.le (PF.coord _)
  · exact (PF.coord _).le PF.one
  · apply PF.eq _ PF.one
    exact PF.sum fun k => (PF.coord _).pow _
  · refine SA.all fun k => SA.all fun i => SA.and ?_ ?_
    · exact ((PF.coord _).neg.mul (PF.coord _)).le (PF.coord _)
    · exact (PF.coord _).le ((PF.coord _).mul (PF.coord _))
  · refine SA.all fun k => SA.all fun l => SA.imp (SA.const _) (SA.imp (SA.const _) ?_)
    exact SA.all fun i =>
      ((PF.coord _).mul (PF.coord _)).le ((PF.coord _).mul (PF.coord _))
  · refine SA.all fun i => SA.all fun j => PF.eq (PF.four.mul (PF.coord _))
      (PF.sub ((PF.coord _).mul (PF.coord _)) ?_)
    exact PF.sum fun k => (PF.coord _).mul (PF.coord _)
  · refine SA.all fun i => PF.eq ?_ ((PF.coord _).mul (PF.coord _))
    exact PF.sum fun k => (PF.coord _).mul (PF.coord _)

/-- The coefficient characterization with the auxiliary symmetric matrix
left as an existential variable. Symmetry follows from the Gram identity. -/
theorem planar_mem_iff (hn : 0 < n) (c : Coefficients n 2) :
    c ∈ VolumeLocus n 2 ↔
      ∃ B : Mat n, OrderedGram B ∧
        ∀ t : Vec n, (∀ i, 0 ≤ t i) → evaluate c t = quad B t := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨mixedMatrix (toPlane ∘ K), mixedMatrix_gram _ hn, fun t ht =>
      (hK t ht).trans (quad_mixedMatrix _ _ ht).symm⟩
  · rintro ⟨B, hB, h⟩
    obtain ⟨K, hK⟩ := (ordered_gram_criterion hn hB.symm).mpr hB
    exact ⟨K, fun t ht => (h t ht).trans (hK t ht)⟩

theorem planar_semialgebraic_Q (n : ℕ) (hn : 0 < n) :
    IsSemialgebraicOverQ (VolumeLocus n 2) := by
  apply RationalSigns.controlled_iff.mp
  change SA (fun x : Coefficients n 2 => x ∈ VolumeLocus n 2)
  simp_rw [planar_mem_iff hn]
  apply SA.existsMat
  apply SA.and
  · exact orderedGram_projection fun i j => Sum.inr (i, j)
  apply SA.forallVec
  simp only [evaluate, quad, Function.comp_apply, Matrix.of_apply]
  apply SA.imp
  · exact SA.all fun i => PF.zero.le (PF.coord _)
  apply PF.eq
  · refine PF.sum fun α => (PF.coord _).mul ?_
    exact PF.prod fun i => (PF.coord _).pow _
  · exact PF.sum fun i => PF.sum fun j =>
      ((PF.coord _).mul (PF.coord _)).mul (PF.coord _)

theorem planar_semialgebraic (n : ℕ) (hn : 0 < n) : IsSemialgebraic (VolumeLocus n 2) :=
  RationalSigns.semialgebraic (planar_semialgebraic_Q n hn)

end HeineShephard.Planar
