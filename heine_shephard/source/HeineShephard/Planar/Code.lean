module

public import HeineShephard.Planar.Boundary
public import HeineShephard.Planar.EdgeSums

/-! # Balanced finite edge codes

The matrix read from an edge code uses the mixed-area corner formula. We
do not impose any nondegeneracy conditions. The realization lemma for
balanced edge codes is proved separately using the finite first variation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace HeineShephard.Planar

variable {n s t : ℕ} {B : Mat n}

abbrev Code (n : ℕ) (ι : Type*) := Fin n → ι → Point

variable {ι : Type*} [Fintype ι]

def Balanced (e : Code n ι) : Prop :=
  ∀ i, (∑ u, (e i u).1) = 0 ∧ (∑ u, (e i u).2) = 0

def edgeMatrix (e : Code n ι) : Mat n :=
  Matrix.of fun i j =>
    ((∑ u, |(e i u).1|) * (∑ u, |(e j u).2|) +
     (∑ u, |(e i u).2|) * (∑ u, |(e j u).1|) -
      4 * (∑ u, ∑ v, overlap (e i u) (e j v))) / 8

theorem edgeMatrix_apply (e : Code n ι) (i j : Fin n) :
    edgeMatrix e i j =
    ((∑ u, |(e i u).1|) * (∑ u, |(e j u).2|) +
     (∑ u, |(e i u).2|) * (∑ u, |(e j u).1|) -
      4 * (∑ u, ∑ v, overlap (e i u) (e j v))) / 8 := rfl

theorem edgeMatrix_edgeFamily {m : Vec n} (L : Track m s) (U : Track m t)
    (i j : Fin n) :
    4 * edgeMatrix (edgeFamily L U) i j = L.distanceSum i j + U.distanceSum i j := by
  rw [edgeMatrix_apply, edgeFamily_abs_horizontal, edgeFamily_abs_vertical,
    edgeFamily_abs_horizontal, edgeFamily_abs_vertical]
  linarith [edgeFamily_overlap L U i j]

theorem Boundary.balanced (P : Boundary B s t) : Balanced (edgeFamily P.lo P.hi) :=
  fun i => ⟨edgeFamily_horizontal P.lo P.hi i, (edgeFamily_vertical P.lo P.hi i).trans (P.closed i)⟩

theorem Boundary.edgeMatrix_eq (P : Boundary B s t) : edgeMatrix (edgeFamily P.lo P.hi) = B := by
  ext i j
  linarith [edgeMatrix_edgeFamily P.lo P.hi i j, P.dist i j]

def boundary_of_tracks {m : Vec n} (L : Track m s) (U : Track m t)
    (h : Balanced (edgeFamily L U)) : Boundary (edgeMatrix (edgeFamily L U)) s t :=
  ⟨m, L, U, fun i => (edgeFamily_vertical L U i).symm.trans (h i).2, edgeMatrix_edgeFamily L U⟩

end HeineShephard.Planar
