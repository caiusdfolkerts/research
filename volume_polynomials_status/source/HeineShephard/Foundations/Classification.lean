module

public import HeineShephard.Foundations.Elementary
public import HeineShephard.Planar.Directions
public import HeineShephard.Planar.Semialgebraic
public import VolumePolynomials.MainSemialgebraicity
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

/-!
# The sharp semialgebraicity threshold

The small-dimensional cases concern the full coefficient array, including
the pure powers. The large-dimensional obstruction applies to the same
locus with no interior assumption. We state the result both in the Boolean
algebra of polynomial sign tests and in the ordered field language with
arbitrary real parameters and quantification over auxiliary variables.
-/

public section

namespace HeineShephard

open VolumePolynomials FirstOrder

variable {n d : ℕ}

/-- Theorem 1(ii), semialgebraic part. -/
theorem semialgebraic_iff (hn : 1 ≤ n) (hd : 1 ≤ d) :
    TauCeti.IsSemialgebraic (VolumeLocus n d) ↔ min n d ≤ 2 := by
  by_cases h : 3 ≤ d
  · rw [Main.semialgebraicity_iff hn h]
    omega
  have hd' : d = 1 ∨ d = 2 := by omega
  refine ⟨fun _ => by omega, fun _ => ?_⟩
  rcases hd' with rfl | rfl
  · exact semialgebraic_one_dimension n
  · exact Planar.planar_semialgebraic n hn

/-- The exact same threshold allowing auxiliary real variables. -/
theorem ordered_field_iff (hn : 1 ≤ n) (hd : 1 ≤ d) :
    letI := Ring.compatibleRingOfRing ℝ
    letI := Language.orderStructure ℝ
    (Set.univ : Set ℝ).Definable (Language.ring.sum Language.order) (VolumeLocus n d) ↔
      min n d ≤ 2 :=
  TauCeti.isSemialgebraic_iff_definable_real.symm.trans (semialgebraic_iff hn hd)

/-- Theorem 3.2 with the rank bound and the criterion on the same matrix. -/
theorem ordered_gram_and_rank (hn : 1 ≤ n) (B : Planar.Mat n) (hB : B.IsSymm) :
    (Planar.IsMixedArea B ↔ Planar.OrderedGram B) ∧
    (Planar.IsMixedArea B → B ≠ 0 → Planar.PolygonWitness B ((B.rank + 2).choose 2)) := by
  have he := Planar.ordered_gram_criterion hn hB
  exact ⟨he, fun h => (he.mp h).polygon_rank⟩

end HeineShephard
