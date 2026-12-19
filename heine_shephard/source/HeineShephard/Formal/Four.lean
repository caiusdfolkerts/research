module

public import HeineShephard.Formal.AnExp
public import HeineShephard.Arithmetic.Integers

/-! # Theorem 2 for four or more bodies

The empty parameter set and the absence of an additional function symbol
are part of the type of the conclusion.
-/

@[expose] public section
open FirstOrder FirstOrder.Language VolumePolynomials

namespace HeineShephard

theorem predicate_defines_integers {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) :
    (∅ : Set ℝ).Definable₁ (Predicate.language (VolumeLocus n d) none)
      (Set.range (Int.cast : ℤ → ℝ)) :=
  Arithmetic.defines_integers hn hd (Predicate.predicate _ _)

theorem no_ominimal_four {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d)
    (L : Language) [L.Structure ℝ] [FieldDefs L Set.univ] [L.IsOMinimal ℝ] :
    ¬ (Set.univ : Set ℝ).Definable L (VolumeLocus n d) :=
  fun h => integers_not_definable (Arithmetic.defines_integers hn hd h)

theorem not_anExp_four {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) :
    ¬ (Set.univ : Set ℝ).Definable (realExpansion Real.anExpFamily) (VolumeLocus n d) := by
  let _ := anExp_ominimal
  exact no_ominimal_four hn hd _

end HeineShephard

