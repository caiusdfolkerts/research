module

public import HeineShephard.Formal.Universal
public import HeineShephard.Formal.Four
public import HeineShephard.Planar.DefinableLambda

/-!
# Theorems 1(ii) and 2, including the case of three bodies

Proposition 5.4 extracts the same graph from every locus in the large
range. The cutoff in Proposition 5.7 can therefore be chosen before the
dimensions, the signature, or the parameter set.
-/

@[expose] public section
open FirstOrder FirstOrder.Language Set VolumePolynomials

namespace HeineShephard

theorem uniform_integer_definition :
    ∃ g : ℝ → ℝ, RestrictedAnalytic g ∧
      ∀ (n d : ℕ), 3 ≤ n → 3 ≤ d →
        ∀ (L : FirstOrder.Language) [L.Structure ℝ] (A : Set ℝ) [FieldDefs L A],
          A.Definable L (VolumeLocus n d) →
          A.DefinableFun L (fun x : Fin 1 → ℝ => g (x 0)) →
          A.Definable₁ L (range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨g,hg,h⟩ := universal_restricted_function
  exact ⟨g,hg,fun _ _ hn hd L _ A _ hv => h L A (Interaction.lam_definable hn hd hv)⟩

/-- Proposition 5.7, in the literal signature with empty parameter set. -/
theorem single_cutoff :
    ∃ g : ℝ → ℝ, RestrictedAnalytic g ∧
      ∀ n d : ℕ, 3 ≤ n → 3 ≤ d →
        (∅ : Set ℝ).Definable₁ (Predicate.language (VolumeLocus n d) (some g))
          (range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨g,hg,h⟩ := uniform_integer_definition
  exact ⟨g,hg,fun n d hn hd => h n d hn hd _ ∅
    (Predicate.predicate _ (some g)) (Predicate.unary _ g)⟩

variable {n d : ℕ}

theorem no_ominimal_expansion (hn : 3 ≤ n) (hd : 3 ≤ d)
    (L : FirstOrder.Language) [L.Structure ℝ] [FieldDefs L univ] [L.IsOMinimal ℝ]
    (hL : DefinesAn L) : ¬ (univ : Set ℝ).Definable L (VolumeLocus n d) :=
  fun hv => lam_not_definable L hL (Interaction.lam_definable hn hd hv)

/-- Corollary 5.8. All real parameters are allowed. -/
theorem not_anExp (hn : 3 ≤ n) (hd : 3 ≤ d) :
    ¬ (univ : Set ℝ).Definable (realExpansion Real.anExpFamily) (VolumeLocus n d) := by
  let _ := anExp_ominimal
  exact no_ominimal_expansion hn hd _ anExp_definesAn

theorem anExp_iff (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (univ : Set ℝ).Definable (realExpansion Real.anExpFamily) (VolumeLocus n d) ↔ min n d ≤ 2 := by
  refine ⟨fun h => ?_, anExp_small hn hd⟩
  by_contra hh
  exact not_anExp (by omega : 3 ≤ n) (by omega : 3 ≤ d) h

end HeineShephard

