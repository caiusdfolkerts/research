module

public import HeineShephard.Formal.Cutoff
public import HeineShephard.Analysis.Expansion
public import HeineShephard.Scaling.Extremum

/-!
# A universal integer definition from the graph of λ

The same single restricted function works over any parameter set, in any
signature defining the ordered field operations and the positive graph. The
argument obtains its period from the zero set itself.
-/

@[expose] public section
open FirstOrder FirstOrder.Language Set Filter

namespace HeineShephard

theorem universal_restricted_function :
    ∃ g : ℝ → ℝ, RestrictedAnalytic g ∧
      ∀ (M : Language) [M.Structure ℝ] (A : Set ℝ) [FieldDefs M A],
        A.Definable M PositiveLamGraph →
        A.DefinableFun M (fun x : Fin 1 → ℝ => g (x 0)) →
        A.Definable₁ M (range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨z,hz,_⟩ := first_root_unique
  obtain ⟨G,a,hG,ha,h⟩ := convolution_asymptotics hz
  exact integers_of_expansion h ha hz.1 hG
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx => Scaling.continuous_lam_at hx)

theorem lam_not_definable (L : Language) [L.Structure ℝ]
    [FieldDefs L univ] [L.IsOMinimal ℝ] (hL : DefinesAn L) :
    ¬ (univ : Set ℝ).Definable L PositiveLamGraph := by
  obtain ⟨g,hg,h⟩ := universal_restricted_function
  intro hl
  exact integers_not_definable (h L _ hl (hL 1 _ hg.mem_family))

end HeineShephard

