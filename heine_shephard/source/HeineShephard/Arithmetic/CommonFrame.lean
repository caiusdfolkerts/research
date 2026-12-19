module

public import VolumePolynomials.HigherLiftFrame
public import HeineShephard.Arithmetic.Frame

@[expose] public section
noncomputable section
open Module VolumePolynomials

namespace HeineShephard.Arithmetic

/-- Two subspaces of dimensions at most `d+1` and `k+1` spanning an
ambient space of dimension `d+k+1` can be put in the two standard
coordinate planes intersecting in the first coordinate axis. -/
theorem common_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d k : ℕ} (hE : finrank ℝ E = d + 1 + k)
    (W H : Submodule ℝ E) (hW : finrank ℝ W ≤ d + 1) (hH : finrank ℝ H ≤ k + 1)
    (htop : H ⊔ W = ⊤) :
    ∃ T : E ≃L[ℝ] (ℝ × Space d × Space k),
      (∀ x ∈ W, (T x).2.2 = 0) ∧ (∀ x ∈ H, (T x).2.1 = 0) := by
  obtain ⟨V, hWV, hV⟩ := extend_dimension W hW (by omega)
  obtain ⟨G, hHG, hG⟩ := extend_dimension H hH (by omega)
  have hGV : G ⊔ V = ⊤ := top_unique (htop ▸ sup_le_sup hHG hWV : ⊤ ≤ G ⊔ V)
  have hline : finrank ℝ (G ⊓ V : Submodule ℝ E) = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq G V
    rw [hGV, finrank_top] at h
    omega
  obtain ⟨U, hUG, hVU, _⟩ := HigherLift.exists_complement_inside G V hGV
  have hdim : finrank ℝ U = k := by
    have h := Submodule.finrank_add_eq_of_isCompl hVU
    omega
  let D := (G ⊓ V).comap V.subtype
  have hD : finrank ℝ D = 1 :=
    (Submodule.comapSubtypeEquivOfLe (show G ⊓ V ≤ V from inf_le_right)).finrank_eq.trans hline
  obtain ⟨a, ha⟩ := straight_line D hV hD
  let b : U ≃ₗ[ℝ] Space k := LinearEquiv.ofFinrankEq U _ (by simpa [Space] using hdim)
  let q := (V.prodEquivOfIsCompl U hVU).symm
  let T := (q.trans (a.prodCongr b)).trans (LinearEquiv.prodAssoc ℝ ℝ (Space d) (Space k))
  refine ⟨T.toContinuousLinearEquiv, ?_, ?_⟩
  · intro x hx
    change b ((V.prodEquivOfIsCompl U hVU).symm ((⟨x, hWV hx⟩ : V) : E)).2 = 0
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    exact map_zero _
  · intro x hx
    change (a (q x).1).2 = 0
    apply ha
    have heq : ((q x).1 : E) + ((q x).2 : E) = x :=
      (V.prodEquivOfIsCompl U hVU).apply_symm_apply x
    refine ⟨?_, (q x).1.property⟩
    change ((q x).1 : E) ∈ G
    rw [eq_sub_of_add_eq heq]
    exact G.sub_mem (hHG hx) (hUG (q x).2.property)

end HeineShephard.Arithmetic
