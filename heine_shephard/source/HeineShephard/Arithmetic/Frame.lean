module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Projection

/-!
# A common-line frame with one-sided dimension bounds

The stabilisation argument works even if one of the two powers of the
reference variable is absent. Enlarge both hulls to their permitted dimensions.
They then meet in a line, and the same integration formula covers all cases.
-/

@[expose] public section
noncomputable section
open Module

namespace HeineShephard.Arithmetic

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem extend_dimension (H : Submodule ℝ E) {n : ℕ}
    (h : finrank ℝ H ≤ n) (hn : n ≤ finrank ℝ E) :
    ∃ H' : Submodule ℝ E, H ≤ H' ∧ finrank ℝ H' = n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨H, le_rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨U, hU, hdim⟩ := ih (by omega)
    obtain ⟨x, hx⟩ := U.exists_of_finrank_lt (by omega)
    have hx' : x ∉ U := by simpa only [one_smul] using hx 1 one_ne_zero
    exact ⟨U ⊔ Submodule.span ℝ {x}, hU.trans le_sup_left,
      (Submodule.finrank_sup_span_singleton hx').trans (congrArg Nat.succ hdim)⟩

theorem straight_line (D : Submodule ℝ E) {n : ℕ} (hE : finrank ℝ E = n + 1)
    (hD : finrank ℝ D = 1) :
    ∃ e : E ≃ₗ[ℝ] ℝ × (Fin n → ℝ), ∀ x ∈ D, (e x).2 = 0 := by
  obtain ⟨B, hB⟩ := Submodule.exists_isCompl D
  have hB' := Submodule.finrank_add_eq_of_isCompl hB
  have hdim : finrank ℝ B = n := by omega
  let a : D ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq D ℝ (by simpa using hD)
  let b : B ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofFinrankEq B _ (by simpa using hdim)
  refine ⟨(D.prodEquivOfIsCompl B hB).symm.trans (a.prodCongr b), ?_⟩
  intro x hx
  change b ((D.prodEquivOfIsCompl B hB).symm ((⟨x, hx⟩ : D) : E)).2 = 0
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  exact map_zero _

end

end HeineShephard.Arithmetic
