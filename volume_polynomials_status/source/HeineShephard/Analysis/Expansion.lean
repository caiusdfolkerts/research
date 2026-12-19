module

public import HeineShephard.Analysis.Pointwise
public import HeineShephard.Factor.Factorization
public import HeineShephard.Factor.Maximization
public import HeineShephard.Factor.Symbol
public import HeineShephard.Spectral.Law

/-!
# Theorem 5.5. Oscillatory asymptotics for the convolution maximum

The root exists and is unique. Neither a spectral estimate nor the existence
of factors, analytic branches, or maximizing profiles is an input to the
expansion theorem.
-/

@[expose] public section
noncomputable section

namespace HeineShephard
open Spectral
open scoped ComplexConjugate

theorem Poles.LeadingPair.eq_first {z w : ℂ} {τ : ℝ} (hz : LeadingPair z τ)
    (hw : IsFirstRoot w) : w = z := by
  have hl := hw.2.2.2 z hz.root.1 hz.root.2.1 hz.root.2.2.1
  rcases hz.only w hw.2.1 (hl.trans hz.upper.le) (Or.inr hw.2.2.1) with h|h
  · exact h
  · have hx := hw.1
    rw [h, Complex.neg_re, Complex.conj_re] at hx
    exact False.elim (by linarith [hz.root.1])

theorem first_root_unique : ∃! z : ℂ, Poles.IsFirstRoot z := by
  obtain ⟨z,τ,h⟩ := Poles.exists_leading_pair
  exact ⟨z,h.root,fun _ => h.eq_first⟩

/-- Theorem 5.5, with L equal to the full length of the long interval. -/
theorem convolution_asymptotics {z : ℂ} (hz : Poles.IsFirstRoot z) :
    ∃ (G : ℝ → ℝ) (a : ℂ), AnalyticAt ℝ G 0 ∧ a ≠ 0 ∧ Oscillation.Expansion G a z.re z.im := by
  obtain ⟨C,hC⟩ := exists_factorization
  obtain ⟨D⟩ := scattering_exists symbol_laws base_transform hC
  obtain ⟨θ,hθ⟩ := phase_branch_exists D.fac
  have ht := peak_law D.sym base_transform
  obtain ⟨G,hG,he⟩ := expansion_of_pointwise D.sym ht (pointwise_expansion D base_transform ht hθ)
  rw [D.lead.eq_first hz]
  exact ⟨G, D.amp 0, hG, D.nonzero, he⟩

end HeineShephard

