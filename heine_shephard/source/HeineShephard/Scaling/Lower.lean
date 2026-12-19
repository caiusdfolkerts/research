module

public import HeineShephard.Scaling.Witness
public import HeineShephard.Scaling.Extremum

/-! # Proposition 5.3, lower bound for the scaling limit -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace HeineShephard.Scaling
open Spectral Interaction

theorem strict_profiles {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u < Λ a b / 4) :
    ∃ (c d : ℝ) (f g : ℝ → ℝ), c < a ∧ d < b ∧
      UnitProfile c f ∧ UnitProfile d g ∧ u < sqNorm (conv f g) / 4 := by
  have hp := Λ_pos ha hb
  have hx : max 0 (u * 4 / Λ a b) < 1 := by
    rw [max_lt_iff,div_lt_iff₀ hp]
    constructor <;> linarith
  obtain ⟨t,ht,ht'⟩ := exists_between hx
  rw [max_lt_iff,div_lt_iff₀ hp] at ht
  have h₁ : t*a < a := mul_lt_of_lt_one_left ha ht'
  have h₂ : t*b < b := mul_lt_of_lt_one_left hb ht'
  by_contra! hh
  have h : Λ (t*a) (t*b) ≤ u * 4 := by
    refine Λ_le (mul_pos ht.1 ha) (mul_pos ht.1 hb) fun f g hf hg => ?_
    linarith [hh (t*a) (t*b) f g h₁ h₂ hf hg]
  rw [Λ_hom ha hb ht.1] at h
  exact ht.2.not_ge h

theorem scaling_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, Λ a b / 4 - ε ≤
      J (Real.exp (-a*L)) (Real.exp (-b*L)) /
        (Real.exp (-a*L) * Real.exp (-b*L) * L) := by
  obtain ⟨_,_,_,_,hc,hd,hf,hg,hh⟩ := strict_profiles ha hb (sub_lt_self _ hε)
  filter_upwards [(cross_limit hf hg).eventually (lt_mem_nhds hh),
    cross_bound hf hg hc hd] with L hx hy
  exact hx.le.trans hy

end HeineShephard.Scaling

