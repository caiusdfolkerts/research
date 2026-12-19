module

public import HeineShephard.Analysis.Tails

/-!
# Geometry of the contour

The data below concern a single real parameter. Existence on a fixed
neighborhood, including separation by a single positive number δ, follows
from compactness of the central part of the strip and explicit bounds on
its two ends.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open Filter Complex Poles Set
open scoped Topology ComplexConjugate

structure StripData (p : Parameter) (C : ℂ → ℂ) (z : ℂ) (τ δ : ℝ) : Prop where
  sym : SymbolLaws
  fac : IsFactor p C
  kbound : sqNorm (kernel p.2) ≤ 16
  re : 0 < z.re
  im : 0 < z.im
  height : z.im < τ
  root : denom p z = 0
  simple : deriv (denom p) z ≠ 0
  roots : ∀ w : ℂ, 0 < w.im → w.im ≤ τ → denom p w = 0 → w = z ∨ w = -conj z
  margin : 0 < δ
  top : ∀ w : ℂ, w.im = τ → δ ≤ ‖denom p w‖
  far : ∀ w : ℂ, 0 ≤ w.im → w.im ≤ τ → 4 * Real.exp τ ≤ ‖w‖ → 1 / 2 ≤ ‖denom p w‖

theorem eventual_strip (s : SymbolLaws) (b : BaseTransform) {C : Parameter → ℂ → ℂ}
    (hc : Factorization C) {z : ℂ} {τ : ℝ} (a : LeadingPair z τ)
    {Z : Parameter → ℂ} (hz : PoleBranch z Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p in 𝓝 (0 : Parameter), StripData p (C p) (Z p) τ δ := by
  obtain ⟨δ, hd, ht⟩ := top_separation s b a
  have hi := Complex.continuous_im.continuousAt.tendsto.comp hz.tendsto
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hz.tendsto
  refine ⟨δ, hd, ?_⟩
  filter_upwards [ht, hc.valid, (continuous_snd.tendsto (0 : Parameter)).eventually
    (kernel_bound s), hr.eventually_const_lt a.root.1, hi.eventually_const_lt a.root.2.1,
    hi.eventually_lt_const a.upper, hz.solves, hz.simple_near s, roots_strip s b hc a hz,
    denom_far s b τ] with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  refine ⟨s, h₂, h₃, h₄, h₅, h₆, h₇, h₈, ?_, hd, h₁, h₁₀⟩
  intro w hw hu he
  rcases h₉ w ⟨hw.le, hu⟩ he with h|h|h
  · simp [h] at hw
  · simp [h] at hw
  · exact h


variable {p : Parameter} {C : ℂ → ℂ} {z w s : ℂ} {τ δ : ℝ}

theorem StripData.tau (d : StripData p C z τ δ) : 0 < τ := d.im.trans d.height

theorem StripData.mirror_root (d : StripData p C z τ δ) : denom p (-conj z) = 0 := by
  rw [denom_mirror, d.root, map_zero]

theorem StripData.mirror_simple (d : StripData p C z τ δ) :
    deriv (denom p) (-conj z) ≠ 0 := by
  simpa [denom_deriv_mirror] using d.simple

theorem StripData.distinct (d : StripData p C z τ δ) : z ≠ -conj z := by
  intro e
  have h := congrArg Complex.re e
  rw [Complex.neg_re, Complex.conj_re] at h
  linarith [d.re]

theorem StripData.top_ne (d : StripData p C z τ δ) (hw : w.im = τ) : denom p w ≠ 0 :=
  norm_pos_iff.mp (d.margin.trans_le (d.top w hw))

theorem StripData.far_ne (d : StripData p C z τ δ) (h₀ : 0 ≤ w.im)
    (hτ : w.im ≤ τ) (hw : 4 * Real.exp τ ≤ ‖w‖) : denom p w ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (d.far w h₀ hτ hw))

theorem norm_minu (hw : 0 ≤ w.im) : ‖w‖ ≤ ‖1 - I * w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.I_mul_re, Complex.I_mul_im]
  nlinarith

theorem minu_ne (hw : 0 ≤ w.im) : 1 - I * w ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp at e
  linarith

theorem separated (hw : 0 < w.im) (hs : s.im ≤ 0) : w ≠ s :=
  fun e => hw.not_ge (e ▸ hs)

theorem separated_real (hw : 0 < w.im) (t : ℝ) : w ≠ t :=
  separated hw (by simp)

theorem separated_sq (hw : 0 < w.im) (t : ℝ) : w ^ 2 - (t : ℂ)^2 ≠ 0 := by
  rw [sub_ne_zero, ne_eq, sq_eq_sq_iff_eq_or_eq_neg]
  exact not_or.mpr ⟨separated_real hw t, separated hw (by simp)⟩

end HeineShephard.Spectral

