module

public import HeineShephard.Analysis.Strip
public import HeineShephard.Spectral.Window
public import HeineShephard.Factor.Modulate
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Fourier transforms on bounded intervals

All supports are almost-everywhere statements. In particular no continuity
of an eigenfunction at a cutoff is needed.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open MeasureTheory Filter Complex Set
open scoped Topology ComplexConjugate

def tilted (f : ℝ → ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (I * w * x) * (f x : ℂ)

theorem tilted_norm (f : ℝ → ℝ) (w : ℂ) (x : ℝ) :
    ‖tilted f w x‖ = Real.exp (-w.im * x) * ‖f x‖ := by
  rw [tilted, norm_mul, wave_norm, Complex.norm_real]

variable {a b : ℝ} {f : ℝ → ℝ}

theorem Window.cast (h : Window a b f) : AEStronglyMeasurable (fun x => (f x : ℂ)) volume :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable h.mem.aestronglyMeasurable

theorem Window.weighted (h : Window a b f) {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp (fun x => g x * (f x : ℂ)) 2 volume := by
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hg.continuousOn
  refine h.mem.of_le_mul (c := C) (hg.aestronglyMeasurable.mul h.cast) ?_
  filter_upwards [h.supp] with x hx
  by_cases he : x ∈ Icc a b
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hc x he) (norm_nonneg _)
  · simp [hx he]

theorem Window.mem_tilted (h : Window a b f) (w : ℂ) : MemLp (tilted f w) 2 volume :=
  h.weighted (g := fun x => Complex.exp (I * w * x)) (by fun_prop)

theorem Window.int_tilted (h : Window a b f) (w : ℂ) : Integrable (tilted f w) := by
  exact Factor.integrable_modulate h.integrable h.supp w


theorem Window.entire (h : Window a b f) : Differentiable ℂ (hat f) := by
  intro w
  let g := fun (z : ℂ) (x : ℝ) => Complex.exp (I * z * x) * (I * x)
  let K := Metric.closedBall w 1 ×ˢ Icc a b
  have hk : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hg : Continuous (fun x : ℂ × ℝ => g x.1 x.2) := by unfold g; fun_prop
  obtain ⟨C, hc⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  have hm := (h.weighted (g := g w) (by unfold g; fun_prop)).aestronglyMeasurable
  have hh : ∀ᵐ x : ℝ, ∀ z ∈ Metric.closedBall w 1,
      ‖g z x * (f x : ℂ)‖ ≤ C * ‖f x‖ := by
    filter_upwards [h.supp] with x hx z hz
    by_cases he : x ∈ Icc a b
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hc (z, x) ⟨hz, he⟩) (norm_nonneg _)
    · simp [hx he]
  have hd (x : ℝ) (z : ℂ) : HasDerivAt (fun t => tilted f t x) (g z x * (f x : ℂ)) z := by
    simpa [tilted, g] using ((((hasDerivAt_id' z).const_mul I).mul_const (x : ℂ)).cexp.mul_const
      (f x : ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := tilted f)
    (F' := fun z x => g z x * (f x : ℂ)) (Metric.closedBall_mem_nhds w zero_lt_one)
    (Eventually.of_forall fun z => (h.int_tilted z).aestronglyMeasurable) (h.int_tilted w) hm
    hh (h.integrable.norm.const_mul C)
    (Eventually.of_forall fun x z _ => hd x z)).2.differentiableAt


def decays (a b y : ℝ) := ∀ x ∈ Icc a b, 0 ≤ y * x

theorem decays.neg {y : ℝ} (hy : y ≤ 0) : decays a 0 y :=
  fun _ hx => mul_nonneg_of_nonpos_of_nonpos hy hx.2

theorem decays.pos {y : ℝ} (hy : 0 ≤ y) : decays 0 b y :=
  fun _ hx => mul_nonneg hy hx.1

theorem Window.tilted_le (h : Window a b f) {w : ℂ} (hw : decays a b w.im) :
    ∀ᵐ x : ℝ, ‖tilted f w x‖ ≤ ‖f x‖ := by
  filter_upwards [h.supp] with x hx
  rw [tilted_norm]
  by_cases hm : x ∈ Icc a b
  · apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (hw x hm)
  · simp [hx hm]

theorem Window.norm_hat_le (h : Window a b f) {w : ℂ} (hw : decays a b w.im) :
    ‖hat f w‖ ≤ ∫ x : ℝ, ‖f x‖ := by
  exact (norm_integral_le_integral_norm (tilted f w)).trans
    (integral_mono_ae (h.int_tilted w).norm h.integrable.norm (h.tilted_le hw))

theorem Window.norm_hat_strip (h : Window a b f) (τ : ℝ) :
    ∃ M : ℝ, ∀ w : ℂ, 0 ≤ w.im → w.im ≤ τ → ‖hat f w‖ ≤ M := by
  let g := fun x : ℝ × ℝ => Real.exp (-x.1 * x.2)
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := 0) (b := τ) |>.prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨∫ x, C * ‖f x‖, fun w hw ht => (norm_integral_le_integral_norm (tilted f w)).trans
    (integral_mono_ae (h.int_tilted w).norm (h.integrable.norm.const_mul C) ?_)⟩
  filter_upwards [h.supp] with x hx
  rw [tilted_norm]
  by_cases he : x ∈ Icc a b
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (hc (w.im, x) ⟨⟨hw, ht⟩, he⟩)) (norm_nonneg _)
  · simp [hx he]

end HeineShephard.Spectral

