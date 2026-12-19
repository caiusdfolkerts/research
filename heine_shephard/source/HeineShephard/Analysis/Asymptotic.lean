module

public import HeineShephard.Convolution
public import HeineShephard.Analysis.LateZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-! # Oscillatory asymptotics and the zero lattice

The scale in Theorem 5.5 is kept explicit. Dividing out that scale and
the modulus of the complex residue gives an error tending to zero in
ordinary absolute value. Its zeros on a tail are exactly the zeros of the
difference of the two real functions.
-/

@[expose] public section
noncomputable section

namespace HeineShephard
open Filter Real Set
open scoped Topology

namespace Oscillation

def scale (β L : ℝ) : ℝ := -(16 * π ^ 2) / (3 * L ^ 3) * exp (-β * L)

def wave (a : ℂ) (α L : ℝ) : ℝ :=
  (a * Complex.exp (↑(α * L) * Complex.I)).im

theorem wave_eq (a : ℂ) (α L : ℝ) :
    wave a α L = ‖a‖ * sin (α * L + a.arg) := by
  have h := congrArg (fun z : ℂ => (z * Complex.exp (↑(α * L) * Complex.I)).im)
    (Complex.norm_mul_exp_arg_mul_I a)
  unfold wave
  refine h.symm.trans ?_
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im, add_comm]

/-- The exact remainder assertion in Theorem 5.5.
The use of an eventual equality leaves behavior near L = 0 unrestricted. -/
def Expansion (G : ℝ → ℝ) (a : ℂ) (α β : ℝ) : Prop :=
  ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ L in atTop, lam (L / 2) - G (1 / L) = scale β L * (wave a α L + e L)

def normalizedDifference (G : ℝ → ℝ) (a : ℂ) (β L : ℝ) :=
  (lam (L / 2) - G (1 / L)) / scale β L / ‖a‖

theorem scale_ne (β : ℝ) {L : ℝ} (hL : 0 < L) : scale β L ≠ 0 := by
  unfold scale
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity))
    (exp_pos _).ne'

variable {G : ℝ → ℝ} {a : ℂ} {α β : ℝ}

theorem Expansion.sinusoid (h : Expansion G a α β) (ha : a ≠ 0) :
    Tendsto (fun L => normalizedDifference G a β L - sin (α * L + a.arg)) atTop (𝓝 0) := by
  obtain ⟨e, he, hh⟩ := h
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hlim : Tendsto (fun L => e L / ‖a‖) atTop (𝓝 0) := by
    simpa using he.div_const ‖a‖
  apply hlim.congr'
  filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with L hL hpos
  rw [normalizedDifference, hL, mul_div_cancel_left₀ _ (scale_ne β hpos), wave_eq,
    add_div, mul_div_cancel_left₀ _ hn]
  ring

theorem eventually_continuous (hG : AnalyticAt ℝ G 0) (ha : a ≠ 0)
    (hc : ∀ᶠ x in atTop, ContinuousAt lam x) (β : ℝ) :
    ∀ᶠ L in atTop, ContinuousAt (normalizedDifference G a β) L := by
  have ht : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hh : Tendsto (fun L : ℝ => L / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hh.eventually hc, ht.eventually hG.eventually_continuousAt,
    eventually_gt_atTop (0 : ℝ)] with L hL hg hp
  have h₁ : ContinuousAt (fun x => lam (x / 2)) L :=
    hL.comp (f := fun x => x / 2) (by fun_prop)
  have h₂ : ContinuousAt (fun x => G (1 / x)) L :=
    hg.comp (f := fun x => 1 / x) (by fun_prop (disch := exact hp.ne'))
  have h₃ : ContinuousAt (scale β) L := by
    unfold scale
    fun_prop (disch := positivity)
  exact ((h₁.sub h₂).div h₃ (scale_ne β hp)).div continuousAt_const (norm_ne_zero_iff.mpr ha)

theorem Expansion.differences (h : Expansion G a α β) (hG : AnalyticAt ℝ G 0)
    (ha : a ≠ 0) (hα : 0 < α) (hc : ∀ᶠ x in atTop, ContinuousAt lam x)
    {Z : Set ℝ} (hz : ∀ᶠ L in atTop, L ∈ Z ↔ lam (L / 2) = G (1 / L)) :
    LateDifferences Z = Set.range (fun k : ℤ => (π / α) * k) := by
  refine lateDifferences_eq hα (h.sinusoid ha) (eventually_continuous hG ha hc β) ?_
  filter_upwards [hz, eventually_gt_atTop (0 : ℝ)] with L hL hp
  simp only [normalizedDifference, hL, div_eq_zero_iff, scale_ne β hp,
    norm_ne_zero_iff.mpr ha, or_false, sub_eq_zero]

end Oscillation
end HeineShephard
