module

public import HeineShephard.Analysis.Window
public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Square-integral bounds on a moving horizontal line

The transform in the paper uses the positive angular frequency and no
prefactor. The real Bochner–Plancherel theorem uses the negative sign and
a unitary prefactor. We identify the two integrals before estimating them.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Filter Set MeasureTheory Complex
open scoped Real Topology ComplexConjugate

def line (y x : ℝ) : ℂ := x + y * I

@[simp] theorem line_re (y x : ℝ) : (line y x).re = x := by simp [line]
@[simp] theorem line_im (y x : ℝ) : (line y x).im = y := by simp [line]

theorem line_continuous (y : ℝ) : Continuous (line y) := by unfold line; fun_prop

theorem line_ne {y : ℝ} (hy : y ≠ 0) (x : ℝ) : line y x ≠ 0 := by
  intro h
  exact hy (by simpa using congrArg Complex.im h)

theorem line_norm_sq (y x : ℝ) : ‖line y x‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, line_re, line_im, sq, sq]

theorem line_norm_ge (y x : ℝ) : |y| ≤ ‖line y x‖ := by
  simpa using Complex.abs_im_le_norm (line y x)

def unitary : ℝ := (2 * π) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2)

theorem unitary_pos : 0 < unitary := by unfold unitary; positivity

theorem angular_identity (f : ℝ → ℝ) (y x : ℝ) :
    bochnerFourier (tilted f (y * I)) x = unitary • hat f (line y (-x)) := by
  rw [bochnerFourier_def, unitary, hat]
  congr 1
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro t
  simp only [tilted, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, Real.inner_apply, line]
  push_cast
  congr 2
  ring

theorem angular_norm (f : ℝ → ℝ) (y x : ℝ) :
    ‖bochnerFourier (tilted f (y * I)) x‖ = unitary * ‖hat f (line y x)‖ := by
  have e : line y (-x) = -conj (line y x) := by apply Complex.ext <;> simp
  rw [angular_identity, e, hat_neg_conj, norm_smul, RCLike.norm_conj,
    Real.norm_eq_abs, abs_of_pos unitary_pos]


variable {a b y : ℝ} {f : ℝ → ℝ}

theorem Window.line_mem (h : Window a b f) (y : ℝ) :
    MemLp (fun x => hat f (line y x)) 2 volume := by
  have hf := (h.int_tilted (y * I)).memLp_bochnerFourier_two (h.mem_tilted _)
  refine hf.of_le_mul (c := unitary⁻¹)
    (h.entire.continuous.comp (line_continuous y)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [angular_norm, inv_mul_cancel_left₀ unitary_pos.ne']

theorem Window.line_bound (h : Window a b f) (hy : decays a b y) :
    (∫ x : ℝ, ‖hat f (line y x)‖ ^ 2) ≤ (∫ t : ℝ, (f t) ^ 2) / unitary ^ 2 := by
  have he := (h.int_tilted (y * I)).integral_norm_sq_bochnerFourier_eq (h.mem_tilted _)
  simp_rw [angular_norm, mul_pow, integral_const_mul] at he
  rw [le_div_iff₀ (sq_pos_of_pos unitary_pos), mul_comm, he]
  refine integral_mono_ae (h.mem_tilted _).norm.integrable_sq h.mem.integrable_sq ?_
  filter_upwards [h.tilted_le (w := y * I) (by simpa using hy)] with x hx
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (by simp)

def lineWeight (y x : ℝ) : ℝ := ‖line y x‖⁻¹

theorem lineWeight_sq (hy : y ≠ 0) :
    (fun x => lineWeight y x ^ 2) =
      (fun x => (y ^ 2)⁻¹ * (1 + (y⁻¹ * x) ^ 2)⁻¹) := by
  ext x
  rw [lineWeight, inv_pow, line_norm_sq, ← mul_inv]
  congr 1
  field_simp
  ring

theorem lineWeight_mem (hy : y ≠ 0) : MemLp (lineWeight y) 2 volume := by
  have hc : Continuous (lineWeight y) := (line_continuous y).norm.inv₀ fun x =>
    norm_ne_zero_iff.mpr (line_ne hy x)
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable, lineWeight_sq hy]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hy)).const_mul _

theorem lineWeight_integral (hy : y ≠ 0) :
    (∫ x, lineWeight y x ^ 2) = π / |y| := by
  rw [lineWeight_sq hy, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_inv,
    ← sq_abs y]
  field_simp


theorem integral_CS {u v : ℝ → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (h₁ : ∀ x, 0 ≤ u x) (h₂ : ∀ x, 0 ≤ v x) :
    (∫ x : ℝ, u x * v x) ≤ Real.sqrt (∫ x, u x ^ 2) * Real.sqrt (∫ x, v x ^ 2) := by
  have hp : Real.HolderConjugate 2 2 := by
    constructor <;> norm_num
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure ℝ))
    (f := u) (g := v) hp (Eventually.of_forall h₁) (Eventually.of_forall h₂)
    (by simpa using hu) (by simpa using hv)
  simpa [Real.sqrt_eq_rpow] using hh

def lineCost (M y : ℝ) := Real.sqrt (M / unitary ^ 2) * Real.sqrt (π / |y|)

theorem lineCost_nonneg (M y : ℝ) : 0 ≤ lineCost M y := by unfold lineCost; positivity

theorem lineCost_atTop (M : ℝ) : Tendsto (lineCost M) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun y : ℝ => π / |y|) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop
  have hh := h₁.sqrt.const_mul (Real.sqrt (M / unitary ^ 2))
  rw [Real.sqrt_zero, mul_zero] at hh
  exact hh

theorem lineCost_neg (M y : ℝ) : lineCost M (-y) = lineCost M y := by
  simp [lineCost]

theorem Window.lineWeighted_line (h : Window a b f) {M : ℝ}
    (hb : (∫ t : ℝ, (f t) ^ 2) ≤ M) (hy : y ≠ 0) (hd : decays a b y) :
    Integrable (fun x => ‖hat f (line y x)‖ * lineWeight y x) ∧
      (∫ x, ‖hat f (line y x)‖ * lineWeight y x) ≤ lineCost M y := by
  have hm := (h.line_mem y).norm
  refine ⟨memLp_one_iff_integrable.mp (hm.mul (lineWeight_mem hy)), ?_⟩
  have hh := integral_CS hm (lineWeight_mem hy) (fun _ => norm_nonneg _) (by
    intro x
    unfold lineWeight
    positivity)
  rw [lineWeight_integral hy] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    ((h.line_bound hd).trans (div_le_div_of_nonneg_right hb (sq_nonneg _)))) (Real.sqrt_nonneg _))


theorem Window.integrate_line (h : Window a b f) {M C : ℝ} {G : ℝ → ℂ}
    (hb : (∫ t : ℝ, (f t) ^ 2) ≤ M) (hy : y ≠ 0) (hd : decays a b y)
    (hC : 0 ≤ C) (hc : Continuous G)
    (he : ∀ x : ℝ, ‖G x‖ ≤ C * (‖hat f (line y x)‖ / ‖line y x‖)) :
    Integrable G ∧ ‖∫ x, G x‖ ≤ C * lineCost M y := by
  obtain ⟨hm, hn⟩ := h.lineWeighted_line hb hy hd
  have hp : ∀ᵐ x : ℝ, ‖G x‖ ≤ C * (‖hat f (line y x)‖ * lineWeight y x) :=
    Eventually.of_forall fun x => by simpa only [lineWeight, div_eq_mul_inv] using he x
  have hi := (hm.const_mul C).mono' hc.aestronglyMeasurable hp
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ?_⟩
  exact (integral_mono_ae hi.norm (hm.const_mul C) hp).trans
    ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hn hC))

theorem Window.integrate_reflected (h : Window a b f) {M C : ℝ} {G : ℝ → ℂ}
    (hb : (∫ t : ℝ, (f t) ^ 2) ≤ M) (hy : y ≠ 0) (hd : decays a b (-y))
    (hC : 0 ≤ C) (hc : Continuous G)
    (he : ∀ x : ℝ, ‖G x‖ ≤ C * (‖hat f (-line y x)‖ / ‖line y x‖)) :
    Integrable G ∧ ‖∫ x, G x‖ ≤ C * lineCost M y := by
  rw [← lineCost_neg]
  apply h.integrate_line hb (neg_ne_zero.mpr hy) hd hC hc
  intro x
  have hl : line (-y) x = conj (line y x) := by apply Complex.ext <;> simp
  have hw := hat_neg_conj f (-line y x)
  rw [map_neg, neg_neg] at hw
  rw [hl, hw, RCLike.norm_conj, RCLike.norm_conj]
  exact he x

end HeineShephard.Spectral

