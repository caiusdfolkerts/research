module

public import HeineShephard.Operator.Riesz

/-!
# Testing convolutions of two weakly convergent sequences

On bounded windows convolution with a fixed test takes weak convergence
on the L² unit ball to strong convergence. Associativity then gives
convergence against the test when both inputs vary weakly.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace ENNReal

namespace HeineShephard.Spectral.Joint

variable {a b c d e t : ℝ} {w : ℝ → ℝ} {f : ℕ → Band a b} {u : Band a b}
  {g : ℕ → Band c d} {v : Band c d}

def WeakLimit (f : ℕ → Band a b) (u : Band a b) : Prop :=
  ∀ y : Band a b, Tendsto (fun n => ⟪f n,y⟫) atTop (𝓝 ⟪u,y⟫)

theorem WeakLimit.test (hf : WeakLimit f u) (hw : MemLp w 2 volume) :
    Tendsto (fun n => product (f n).val w) atTop (𝓝 (product u.val w)) := by
  have he (z : Band a b) : product z.val w = ⟪z,compress a b w hw⟫ := by
    rw [real_inner_comm,compress_inner,product_symm]
  simp_rw [he]
  exact hf _

theorem WeakLimit.point (hf : WeakLimit f u) (hw : MemLp w 2 volume) (x : ℝ) :
    Tendsto (fun n => conv (f n).val w x) atTop (𝓝 (conv u.val w x)) :=
  hf.test (w := fun t => w (x-t)) (hw.comp_measurePreserving
    (volume.measurePreserving_sub_left x))

theorem unit_bound {z : Band a b} (hz : ‖z‖ ≤ 1) : sqNorm z.val ≤ 1 := by
  rw [Band.norm_sq]
  simpa using pow_le_pow_left₀ (norm_nonneg _) hz 2

theorem point_bound {z : Band a b} (hz : ‖z‖ ≤ 1) (hw : MemLp w 2 volume) (x : ℝ) :
    (conv z.val w x)^2 ≤ sqNorm w :=
  (conv_sq_bound z.window.mem hw x).trans
    (mul_le_of_le_one_left (sqNorm_nonneg _) (unit_bound hz))

theorem WeakLimit.strong (hf : WeakLimit f u) (hn : ∀ n, ‖f n‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hw : Window e t w) :
    Tendsto (fun n => sqNorm (fun x => conv (f n).val w x - conv u.val w x)) atTop (𝓝 0) := by
  let I := Icc (a+e) (b+t)
  have h₀ : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
  rw [h₀]
  apply tendsto_integral_of_dominated_convergence (I.indicator (fun _ => 4 * sqNorm w))
  · intro n
    exact ((((f n).window.convolve hw).diff
      (u.window.convolve hw)).mem.integrable_sq).aestronglyMeasurable
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  · intro n
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [point_bound (hn n) hw.mem x,point_bound hu hw.mem x,
        sq_nonneg (conv (f n).val w x + conv u.val w x)]
    · simp only [indicator_of_notMem hx,(f n).window.conv_out hw hx,u.window.conv_out hw hx]
      simp
  · refine Eventually.of_forall fun x => ?_
    simpa using ((hf.point hw.mem x).sub_const (conv u.val w x)).pow 2

theorem WeakLimit.pair (hf : WeakLimit f u) (hg : WeakLimit g v)
    (hn : ∀ n, ‖f n‖ ≤ 1) (hm : ∀ n, ‖g n‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : Window e t w) :
    Tendsto (fun n => product (conv (f n).val (g n).val) w) atTop
      (𝓝 (product (conv u.val v.val) w)) := by
  let T (z : Band c d) := mirror (conv z.val (mirror w))
  have hT (z : Band c d) : Window (-(d + -e)) (-(c + -t)) (T z) :=
    (z.window.convolve hw.mirror_mem).mirror_mem
  have he (y : Band a b) (z : Band c d) :
      product (conv y.val z.val) w = product y.val (T z) := by
    rw [product_conv,product_conv,y.window.assoc z.window hw.mirror_mem]
    unfold T
    rw [mirror_involutive]
  simp_rw [he]
  let err (n : ℕ) := fun x => T (g n) x - T v x
  have hE (n : ℕ) : MemLp (err n) 2 volume := ((hT (g n)).diff (hT v)).mem
  have herr : Tendsto (fun n => sqNorm (err n)) atTop (𝓝 0) := by
    refine (hg.strong hm hv hw.mirror_mem).congr' ?_
    refine Eventually.of_forall fun n => ?_
    exact (integral_neg_eq_self
      (fun x => (conv (g n).val (mirror w) x - conv v.val (mirror w) x)^2) volume).symm
  have hp (n : ℕ) : |product (f n).val (err n)| ≤ Real.sqrt (sqNorm (err n)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((product_bound (f n).window.mem (hE n)).trans
      (mul_le_of_le_one_left (sqNorm_nonneg _) (unit_bound (hn n))))
  have hd : Tendsto (fun n => product (f n).val (err n)) atTop (𝓝 0) := by
    have hs := herr.sqrt
    rw [Real.sqrt_zero] at hs
    have hneg := hs.neg
    rw [neg_zero] at hneg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hs
      (fun n => (abs_le.mp (hp n)).1) (fun n => (abs_le.mp (hp n)).2)
  have h := hd.add (hf.test (hT v).mem)
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [product,err,mul_sub]
  erw [integral_sub ((f n).window.mem.integrable_mul (hT (g n)).mem)
    ((f n).window.mem.integrable_mul (hT v).mem),sub_add_cancel]
  rfl

theorem WeakLimit.intervals (hf : WeakLimit f u) (hg : WeakLimit g v)
    (hn : ∀ n, ‖f n‖ ≤ 1) (hm : ∀ n, ‖g n‖ ≤ 1) (hv : ‖v‖ ≤ 1) (s t : ℝ) :
    Tendsto (fun n => ∫ x in Icc s t, conv (f n).val (g n).val x) atTop
      (𝓝 (∫ x in Icc s t, conv u.val v.val x)) := by
  let w := truncate s t (fun _ => (1 : ℝ))
  have hw : Window s t w := truncate_window continuous_const _ _
  have he (p : ℝ → ℝ) : product p w = ∫ x in Icc s t, p x := by
    have h : (fun x => p x * w x) = (Icc s t).indicator p := by
      funext x
      by_cases h : x ∈ Icc s t <;> simp [w,truncate,h]
    rw [product,h,integral_indicator measurableSet_Icc]
  simpa only [he] using hf.pair hg hn hm hv hw

end HeineShephard.Spectral.Joint
