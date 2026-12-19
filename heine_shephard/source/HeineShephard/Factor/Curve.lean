module

public import HeineShephard.Factor.KernelGeometry
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analytic dependence of the compact kernel

We use the nonnegative half of the support interval. The kernel is
quadratic in the profile as a map into the Banach space of continuous
functions with the supremum norm.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Factor

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

abbrev Seg := Icc (0 : ℝ) 2
abbrev Curve := C(Seg, ℝ)
abbrev Wave := C(Seg, ℂ)

def clamp (x : ℝ) : Seg := projIcc 0 2 (by norm_num) x

@[fun_prop] theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

@[simp] theorem clamp_val (x : Seg) : clamp x.val = x := projIcc_val _ _

theorem clamp_of_mem {x : ℝ} (hx : x ∈ Seg) : clamp x = ⟨x, hx⟩ := projIcc_of_mem _ hx

def val (f : Curve) (x : ℝ) := f (clamp x)

@[fun_prop] theorem continuous_val (f : Curve) : Continuous (val f) :=
  f.continuous.comp continuous_clamp

theorem val_bound (f : Curve) (x : ℝ) : |val f x| ≤ ‖f‖ :=
  (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm _)

@[simp] theorem val_seg (f : Curve) (x : Seg) : val f x.val = f x := by
  rw [val, clamp_val]

theorem integrable_val_on (f : Curve) {a b : ℝ} : IntegrableOn (val f) (Icc a b) :=
  (continuous_val f).continuousOn.integrableOn_compact isCompact_Icc

def pairing (f g : L2R) : Curve :=
  ⟨fun x => ⟪f, shift x.val g⟫, continuous_const.inner
    ((continuous_shift g).comp continuous_subtype_val)⟩

def pairingMap : L2R →L[ℝ] L2R →L[ℝ] Curve :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ pairing
      (by intro f g h; ext x; simp [pairing, inner_add_left])
      (by intro a f g; ext x; simp [pairing, real_inner_smul_left])
      (by intro f g h; ext x; simp [pairing, inner_add_right])
      (by intro a f g; ext x; simp [pairing, real_inner_smul_right]))
    1 (by
      intro f g
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      exact (norm_inner_le_norm (𝕜 := ℝ) f (shift x.val g)).trans_eq (by rw [LinearIsometry.norm_map]))

def K (h : H) : Curve := pairingMap (profileLp h) (profileLp h)

theorem K_apply (h : H) (x : Seg) : K h x = kernel h x.val := (kernel_eq_inner h x.val).symm

theorem val_K (h : H) {x : ℝ} (hx : x ∈ Seg) : val (K h) x = kernel h x := by
  rw [val, clamp_of_mem hx, K_apply]

theorem analytic_profileLp (h : H) : AnalyticAt ℝ profileLp h :=
  analyticAt_const.add (perturbations.subtypeL.analyticAt h)

theorem analytic_K (h : H) : AnalyticAt ℝ K h :=
  (pairingMap.analyticAt_bilinear _).comp₂ (analytic_profileLp h) (analytic_profileLp h)

theorem kernel_unif (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : H in 𝓝 0, ∀ x : ℝ, |kernel h x - kernel 0 x| < ε := by
  have ht := (analytic_K 0).continuousAt.tendsto
  filter_upwards [ht (Metric.ball_mem_nhds _ hε)] with h hh x
  by_cases hx : x ∈ Icc (-2 : ℝ) 2
  · let y : Seg := ⟨|x|, abs_nonneg _, abs_le.mpr hx⟩
    have he (g : H) : K g y = kernel g x := by
      rw [K_apply]
      change kernel g |x| = _
      rcases le_total 0 x with hp | hn
      · rw [abs_of_nonneg hp]
      · rw [abs_of_nonpos hn, kernel_even]
    rw [← he h, ← he 0, ← Real.norm_eq_abs]
    have hd : ‖K h - K 0‖ < ε := by rwa [← dist_eq_norm]
    exact ((K h - K 0).norm_coe_le_norm y).trans_lt hd
  · rw [kernel_support _ _ hx, kernel_support _ _ hx, sub_zero, abs_zero]
    exact hε

end HeineShephard.Spectral.Factor
