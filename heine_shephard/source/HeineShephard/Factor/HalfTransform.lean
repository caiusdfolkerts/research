module

public import HeineShephard.Factor.Curve
public import HeineShephard.Factor.Modulate
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# One-sided transforms on the compact segment

Evaluating a single Banach-algebra exponential gives a continuous
function of x ∈ [0,2] for each complex frequency. This proves joint
real analyticity and entire dependence on the frequency, without
differentiating an improper integral.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral.Factor

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

def gen : Wave := ⟨fun x => Complex.I * (x.val : ℂ), by fun_prop⟩

def wave (w : ℂ) : Wave := NormedSpace.exp (w • gen)

theorem wave_apply (w : ℂ) (x : Seg) : wave w x = phase w x.val := by
  let ev := ContinuousMap.evalAlgHom ℂ ℂ x
  have he : Continuous ev := (ContinuousMap.evalCLM ℂ x : Wave →L[ℂ] ℂ).continuous
  change ev (NormedSpace.exp (w • gen)) = _
  rw [NormedSpace.map_exp ev he, ← Complex.exp_eq_exp_ℂ]
  change Complex.exp (w * (Complex.I * (x.val : ℂ))) = Complex.exp _
  congr 1
  ring

theorem wave_analytic (w : ℂ) : AnalyticAt ℂ wave w := by
  have hs : AnalyticAt ℂ (fun z : ℂ => z • gen) w := analyticAt_id.smul analyticAt_const
  exact (NormedSpace.exp_analytic _).comp hs

def complexify : Curve →L[ℝ] Wave := Complex.ofRealCLM.compLeftContinuous ℝ Seg

theorem complexify_apply (f : Curve) (x : Seg) : complexify f x = (f x : ℂ) := rfl

theorem wave_integrable (f : Wave) : IntegrableOn (fun x => f (clamp x)) Seg :=
  (f.continuous.comp continuous_clamp).continuousOn.integrableOn_compact isCompact_Icc

def total : Wave →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f : Wave => ∫ x in Seg, f (clamp x)
      map_add' := fun f g => integral_add (wave_integrable f) (wave_integrable g)
      map_smul' := by
        intro a f
        change (∫ x in Seg, a • f (clamp x)) = a • ∫ x in Seg, f (clamp x)
        exact integral_smul _ _ }
    2 (by
      intro f
      change ‖∫ x in Seg, f (clamp x)‖ ≤ _
      refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
        (fun x _ => f.norm_coe_le_norm (clamp x))).trans_eq ?_
      rw [Real.volume_real_Icc_of_le (by norm_num), sub_zero, mul_comm])

def half (f : Curve) (w : ℂ) := total (wave w * complexify f)

theorem half_eq (f : Curve) (w : ℂ) :
    half f w = ∫ x in Seg, phase w x * (val f x : ℂ) := by
  change (∫ x in Seg, wave w (clamp x) * complexify f (clamp x)) = _
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  rw [wave_apply, complexify_apply, val, clamp_of_mem hx]

theorem half_interval (f : Curve) (w : ℂ) :
    half f w = ∫ x : ℝ in 0..2, phase w x * (val f x : ℂ) := by
  rw [half_eq, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    Seg, integral_Icc_eq_integral_Ioc]

theorem half_analytic (f : Curve) (w : ℂ) :
    AnalyticAt ℝ (fun p : Curve × ℂ => half p.1 p.2) (f, w) := by
  have ha : AnalyticAt ℝ (fun p : Curve × ℂ => wave p.2) (f, w) :=
    ((wave_analytic w).restrictScalars (𝕜 := ℝ)).comp_of_eq (analyticAt_snd (p := (f, w))) rfl
  have hb : AnalyticAt ℝ (fun p : Curve × ℂ => complexify p.1) (f, w) :=
    (complexify.analyticAt f).comp analyticAt_fst
  exact ((total.restrictScalars ℝ).analyticAt _).comp (ha.mul hb)

theorem half_entire (f : Curve) (w : ℂ) : AnalyticAt ℂ (half f) w :=
  (total.analyticAt _).comp ((wave_analytic w).mul analyticAt_const)

theorem half_conj (f : Curve) (w : ℂ) : half f (-conj w) = conj (half f w) := by
  simp only [half_eq, ← integral_conj, phase_conj, map_mul, Complex.conj_ofReal]

theorem half_zero (f : Curve) : half f 0 = (∫ x in Seg, val f x : ℝ) := by
  simp only [half_eq, phase_zero, one_mul, integral_complex_ofReal]

theorem half_add (f g : Curve) (w : ℂ) : half (f+g) w = half f w + half g w := by
  rw [half, half, half, map_add, mul_add, map_add]

theorem half_sub (f g : Curve) (w : ℂ) : half (f-g) w = half f w - half g w := by
  rw [half, half, half, map_sub, mul_sub, map_sub]

theorem half_smul (c : ℝ) (f : Curve) (w : ℂ) : half (c • f) w = (c : ℂ) * half f w := by
  rw [half, half, map_smul, mul_smul_comm]
  change total (c • (wave w * complexify f)) = c • total (wave w * complexify f)
  exact (total.restrictScalars ℝ).map_smul _ _

def lOne (f : Curve) : ℝ := ∫ x in Seg, |val f x|

theorem lOne_nonneg (f : Curve) : 0 ≤ lOne f := integral_nonneg fun _ => abs_nonneg _

theorem half_bound (f : Curve) {w : ℂ} (hw : 0 ≤ w.im) : ‖half f w‖ ≤ lOne f := by
  rw [half_eq]
  refine norm_integral_le_of_norm_le (integrable_val_on f).abs ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (phase_bound hw ht.1)

def paired (f : Curve) (w : ℂ) : ℂ := half f w + half f (-w)

theorem paired_sub (f g : Curve) (w : ℂ) : paired (f-g) w = paired f w - paired g w := by
  simp only [paired, half_sub]
  ring

theorem paired_smul (c : ℝ) (f : Curve) (w : ℂ) : paired (c • f) w = (c : ℂ) * paired f w := by
  simp only [paired, half_smul, mul_add]

end HeineShephard.Spectral.Factor
