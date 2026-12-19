module

public import HeineShephard.Planar.Cubic
public import VolumePolynomials.RealizationCone
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Actual iterated integration in the first variable

The coefficient test in §5.1 can be stated either with iterated Lebesgue
integrals or with the lifted polynomial. We verify the conversion including
both positive dilation factors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory VolumePolynomials
namespace HeineShephard.Interaction

open VolumePolynomials.HigherLift (correction)

abbrev Argument := Fin 3 → ℝ

def iterX (f : Argument → ℝ) : ℕ → Argument → ℝ
  | 0 => f
  | k+1 => fun t => ∫ x in (0:ℝ)..t 0, iterX f k ![x,t 1,t 2]

def term (k : ℕ) (a x : ℝ) : ℝ := a / (k.factorial : ℝ) * x ^ k

theorem term_integral (k : ℕ) (a x : ℝ) :
    (∫ t in (0:ℝ)..x, term k a t) = term (k+1) a x := by
  rw [show (fun t => term k a t) = fun t => a / (k.factorial : ℝ) * t ^ k from rfl,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : k+1 ≠ 0), sub_zero,
    term, Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem term_integrable (k : ℕ) (a x : ℝ) :
    IntervalIntegrable (term k a) volume 0 x :=
  (show Continuous (term k a) by unfold term; fun_prop).intervalIntegrable _ _

theorem iterX_formula (R u b c : ℝ) (k : ℕ) (t : Argument) :
    iterX (Cubic.value R u b c) k t =
      term (k+2) (2*u*(t 1+t 2)) (t 0) +
      term (k+1) (b*t 1^2 + c*R*t 2^2 + (R+1)*t 1*t 2) (t 0) +
      term k (b*t 1^2*t 2 + c*t 1*t 2^2) (t 0) := by
  induction k generalizing t with
  | zero =>
    norm_num [iterX,Cubic.value,term,Nat.factorial]
    ring
  | succ k ih =>
    rw [iterX]
    simp_rw [ih]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [intervalIntegral.integral_add ((term_integrable _ _ _).add (term_integrable _ _ _))
        (term_integrable _ _ _),
      intervalIntegral.integral_add (term_integrable _ _ _) (term_integrable _ _ _),
      term_integral, term_integral, term_integral]

def scaleX (a : ℝ) (t : Argument) : Argument := ![a*t 0,t 1,t 2]

set_option maxHeartbeats 800000 in
theorem iterX_scaled (R u b c : ℝ) (k : ℕ) (t : Argument) :
    (k.factorial : ℝ) / (k+1 : ℝ)^k *
        iterX (Cubic.value R u b c) k (scaleX (k+1 : ℝ) t) =
      evaluate (coefficients k R u b c) t := by
  rw [iterX_formula, evaluate_coefficients]
  simp only [term,scaleX,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Cubic.value,correction,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_add,mul_pow]
  have h : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  field_simp
  ring

def FunctionRealized (d : ℕ) (f : Argument → ℝ) : Prop :=
  ∃ K : Fin 3 → Body d, ∀ t, (∀ i, 0 ≤ t i) → f t = volumeFunction K t

theorem FunctionRealized.scale {d : ℕ} (hd : 0 < d) {f : Argument → ℝ}
    (h : FunctionRealized d f) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    FunctionRealized d (fun t => b*f (scaleX a t)) := by
  obtain ⟨K,hK⟩ := h
  let L : Fin 3 → Body d := ![a • K 0,K 1,K 2]
  let r := b ^ ((d:ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg hb _
  have he : r^d = b := Real.rpow_inv_natCast_pow hb hd.ne'
  refine ⟨fun i => r • L i, fun t ht => ?_⟩
  have hn (i) : 0 ≤ scaleX a t i := by
    fin_cases i
    · exact mul_nonneg ha (ht 0)
    · exact ht 1
    · exact ht 2
  change b * f (scaleX a t) = _
  rw [hK _ hn, volumeFunction, volumeFunction, weightedSum_smul, bodyVolume_smul _ hr,he]
  simp [weightedSum,Fin.sum_univ_three,L,scaleX,smul_smul,mul_comm]

theorem FunctionRealized.scaled_iff {d : ℕ} (hd : 0 < d) {f : Argument → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    FunctionRealized d (fun t => b*f (scaleX a t)) ↔ FunctionRealized d f := by
  refine ⟨fun h => ?_,fun h => h.scale hd ha.le hb.le⟩
  have he (t) : scaleX a (scaleX a⁻¹ t) = t := by
    ext i
    fin_cases i <;> simp [scaleX,ha.ne']
  have hh := h.scale hd (inv_pos.mpr ha).le (inv_pos.mpr hb).le
  simpa only [he,inv_mul_cancel_left₀ hb.ne'] using hh

theorem integral_slice_iff (R u b c : ℝ) (k : ℕ) :
    FunctionRealized (3+k) (iterX (Cubic.value R u b c) k) ↔
      coefficients k R u b c ∈ VolumeLocus 3 (3+k) := by
  have ha : 0 < (k+1 : ℝ) := by positivity
  have hb : 0 < (k.factorial : ℝ) / (k+1 : ℝ)^k :=
    div_pos (by exact_mod_cast Nat.factorial_pos k) (pow_pos ha _)
  rw [← FunctionRealized.scaled_iff (by omega : 0 < 3+k) ha hb]
  simp_rw [iterX_scaled]
  rfl

end HeineShephard.Interaction
