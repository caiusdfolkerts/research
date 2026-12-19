module

public import HeineShephard.Arithmetic.General.PrintedWords
public import HeineShephard.Arithmetic.General.Unsigned

/-!
# The original segment sum of (6.3)

All finite words occur. The generators are exactly (pP_rev(w))ⱼ T_w(2,r).
We show equality of actual convex bodies with the reduced series after a
single positive rational dilation, for every strictly positive input row.
-/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.BodySupport MixedVolume Matrix

namespace HeineShephard.Arithmetic.General.Printed

variable {s m : ℕ} (e : Program s m)

def origin (s : ℕ) : P2 := (2,r s)
def E (s : ℕ) : K2 := bar (origin s)
def T (a : Letter s) : P2 →L[ℝ] P2 := (epsilon e : ℝ) • branch a

theorem T_apply (a : Letter s) (x : P2) :
    T e a x = ((rho e : ℝ) / q s) • (x.1 + digit a * x.2,q s * x.2) := by
  rw [T,_root_.smul_apply,branch_apply,rho,Rat.cast_mul,qQ_cast,
    mul_div_cancel_left₀ _ (q_pos s).ne']

theorem T_norm (a : Letter s) (x : P2) :
    ‖T e a x‖ ≤ (rho e : ℝ) * ‖x‖ := by
  rw [T,_root_.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Rat.cast_pos.mpr (epsilon_pos e)),rho,Rat.cast_mul,qQ_cast]
  rw [mul_comm (q s),mul_assoc]
  exact mul_le_mul_of_nonneg_left (branch_norm _ _) (Rat.cast_pos.mpr (epsilon_pos e)).le

def vector : Word s → P2
  | [] => origin s
  | a :: w => T e a (vector w)

theorem vector_eq (w : Word s) :
    vector e w = (r s * (rho e : ℝ)^w.length) • dir w := by
  induction w with
  | nil =>
    ext <;> simp [vector,origin,dir]
    have hr := r_pos s
    field_simp
  | cons a w ih =>
    rw [vector,ih,map_smul,T,_root_.smul_apply,branch_dir,
      smul_smul,smul_smul,List.length_cons,pow_succ]
    congr 1
    rw [rho,Rat.cast_mul,qQ_cast]
    ring

/-- The words act on the seed from the left and on the initial row in
reverse order from the right. -/
def generator (j : State m) (w : Word s) : P2 :=
  (prob (normalizedCode e) w j : ℝ) • vector e w

theorem generator_eq (j : State m) (w : Word s) : generator e j w = atom e j w • dir w := by
  rw [generator,vector_eq,smul_smul,mul_comm,atom]

theorem prob_nonneg (h : StrictRow e) (w : Word s) (j : State m) :
    0 ≤ prob (normalizedCode e) w j := by
  induction w generalizing j with
  | nil => rw [prob_nil]; exact (normalized_strict e h).nonneg _
  | cons a w ih =>
    rw [prob_cons,normalized_transition]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (h.positive a i j).le

theorem atom_nonneg (h : StrictRow e) (j : State m) (w : Word s) : 0 ≤ atom e j w :=
  mul_nonneg (mul_nonneg (r_pos s).le (pow_nonneg (Rat.cast_pos.mpr (rho_pos e)).le _))
    (Rat.cast_nonneg.mpr (prob_nonneg e h w j))

variable [Proper e]

theorem generator_summable (j : State m) : Summable (fun w => ‖generator e j w‖) := by
  simpa only [generator_eq,norm_smul,dir_norm,mul_one] using (atom_summable e j).norm

def K (j : State m) : K2 :=
  IndexedSeries.segmentSeriesBody (generator e j) (generator_summable e j)

theorem K_support (h : StrictRow e) (j : State m) (l : L2) :
    support (K e j) l = ∑' w, atom e j w * ((1/2:ℝ) * |l (dir w)|) := by
  rw [K,SeriesSupport.support_series,← tsum_mul_left]
  apply tsum_congr
  intro w
  rw [generator_eq,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (atom_nonneg e h j w)]
  ring

theorem support_sum (j : State m) (l : L2) :
    HasSum (fun w => atom e j w * ((1/2:ℝ) * |l (dir w)|))
      ((factor e : ℝ) * support (unsigned e j) l) := by
  let F : Word s → ℝ := fun w => originalMass e j w * ((1/2:ℝ) * |l (dir w)|)
  have hf : Summable F := by
    apply ((original_summable e j).norm.mul_right (1/2 * ‖l‖)).of_norm_bounded
    intro w
    unfold F; rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa [Real.norm_eq_abs,dir_norm] using l.le_opNorm (dir w)
  have ht : HasSum (fun w => if reduced w then F w else 0) (support (unsigned e j) l) := by
    apply (weight_term e j l).congr_fun
    intro w
    by_cases hw : reduced w <;> simp [F,weight,originalMass,hw]
  apply ((collapse hf ht).mul_left (factor e : ℝ)).congr_fun
  intro w
  simp only [F,atom_eq,dir,slope_more]
  ring

theorem K_eq (h : StrictRow e) (j : State m) :
    K e j = (factor e : ℝ) • unsigned e j := by
  apply SeriesSupport.ext
  intro l
  rw [K_support e h,SeriesSupport.support_smul _ _ (Rat.cast_pos.mpr (factor_pos e)).le]
  exact (support_sum _ _ _).tsum_eq

theorem K_positive_area (h : StrictRow e) (j : State m) : 0 < area (K e j) := by
  rw [K_eq e h]
  have hp := (Rat.cast_pos (K := ℝ)).mpr (factor_pos e)
  have hu := unsigned_area e j
  have hx := polar_smul_left (unsigned e j) ((factor e : ℝ) • unsigned e j) hp.le
  rw [polar_self,polar_smul_right _ _ hp.le,polar_self] at hx
  linarith [mul_pos hp (mul_pos hp (mul_pos (by norm_num : (0:ℝ)<2) hu))]

end HeineShephard.Arithmetic.General.Printed
