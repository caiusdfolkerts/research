module

public import HeineShephard.Operator.Inverse
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# A square root on a real Hilbert space

For a symmetric operator A of norm less than two, the map
E ↦ A/4 + (E ∘ E)/2 contracts a closed ball of symmetric operators
of radius strictly smaller than one. At its fixed point,
√2 (I − E) is positive and has square 2I − A.
-/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace NNReal

namespace HeineShephard.Spectral.SquareRoot

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def Symm (A : E →L[ℝ] E) := ∀ x y : E, ⟪A x,y⟫ = ⟪x,A y⟫

def ball (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t : ℝ) : Set (E →L[ℝ] E) :=
  {A | ‖A‖ ≤ t} ∩ {A | Symm A}

def step (A T : E →L[ℝ] E) : E →L[ℝ] E := (1/4:ℝ) • A + (1/2:ℝ) • T.comp T

theorem complete_ball (t : ℝ) : IsComplete (ball E t) := by
  refine (IsClosed.inter (isClosed_le continuous_norm continuous_const) ?_).isComplete
  rw [show {A : E →L[ℝ] E | Symm A} =
    ⋂ x : E, ⋂ y : E, {A | ⟪A x,y⟫ = ⟪x,A y⟫} by ext; simp [Symm]]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)

omit [CompleteSpace E] in
theorem step_symm {A T : E →L[ℝ] E} (ha : Symm A) (ht : Symm T) : Symm (step A T) := by
  intro x y
  simp only [step,add_apply,smul_apply,ContinuousLinearMap.comp_apply,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [ha x y,ht (T x) y,ht x (T y)]

omit [CompleteSpace E] in
theorem step_ball {A : E →L[ℝ] E} {t : ℝ} (ha : Symm A)
    (h : ‖A‖ / 4 + t^2 / 2 ≤ t) : MapsTo (step A) (ball E t) (ball E t) := by
  intro T hT
  refine ⟨?_,step_symm ha hT.2⟩
  unfold step
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hn : ‖T.comp T‖ ≤ t^2 := by
    rw [sq]
    exact (T.opNorm_comp_le T).trans (mul_self_le_mul_self (norm_nonneg _) hT.1)
  linarith

omit [CompleteSpace E] in
theorem step_lipschitz (A : E →L[ℝ] E) {t : ℝ} {T U : E →L[ℝ] E}
    (ht : ‖T‖ ≤ t) (hu : ‖U‖ ≤ t) : ‖step A T - step A U‖ ≤ t * ‖T-U‖ := by
  have he : T.comp T - U.comp U = T.comp (T-U) + (T-U).comp U := by
    ext x
    simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [step,step,add_sub_add_left_eq_sub,← smul_sub,he,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hl := (T.opNorm_comp_le (T-U)).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hr := ((T-U).opNorm_comp_le U).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  linarith [norm_add_le (T.comp (T-U)) ((T-U).comp U)]

theorem exists_step {A : E →L[ℝ] E} (ha : Symm A) (hn : ‖A‖ < 2) :
    ∃ T : E →L[ℝ] E, ‖T‖ < 1 ∧ Symm T ∧ T = step A T := by
  let t : ℝ := (2 + ‖A‖) / 4
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := by unfold t; linarith
  have hb : ‖A‖ / 4 + t^2 / 2 ≤ t := by
    have hsq := pow_le_pow_left₀ ht.le ht'.le 2
    unfold t at hsq ⊢
    linarith
  have hm := step_ball ha hb
  have hC : ContractingWith (⟨t,ht.le⟩ : ℝ≥0) (hm.restrict (step A) (ball E t) (ball E t)) := by
    refine ⟨ht', LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (step A x.val) (step A y.val) ≤ t * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    exact step_lipschitz A x.property.1 y.property.1
  have hz : (0 : E →L[ℝ] E) ∈ ball E t := ⟨by simpa using ht.le,by simp [Symm]⟩
  obtain ⟨T,hT,he,_⟩ := ContractingWith.exists_fixedPoint' (complete_ball t) hm hC hz (edist_ne_top _ _)
  exact ⟨T,hT.1.trans_lt ht',hT.2,he.symm⟩


theorem exists_positive_root {A : E →L[ℝ] E} (ha : Symm A) (hn : ‖A‖ < 2) :
    ∃ S : E →L[ℝ] E, Symm S ∧ (∀ x : E, 0 ≤ ⟪S x,x⟫) ∧
      ∀ x y : E, ⟪S x,S y⟫ = 2 * ⟪x,y⟫ - ⟪A x,y⟫ := by
  obtain ⟨T,hT,hs,he⟩ := exists_step ha hn
  let S := Real.sqrt 2 • (ContinuousLinearMap.id ℝ E - T)
  have hu (x : E) : S x = Real.sqrt 2 • (x - T x) := rfl
  refine ⟨S,?_,?_,?_⟩
  · intro x y
    rw [hu,hu,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,hs x y]
  · intro x
    have hx := (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hT.le)
    have hl := (le_abs_self _).trans (abs_real_inner_le_norm (T x) x)
    rw [hu,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq]
    apply mul_nonneg (Real.sqrt_nonneg _)
    linarith [mul_le_mul_of_nonneg_right hx (norm_nonneg x)]
  intro x y
  have hv : ⟪T x,y⟫ = (1/4) * ⟪A x,y⟫ + (1/2) * ⟪T (T x),y⟫ := by
    calc
      _ = ⟪step A T x,y⟫ := congrArg (fun U : E →L[ℝ] E => ⟪U x,y⟫) he
      _ = _ := by
        rw [step,add_apply,smul_apply,smul_apply,inner_add_left,
          real_inner_smul_left,real_inner_smul_left]
        rfl
  rw [hu,hu,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),inner_sub_left,inner_sub_right,inner_sub_right,
    ← hs x y,← hs (T x) y]
  linarith

end HeineShephard.Spectral.SquareRoot
