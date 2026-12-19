module

public import HeineShephard.Planar.BoxLimits
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! The energy parameters form a differentiable decreasing bijection from (0,∞) to (0,1). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real
variable {L q : ℝ}

def ePrime (L : ℝ) := (sinh (L/2) - (L/2) * cosh (L/2)) / sinh (L/2)^3

theorem ePrime_neg (hL : 0 < L) : ePrime L < 0 := by
  have h : StrictAntiOn (fun x => sinh x - x*cosh x) (Ici (0:ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (by fun_prop)
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    have hd := (hasDerivAt_sinh x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cosh x))
    erw [hd.deriv]
    nlinarith only [mul_pos hx (sinh_pos_iff.mpr hx)]
  apply div_neg_of_neg_of_pos _ (pow_pos (sh_pos hL) _)
  simpa using h (show (0:ℝ) ∈ Ici 0 from le_rfl) (mem_Ici.mpr (half_pos hL).le) (half_pos hL)

theorem eBox_deriv (hL : 0 < L) : HasDerivAt eBox (ePrime L) L := by
  have h := hasDerivAt_id' L
  have hd := ((h.sub_const 1).add h.neg.exp).div
    ((((h.div_const 2).sinh).pow 2).const_mul 2) (by change 2*sinh (L/2)^2 ≠ 0; have := sh_pos hL; positivity)
  convert! hd using 1
  unfold ePrime
  have he : (1 - exp (-L)) * (sinh (L/2) + cosh (L/2)) = 2 * sinh (L/2) := by
    rw [sinh_add_cosh,← sh_exp,mul_assoc,← exp_add,neg_div,neg_add_cancel,exp_zero,mul_one]
  norm_num [Pi.pow_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply]
  field_simp [(sh_pos hL).ne']
  linarith only [he]

theorem M_deriv (hL : 0 < L) : HasDerivAt (fun x => M x ^ 2) (L/2 * ePrime L) L := by
  have h := hasDerivAt_id' L
  have hd := (h.div (((h.div_const 2).sinh).const_mul 2)
    (by have := sh_pos hL; positivity)).pow 2
  convert! hd using 1
  norm_num [Pi.div_apply]
  unfold ePrime
  field_simp [(sh_pos hL).ne']

theorem eBox_cont : ContinuousOn eBox (Ioi 0) :=
  fun _ h => (eBox_deriv h).continuousAt.continuousWithinAt

theorem eBox_anti : StrictAntiOn eBox (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) eBox_cont
  intro L hL
  rw [interior_Ioi,mem_Ioi] at hL
  rw [(eBox_deriv hL).deriv]
  exact ePrime_neg hL

theorem eBox_mem (hL : 0 < L) : eBox L ∈ Ioo (0:ℝ) 1 := by
  have hp := half_pos hL
  have hle : eBox (L/2) ≤ 1 := by
    apply ge_of_tendsto eBox_zero
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with x hx hxx
    exact (eBox_anti hx hp hxx).le
  exact ⟨eBox_pos hL,(eBox_anti hp hL (half_lt_self hL)).trans_le hle⟩

theorem eBox_surj (hq : q ∈ Ioo (0:ℝ) 1) : ∃ L, 0 < L ∧ eBox L = q := by
  obtain ⟨a,ha,h₁⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    (eBox_zero.eventually (lt_mem_nhds hq.2))).exists
  obtain ⟨b,hb,h₂⟩ := ((eventually_gt_atTop a).and (eBox_top.eventually
    (gt_mem_nhds hq.1))).exists
  obtain ⟨L,hL,he⟩ := intermediate_value_Icc' hb.le
    (eBox_cont.mono (fun _ h => ha.trans_le h.1)) (show q ∈ Icc (eBox b) (eBox a) from ⟨h₂.le,h₁.le⟩)
  exact ⟨L,ha.trans_le hL.1,he⟩

end HeineShephard.Interaction
