module

public import HeineShephard.Planar.BoxDeriv
public import HeineShephard.Planar.BoxLower

/-! The limit B(q), its derivative, and elimination of the hyperbolic sine. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real
variable {q L : ℝ}

def radius (q : ℝ) :=
  if h : q ∈ Ioo (0:ℝ) 1 then (eBox_surj h).choose else 0

theorem radius_spec (hq : q ∈ Ioo (0:ℝ) 1) :
    0 < radius q ∧ eBox (radius q) = q := by
  rw [radius,dite_eq_left hq]
  exact (eBox_surj hq).choose_spec

theorem radius_eBox (hL : 0 < L) : radius (eBox L) = L :=
  eBox_anti.injOn (radius_spec (eBox_mem hL)).1 hL (radius_spec (eBox_mem hL)).2

theorem radius_cont (hq : q ∈ Ioo (0:ℝ) 1) : ContinuousAt radius q := by
  rw [ContinuousAt,tendsto_order]
  obtain ⟨hr,he⟩ := radius_spec hq
  constructor
  · intro b hb
    by_cases h : 0 < b
    · have h' := eBox_anti h hr hb
      rw [he] at h'
      filter_upwards [Ioo_mem_nhds hq.1 hq.2, gt_mem_nhds h'] with x hx hxb
      obtain ⟨hx₁,hx₂⟩ := radius_spec hx
      by_contra! hn
      have hm := eBox_anti.antitoneOn hx₁ h hn
      linarith
    · filter_upwards [Ioo_mem_nhds hq.1 hq.2] with x hx
      exact (le_of_not_gt h).trans_lt (radius_spec hx).1
  · intro b hb
    have h := hr.trans hb
    have h' := eBox_anti hr h hb
    rw [he] at h'
    filter_upwards [Ioo_mem_nhds hq.1 hq.2, lt_mem_nhds h'] with x hx hxb
    obtain ⟨hx₁,hx₂⟩ := radius_spec hx
    by_contra! hn
    have hm := eBox_anti.antitoneOn h hx₁ hn
    linarith

theorem radius_limit : Tendsto radius (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro b
  let c := max b 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (eBox_pos hc))] with x hx hxc
  obtain ⟨hx₁,hx₂⟩ := radius_spec (show x ∈ Ioo (0:ℝ) 1 from
    ⟨hx,lt_trans hxc (eBox_mem hc).2⟩)
  have hb : b ≤ c := le_max_left _ _
  by_contra! hn
  have hm := eBox_anti hx₁ hc (hn.trans_le hb)
  linarith

theorem radius_deriv (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt radius (ePrime (radius q))⁻¹ q :=
  HasDerivAt.of_local_left_inverse (radius_cont hq)
    (eBox_deriv (radius_spec hq).1) (ePrime_neg (radius_spec hq).1).ne
    (by filter_upwards [Ioo_mem_nhds hq.1 hq.2] with _ hx; exact (radius_spec hx).2)

def B (q : ℝ) := M (radius q) ^ 2

theorem B_eBox (hL : 0 < L) : B (eBox L) = M L ^ 2 := by rw [B,radius_eBox hL]

theorem B_pos (hq : q ∈ Ioo (0:ℝ) 1) : 0 < B q :=
  sq_pos_of_pos (M_pos (radius_spec hq).1)

theorem box_ratio_limit (hL : 0 < L) :
    Tendsto (fun R => J (eBox L) (eBox R) / eBox R) atTop (𝓝 (M L ^ 2)) := by
  have h := (overlap_limit L).const_mul (M L ^ 2)
  rw [mul_one] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop L] with R hR
    exact box_ratio_lower hL hR (eBox_pos (hL.trans hR))
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact (div_le_iff₀ (eBox_pos hR)).mpr (J_upper hL (eBox_range hR))

theorem B_limit (hq : q ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun η => J q η / η) (𝓝[>] 0) (𝓝 (B q)) := by
  obtain ⟨hr,he⟩ := radius_spec hq
  apply ((box_ratio_limit hr).comp radius_limit).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with η hη hη'
  simp only [Function.comp_def,he,(radius_spec (show η ∈ Ioo (0:ℝ) 1 from ⟨hη,hη'⟩)).2]

theorem B_deriv (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivAt B (radius q / 2) q := by
  have h := (M_deriv (radius_spec hq).1).comp q (radius_deriv hq)
  rw [mul_assoc,mul_inv_cancel₀ (ePrime_neg (radius_spec hq).1).ne,mul_one] at h
  exact h

theorem derivative_identity (hL : 0 < L) : 2 * deriv B (eBox L) = L := by
  rw [(B_deriv (eBox_mem hL)).deriv,radius_eBox hL,mul_div_cancel₀ _ two_ne_zero]

theorem eliminate (hL : 0 < L) :
    2 * B (eBox L) * (1-L) + eBox L * L^2 = 2 * B (eBox L) * exp (-L) := by
  rw [B_eBox hL,M,eBox]
  field_simp [(sh_pos hL).ne']
  ring

theorem exp_iff {x y : ℝ} (hx : 0 < x) :
    exp x = y ↔ ∃ q, q ∈ Ioo (0:ℝ) 1 ∧ 2 * deriv B q = x ∧
      y * (2 * B q * (1-x) + q*x^2) = 2 * B q := by
  constructor
  · rintro rfl
    refine ⟨eBox x,eBox_mem hx,derivative_identity hx,?_⟩
    rw [eliminate hx,mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
  · rintro ⟨q,hq,hd,he⟩
    obtain ⟨hr,hqr⟩ := radius_spec hq
    rw [(B_deriv hq).deriv,mul_div_cancel₀ _ two_ne_zero] at hd
    rw [hd] at hqr
    rw [← hqr,eliminate hx,exp_neg] at he
    have hp := B_pos (eBox_mem hx)
    field_simp [(exp_pos x).ne',hp.ne'] at he
    linarith

end HeineShephard.Interaction
