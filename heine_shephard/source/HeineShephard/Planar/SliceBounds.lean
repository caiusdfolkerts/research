module

public import HeineShephard.Planar.BodyEnergy
public import HeineShephard.Planar.LiftAverage
public import HeineShephard.Planar.LiftRealization
public import HeineShephard.Planar.IteratedSlice
public import HeineShephard.Planar.Plucker

/-! # Exact inequalities (5.5) and (5.6) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory VolumePolynomials
open scoped Pointwise
namespace HeineShephard.Interaction

open PlanarMixedForm PlanarExtrusion PlanarCorner
open PlanarInteraction (area_le_width_mul_height triple IsInteraction proposition_4_3)

theorem mixedArea_upper (A B : Shape) :
    2 * mixedArea volume A B ≤ width A * height B + height A * width B := by
  let K : Planar.Tuple 4 := ![A,B,unitX,unitY]
  have h := Planar.Realized.plucker (B := Planar.mixedMatrix K) ⟨K,rfl⟩ 0 1 2 3
  have hx (P : Shape) : mixedArea volume P unitX = height P / 2 := by
    linarith only [twice_mixedArea_unitX P]
  have hy (P : Shape) : mixedArea volume P unitY = width P / 2 := by
    linarith only [twice_mixedArea_unitY P]
  norm_num [Planar.mixedMatrix_apply,K,hx,hy] at h
  linarith only [h]

variable {R u b c T E : ℝ}

theorem cubic_iff (hR : 1 < R) (hu : 0 < u) (hb : 0 < b) (hc : 0 < c) :
    Cubic.coefficients R u b c ∈ VolumeLocus 3 3 ↔
      ∃ D : NormalizedPlanarData R u b c, volume.real (D.A : Set Plane) = u*D.T := by
  constructor
  · intro h
    have hh : coefficients 0 R u b c ∈ VolumeLocus 3 (3+0) := lift 0 h
    obtain ⟨D,hd⟩ := normalized hR hu hb hc hh
    exact ⟨D,hd rfl⟩
  · rintro ⟨D,hd⟩
    exact normalized_mem_volumeLocus D hd

theorem NormalizedPlanarData.estimate (D : NormalizedPlanarData R u b c) {Q : Shape}
    (hQ : IsInteraction D.B D.C Q) :
    0 ≤ (R+1)*(1-D.T) ∧
    (R+1)*(1-D.T) ≤ 2 * Real.sqrt ((R-u*D.T)*(1-volume.real (Q : Set Plane))) ∧
    u*D.T ≤ R := by
  have h := mixedArea_upper D.A Q
  rw [D.A_width, D.A_height, hQ.1, hQ.2.1, one_mul, mul_one] at h
  have ht : 2 * mixedArea volume D.A Q = (R+1)*D.T :=
    (hQ.2.2 D.A).symm.trans D.triple_value
  have hA := area_le_width_mul_height D.A
  rw [D.A_width,D.A_height,one_mul] at hA
  have hQ' := area_le_width_mul_height Q
  rw [hQ.1,hQ.2.1,one_mul] at hQ'
  have hh := unit_width_lower_bound D.A Q D.A_width D.A_height rfl hQ.1 hQ.2.1 rfl
  have hr := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (sub_le_sub_left D.A_area R) (sub_nonneg.mpr hQ'))
  exact ⟨by linarith only [h,ht], by linarith only [hh,hr,ht], D.A_area.trans hA⟩

def SliceBounds (R u T E : ℝ) : Prop :=
  0 ≤ 1-T ∧ 1-T ≤ 4*R*E/(R+1)^2 ∧
    0 ≤ (u-R)*T ∧ (u-R)*T ≤ R^2*E/(R+1)^2

theorem complete_square (hR : 1 < R) (hu : R ≤ u) (hT : 0 < T) (hE : 0 ≤ E)
    (hδ : 0 ≤ (R+1)*(1-T)) (hU : (R+1)*(1-T) ≤ 2*Real.sqrt ((R-u*T)*E))
    (ha : u*T ≤ R) : SliceBounds R u T E := by
  have h1 : 0 < R+1 := by linarith
  have hn := nonneg_of_mul_nonneg_right hδ h1
  have hp := mul_nonneg (sub_nonneg.mpr hu) hT.le
  have hh := pow_le_pow_left₀ hδ hU 2
  rw [mul_pow (2:ℝ), Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ha) hE)] at hh
  refine ⟨hn, ?_, hp, ?_⟩
  · rw [le_div_iff₀ (sq_pos_of_pos h1)]
    rcases hn.eq_or_lt with he | ht
    · rw [← he, zero_mul]
      exact mul_nonneg (by linarith) hE
    apply le_of_mul_le_mul_left _ ht
    linarith only [hh,mul_nonneg hp hE]
  · rw [le_div_iff₀ (sq_pos_of_pos h1)]
    rcases hE.eq_or_lt with he | he
    · rw [← he,mul_zero] at hh ⊢
      have hz : (R+1)*(1-T) = 0 :=
        eq_zero_of_pow_eq_zero (le_antisymm (by linarith only [hh]) (sq_nonneg _))
      have ht := (mul_eq_zero.mp hz).resolve_left h1.ne'
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [ha,congrArg (fun x => R*x) ht])
        (sq_nonneg _)
    apply le_of_mul_le_mul_left _ (show 0 < 4*E by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (R+1)),
      sq_nonneg ((R+1)^2*(1-T)-2*R*E)]

theorem SliceBounds.simple (h : SliceBounds R u T E) (hR : 1 < R)
    (hE : E ∈ Icc (0:ℝ) 1) :
    0 ≤ 1-T ∧ 1-T ≤ 4/R ∧ (u-R)*T ≤ E := by
  have h1 : 0 < R+1 := by linarith
  have hr : 0 < R := zero_lt_one.trans hR
  refine ⟨h.1,h.2.1.trans ?_,h.2.2.2.trans ?_⟩
  · rw [div_le_div_iff₀ (sq_pos_of_pos h1) hr]
    linarith only [hR,mul_le_mul_of_nonneg_left hE.2 (sq_nonneg R)]
  · rw [div_le_iff₀ (sq_pos_of_pos h1)]
    rw [mul_comm E]
    exact mul_le_mul_of_nonneg_right
      (show R^2 ≤ (R+1)^2 by nlinarith) hE.1

theorem slice_upper {k : ℕ} (hR : 1 < R) (hu : R ≤ u) (hb : 0 < b) (hc : 0 < c)
    (h : coefficients k R u b c ∈ VolumeLocus 3 (3+k)) :
    ∃ T E, 0 < T ∧ E ∈ Icc (0:ℝ) 1 ∧
      BodyRegion (2*(1-b*T)) (2*(1-c*T)) (2*E) ∧ SliceBounds R u T E := by
  obtain ⟨D,_⟩ := normalized hR ((zero_lt_one.trans hR).trans_le hu) hb hc h
  obtain ⟨Q,hQ,_⟩ := proposition_4_3 D.B D.C D.B_width D.B_height D.C_width D.C_height
  let E := 1 - volume.real (Q : Set Plane)
  have he : E ∈ Icc (0:ℝ) 1 := by
    have hh := energy_range (K := Q) ⟨hQ.1,hQ.2.1⟩
    change 2*E ∈ Icc (0:ℝ) 2 at hh
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  obtain ⟨h₁,h₂,h₃⟩ := D.estimate hQ
  exact ⟨D.T,E,D.T_pos,he,
    ⟨D.B,D.C,Q,⟨D.B_width,D.B_height⟩,⟨D.C_width,D.C_height⟩,hQ,
      by rw [energy,D.B_area],by rw [energy,D.C_area],rfl⟩,
    complete_square hR hu D.T_pos he.1 h₁ h₂ h₃⟩

end HeineShephard.Interaction
