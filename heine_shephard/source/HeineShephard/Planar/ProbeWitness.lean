module

public import HeineShephard.Planar.ProbeTriangle

/-! # Interpolation between hexagons and minimizing triangles -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Probes
open Plucker

variable {x y z a b c p q r : ℝ}

theorem M_add (A B C : PlanarBody) : M (A+B) C = M A C + M B C := by
  rw [M,M,M,mixedArea_add_left,mul_add]

theorem M_scale (A B : PlanarBody) {t : ℝ} (ht : 0 ≤ t) : M (t • A) B = t*M A B := by
  rw [M,M,mixedArea_smul_left _ _ _ ht,mul_left_comm]

theorem M_UU : M U U = 0 := by norm_num [U,M_seg_seg,determinant]
theorem M_UV : M U V = 1 := by norm_num [U,V,M_seg_seg,determinant]
theorem M_UW : M U W = 1 := by norm_num [U,W,M_seg_seg,determinant]
theorem M_VU : M V U = 1 := (M_comm _ _).trans M_UV
theorem M_VV : M V V = 0 := by norm_num [V,M_seg_seg,determinant]
theorem M_VW : M V W = 1 := by norm_num [V,W,M_seg_seg,determinant]
theorem M_WU : M W U = 1 := (M_comm _ _).trans M_UW
theorem M_WV : M W V = 1 := (M_comm _ _).trans M_VW
theorem M_WW : M W W = 0 := by norm_num [W,M_seg_seg,determinant]

theorem hexagon (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Witness (q+r) (p+r) (p+q) (2*S p q r) := by
  let A := p • U + q • V + r • W
  have h (B) : M A B = p*M U B + q*M V B + r*M W B := by
    unfold A
    rw [M_add, M_add, M_scale _ _ hp, M_scale _ _ hq, M_scale _ _ hr]
  have hu : M A U = q+r := by rw [h, M_UU, M_VU, M_WU]; ring
  have hv : M A V = p+r := by rw [h, M_UV, M_VV, M_WV]; ring
  have hw : M A W = p+q := by rw [h, M_UW, M_VW, M_WW]; ring
  refine ⟨A,hu,hv,hw,?_⟩
  rw [h, M_comm U, M_comm V, M_comm W, hu, hv, hw, S]
  ring

theorem Witness.interpolate (ha : Witness x y z a) (hb : Witness x y z b)
    (hc : a ≤ c) (hc' : c ≤ b) : Witness x y z c := by
  obtain ⟨A,hU,hV,hW,hA⟩ := ha
  obtain ⟨B,hU',hV',hW',hB⟩ := hb
  let f (t : ℝ) := (1-t)*((1-t)*a + t*M A B) + t*((1-t)*M A B + t*b)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨t,ht,hc⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    (show c ∈ Set.Icc _ _ by simpa [f] using And.intro hc hc')
  let C := (1-t) • A + t • B
  have h (K) : M C K = (1-t)*M A K + t*M B K := by
    unfold C
    rw [M_add, M_scale _ _ (sub_nonneg.mpr ht.2), M_scale _ _ ht.1]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [h,hU,hU']; ring
  · rw [h,hV,hV']; ring
  · rw [h,hW,hW']; ring
  · rw [h,M_comm A,M_comm B,h,h,hA,hB,M_comm B A]
    exact hc

theorem dominant (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : 2*p*(q+r) < S p q r) : p < q ∧ p < r := by
  unfold S at h
  constructor
  · by_contra! h'
    linarith only [h,mul_le_mul_of_nonneg_right h' hr,mul_nonneg hp hq]
  · by_contra! h'
    linarith only [h,mul_le_mul_of_nonneg_right h' hq,mul_nonneg hp hr]

theorem attainable (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hl : lower p q r ≤ a) (hu : a ≤ 2*S p q r) : Witness (q+r) (p+r) (p+q) a := by
  have h := hexagon hp hq hr
  rcases le_or_gt (S p q r) a with he | he
  · exact (triangle_center hp hq hr).interpolate h he hu
  have h' := (min_le_iff.mp hl).resolve_left he.not_ge
  rcases min_le_iff.mp h' with hx | hyz
  · obtain ⟨h₁,h₂⟩ := dominant hp hq hr (hx.trans_lt he)
    apply (triangle_x (x := q+r) (z := p+q) (add_nonneg hp hr)
      (by linarith) (by linarith) (by linarith)).interpolate h _ hu
    linarith only [hx]
  rcases min_le_iff.mp hyz with hy | hz
  · obtain ⟨h₁,h₂⟩ := dominant hq hp hr (by
      rw [show S q p r = S p q r by unfold S; ring]
      exact hy.trans_lt he)
    apply (triangle_y (y := p+r) (z := p+q) (add_nonneg hq hr)
      (by linarith) (by linarith) (by linarith)).interpolate h _ hu
    linarith only [hy]
  · obtain ⟨h₁,h₂⟩ := dominant hr hp hq (by
      rw [show S r p q = S p q r by unfold S; ring]
      exact hz.trans_lt he)
    apply (triangle_z (y := p+r) (z := p+q) (add_nonneg hq hr)
      (by linarith) (by linarith) (by linarith)).interpolate h _ hu
    linarith only [hz]

end HeineShephard.Planar.Probes
