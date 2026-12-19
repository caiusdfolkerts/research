module

public import HeineShephard.Planar.SliceBounds

/-! # Explicit sequences on the cubic and lifted slices -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped Pointwise Topology
namespace HeineShephard.Interaction

open PlanarMixedForm PlanarExtrusion PlanarCorner

def feasible (k : ℕ) (R u b c : ℝ) : Prop :=
  1 < R ∧ R ≤ u ∧ 0 < b ∧ 0 < c ∧ coefficients k R u b c ∈ VolumeLocus 3 (3+k)

def Cluster (k : ℕ) (e f w : ℝ) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∃ R u b c : ℝ, M < R ∧ feasible k R u b c ∧
    |b - (1 - e/2)| < ε ∧ |c - (1 - f/2)| < ε ∧ |u - R - w| < ε

variable {e f E R : ℝ}

def normScale (E R : ℝ) := 1 - 2*E/(R+1)

theorem normScale_pos (hE : E ≤ 1) (hR : 1 < R) : 0 < normScale E R := by
  rw [normScale,sub_pos,div_lt_iff₀ (by linarith : 0 < R+1)]
  linarith

theorem normScale_tendsto (E : ℝ) : Tendsto (normScale E) atTop (𝓝 1) := by
  have hh : Tendsto (fun R : ℝ => 2*E/(R+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun x : ℝ => le_add_of_nonneg_right zero_le_one) tendsto_id)
  simpa only [sub_zero] using! (tendsto_const_nhds (x := (1:ℝ))).sub hh

theorem excess_tendsto (E : ℝ) (hE : E ≤ 1) :
    Tendsto (fun R => (R-E)/normScale E R - R) atTop (𝓝 E) := by
  have hh : Tendsto (fun R : ℝ => 2*E/(R+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun x : ℝ => le_add_of_nonneg_right zero_le_one) tendsto_id)
  have ht := ((tendsto_const_nhds (x := E)).sub hh).div (normScale_tendsto E) one_ne_zero
  apply (show Tendsto (fun R : ℝ => (E - 2*E/(R+1))/normScale E R) atTop (𝓝 E) by
    simpa using! ht).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
  have hT := normScale_pos hE hR
  have h1 : 0 < R+1 := by linarith
  apply (div_eq_iff hT.ne').mpr
  rw [sub_mul,div_mul_cancel₀ _ hT.ne']
  unfold normScale
  field_simp
  ring

theorem BodyRegion.feasible (k : ℕ) (h : BodyRegion e f (2*E))
    (he : e < 2) (hf : f < 2) (hR : 1 < R) :
    feasible k R ((R-E)/normScale E R) ((1-e/2)/normScale E R) ((1-f/2)/normScale E R) := by
  have he0 : 0 ≤ E := by linarith only [h.range.1]
  have he1 : E ≤ 1 := by linarith only [h.range.2]
  have hT := normScale_pos he1 hR
  have hR' : 0 < R+1 := by linarith
  refine ⟨hR, ?_, div_pos (by linarith) hT, div_pos (by linarith) hT, lift k ?_⟩
  · rw [le_div_iff₀ hT,normScale]
    field_simp
    linarith only [mul_nonneg he0 (sub_nonneg.mpr hR.le)]
  obtain ⟨B,C,Q,hB,hC,hQ,hb,hc,hq⟩ := h
  have hqa : 1 - volume.real (Q : Set Plane) = E := by unfold energy at hq; linarith
  let A := optimizerBody Q R 1
  obtain ⟨hw,hh⟩ := optimizerBody_widths Q hQ.1 hQ.2.1 zero_le_one le_rfl hR.le
  have ha := optimizerBody_area Q hQ.1 hQ.2.1 zero_le_one le_rfl hR.le
  rw [hqa,one_pow,one_mul] at ha
  have ha' : volume.real (A : Set Plane) = (R-E)/normScale E R * normScale E R :=
    ha.trans (div_mul_cancel₀ _ hT.ne').symm
  have hs : 6 * PlanarInteraction.triple A B C = (R+1)*normScale E R := by
    rw [hQ.2.2,show A = optimizerBody Q R 1 from rfl,
      optimizerBody_mixedArea Q hQ.1 hQ.2.1 zero_le_one le_rfl hR.le,hqa,normScale]
    field_simp
    ring
  let D : NormalizedPlanarData R ((R-E)/normScale E R) ((1-e/2)/normScale E R)
      ((1-f/2)/normScale E R) := ⟨A,B,C,normScale E R,hT,hw,hh,ha'.ge,hB.1,hB.2,hC.1,hC.2,
        by rw [div_mul_cancel₀ _ hT.ne']; unfold energy at hb; linarith only [hb],
        by rw [div_mul_cancel₀ _ hT.ne']; unfold energy at hc; linarith only [hc],hs⟩
  exact normalized_mem_volumeLocus D ha'

theorem BodyRegion.cluster (k : ℕ) (h : BodyRegion e f (2*E)) (he : e < 2) (hf : f < 2) :
    Cluster k e f E := by
  intro M ε hε
  have he1 : E ≤ 1 := by linarith only [h.range.2]
  have ht (a : ℝ) : Tendsto (fun R => a/normScale E R) atTop (𝓝 a) := by
    simpa only [div_one] using!
      (tendsto_const_nhds (x := a)).div (normScale_tendsto E) one_ne_zero
  obtain ⟨R,hR,hM,hb,hc,hu⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((eventually_gt_atTop M).and (((Metric.tendsto_nhds.mp (ht (1-e/2))) ε hε).and
      (((Metric.tendsto_nhds.mp (ht (1-f/2))) ε hε).and
        ((Metric.tendsto_nhds.mp (excess_tendsto E he1)) ε hε))))).exists
  simp only [Real.dist_eq] at hb hc hu
  exact ⟨R,_,_,_,hM,h.feasible k he hf hR,hb,hc,hu⟩

end HeineShephard.Interaction
