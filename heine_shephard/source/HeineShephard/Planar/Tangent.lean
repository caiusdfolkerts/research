module

public import HeineShephard.Planar.SignedSlope
public import HeineShephard.Planar.Width
public import HeineShephard.Planar.BodyEnergy
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! First variation and finite measures on the Euclidean unit tangent circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

/-- Unit *oriented* tangent directions. -/
abbrev Dir := {v : Plane // v.1 ^ 2 + v.2 ^ 2 = 1}

instance : CompactSpace Dir := by
  change CompactSpace ↥{v : Plane | v.1 ^ 2 + v.2 ^ 2 = 1}
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_Icc (a := ((-1,-1) : Plane)) (b := (1,1))).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  rintro ⟨x,y⟩ (h : x ^ 2 + y ^ 2 = 1)
  exact ⟨⟨show -1 ≤ x by nlinarith [sq_nonneg (x+1), sq_nonneg y],
      show -1 ≤ y by nlinarith [sq_nonneg (y+1), sq_nonneg x]⟩,
    ⟨show x ≤ 1 by nlinarith [sq_nonneg (x-1), sq_nonneg y],
      show y ≤ 1 by nlinarith [sq_nonneg (y-1), sq_nonneg x]⟩⟩

def length (v : Plane) := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

theorem length_nonneg (v : Plane) : 0 ≤ length v := Real.sqrt_nonneg _

theorem length_eq_zero (v : Plane) : length v = 0 ↔ v = 0 := by
  rw [length, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  · rintro rfl
    simp

theorem length_le (v : Plane) : length v ≤ |v.1| + |v.2| := by
  rw [length, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_abs v.1, sq_abs v.2, mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)]⟩

def unit (v : Plane) : Dir := by
  by_cases hv : length v = 0
  · exact ⟨(1,0),by simp⟩
  · refine ⟨(length v)⁻¹ • v,?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add, inv_pow]
    have hl : length v ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [← hl, inv_mul_cancel₀ (pow_ne_zero 2 hv)]

theorem smul_unit (v : Plane) : length v • (unit v : Plane) = v := by
  by_cases hv : length v = 0
  · rw [hv,zero_smul,(length_eq_zero v).mp hv]
  · unfold unit
    simp [hv, smul_smul]

def tangentMeasure {ι : Type} [Fintype ι] (e : ι → Plane) : FiniteMeasure Dir :=
  ⟨∑ k, ENNReal.ofReal (length (e k)) • Measure.dirac (unit (e k)), by
    let (i : ι) : IsFiniteMeasure (ENNReal.ofReal (length (e i)) •
        Measure.dirac (unit (e i))) := ⟨by simp⟩
    infer_instance⟩

theorem integral_tangentMeasure {ι : Type} [Fintype ι] (e : ι → Plane) (f : Dir → ℝ) :
    (∫ v, f v ∂(tangentMeasure e : Measure Dir)) = ∑ k, length (e k) * f (unit (e k)) := by
  simp only [tangentMeasure, FiniteMeasure.toMeasure_mk]
  rw [integral_finsetSum_measure (fun k _ =>
    (integrable_dirac (f := f) (a := unit (e k)) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (length_nonneg _), integral_dirac,
    smul_eq_mul]

theorem continuous_edgeSupport (A : Shape) : Continuous (edgeSupport A) := by
  obtain ⟨q,_,hq⟩ := A.isCompact.exists_isMaxOn A.nonempty
    (f := fun p : Plane => |p.1| + |p.2|) (by fun_prop)
  let C := |q.1| + |q.2|
  have bound (u v : Plane) : edgeSupport A u - edgeSupport A v ≤ C * dist u v := by
    obtain ⟨p,hp,hu⟩ := Plucker.hit A u
    have hd₁ : |u.1-v.1| ≤ dist u v := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
    have hd₂ : |u.2-v.2| ≤ dist u v := by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_right _ _
    rw [← show normal u p = edgeSupport A u from hu]
    apply le_trans (sub_le_sub_left (Plucker.normal_le hp v) _)
    calc
      _ = p.1 * (u.2-v.2) + p.2 * (v.1-u.1) := by simp only [normal_apply]; ring
      _ ≤ |p.1| * dist u v + |p.2| * dist u v := by
        exact add_le_add ((le_abs_self _).trans (by rw [abs_mul]; gcongr))
          ((le_abs_self _).trans (by rw [abs_mul,abs_sub_comm]; gcongr))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (hq hp) dist_nonneg
  suffices LipschitzWith (NNReal.mk C (by unfold C; positivity)) (edgeSupport A) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bound u v, (bound v u).trans_eq (by rw [dist_comm]; rfl)⟩

/-- The oriented tangent-length measure is tested by all continuous support functions. -/
def Tangent (K : Shape) (τ : FiniteMeasure Dir) : Prop :=
  ∀ A : Shape, 2 * mixedArea volume A K = ∫ v, edgeSupport A v.val ∂(τ : Measure Dir)

theorem polygon_tangent {ι : Type} [Fintype ι] {e : ι → Plane} {K : Shape}
    (he : Represents K e) : Tangent K (tangentMeasure e) := by
  intro A
  rw [integral_tangentMeasure, he]
  simp only [← Plucker.edgeSupport_smul _ _ (length_nonneg _), smul_unit]
  rfl

theorem mass_bound {ι : Type} [Fintype ι] {e : ι → Plane} {K : Shape}
    (he : Represents K e) :
    ((tangentMeasure e).mass : ℝ) ≤ 2 * width K + 2 * height K := by
  have hm := integral_tangentMeasure e (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one] at hm
  change (tangentMeasure e : Measure Dir).real univ ≤ _
  rw [hm, ← he.total_variation.1, ← he.total_variation.2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => length_le _

end HeineShephard.Interaction
