module

public import HeineShephard.Arithmetic.EdgeEnergy
public import HeineShephard.Arithmetic.Rounding
public import VolumePolynomials.PlanarApproximation

/-! The finite-law lower bound extends to every unit-height planar
convex body, including those of area zero. -/

@[expose] public section
noncomputable section
open VolumePolynomials MeasureTheory Filter
open VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner
open VolumePolynomials.PolytopeGeometry VolumePolynomials.PlanarInteraction
open scoped Topology

namespace HeineShephard.Arithmetic.Shear

def cost (l : ℝ) (K : K2) : ℝ := mixed K - Arithmetic.area K + l * Arithmetic.area K

variable {n : ℕ} {l : ℝ} {u : Vertices} {K : K2}

theorem Optimal.polygon_bound (ho : Optimal n l u) (hl : 0 < l)
    (hp : IsFiniteHull (K : Set P2)) (hh : ht K = 1) (ha : 0 < Arithmetic.area K) :
    score n l u ≤ cost l K := by
  obtain ⟨m,e,h⟩ := exists_representation K hp ha
  have hh' : height K = 1 := (ht_volume _).trans hh
  obtain ⟨hu,hd⟩ := edge_laws h hh'
  obtain ⟨h₁,h₂⟩ := edges_formula h hh'
  have hf : 0 ≤ ∑ i, flat (e i) := Finset.sum_nonneg (fun _ _ => flat_nonneg _)
  unfold cost
  linarith only [h₂,congrArg (l * ·) h₁,mul_nonneg hl.le hf,
    ho.law_bound hu (slope ∘ e),ho.law_bound hd (slope ∘ e)]

theorem area_continuous : Continuous Arithmetic.area := continuous_convexBody_realMeasure volume

theorem mixed_continuous : Continuous mixed :=
  Continuous.comp' (f := fun K : K2 => (K,mapBody R K))
    (g := fun p : K2 × K2 => PlanarMixedForm.mixedArea volume p.1 p.2)
    continuous_mixedArea_pair (continuous_id.prodMk (continuous_mapBody R))

theorem cost_continuous (l : ℝ) : Continuous (cost l) :=
  (mixed_continuous.sub area_continuous).add (continuous_const.mul area_continuous)

theorem Optimal.positive_bound (ho : Optimal n l u) (hl : 0 < l)
    (hh : ht K = 1) (ha : 0 < Arithmetic.area K) : score n l u ≤ cost l K := by
  by_contra! hc
  have ha' : ∀ᶠ P in 𝓝 K, 0 < Arithmetic.area P :=
    area_continuous.continuousAt.eventually (Ioi_mem_nhds ha)
  have hc' : ∀ᶠ P in 𝓝 K, cost l P < score n l u :=
    (cost_continuous l).continuousAt.eventually (Iio_mem_nhds hc)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (ha'.and hc')
  obtain ⟨P,hP,-,-,he,hd⟩ := exists_inscribed_polygon_preserving_axes K hε
  have hht : ht P = 1 := (ht_volume _).symm.trans (he.trans ((ht_volume _).trans hh))
  exact (ho.polygon_bound hl hP hht (hsub hd).1).not_gt (hsub hd).2

theorem polar_horizontal (K : K2) : polar K (bar (1,0)) = ht K := by
  rw [polar_bar,ht]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp

theorem widen {x : ℝ} (hx : 0 < x) (hh : ht K = 1) :
    ht (K + x • bar (1,0)) = 1 ∧ Arithmetic.area (K + x • bar (1,0)) = Arithmetic.area K + x ∧
      mixed (K + x • bar (1,0)) = mixed K + x := by
  have hs : ht (shear K) = 1 := by simp [shear,R,ht_tilt,hh]
  have hr : shear (K + x • bar (1,0)) = shear K + x • bar (1,0) := by
    simp [shear,mapBody_add,mapBody_smul,bar_map]
  refine ⟨?_,?_,?_⟩
  · rw [ht,breadth_add,breadth_smul _ _ hx.le,breadth_bar,yAxis_apply]
    simpa [ht] using hh
  · rw [area_plus,area_scale _ hx.le,area_bar,polar_smul_right _ _ hx.le,polar_horizontal,hh]
    ring
  · have h := polar_eq (K + x • bar (1,0))
    rw [hr,polar_add_left,polar_add_right,polar_add_right,
      polar_eq,polar_smul_right _ _ hx.le,polar_horizontal,hh,
      polar_self,area_scale _ hx.le,area_bar,
      polar_comm (x • bar (1,0)),polar_smul_right _ _ hx.le,polar_horizontal,hs] at h
    linarith

theorem Optimal.body_bound (ho : Optimal n l u) (hl : 0 < l) (hh : ht K = 1) :
    score n l u ≤ cost l K := by
  by_contra! h
  let x := (score n l u - cost l K) / l / 2
  have hx : 0 < x := half_pos (div_pos (sub_pos.mpr h) hl)
  obtain ⟨hht,ha,hm⟩ := widen hx hh
  have hp := ho.positive_bound hl hht (by rw [ha]; linarith [area_nonneg K])
  have he : l * x = (score n l u - cost l K) / 2 := by
    unfold x
    field_simp
  unfold cost at hp he h
  rw [ha,hm] at hp
  linarith

def g (l : ℝ) : ℝ := sInf (cost l '' {K | ht K = 1})

theorem Optimal.value (ho : Optimal n l u) (hl : 0 < l) :
    g l = score n l u := by
  obtain ⟨K,hk,ha,hm⟩ := ho.toPath.zonogon
  have he : cost l K = score n l u := by rw [cost,score,ha,hm]; ring
  apply IsLeast.csInf_eq
  exact ⟨⟨K,hk,he⟩,by rintro _ ⟨P,hP,rfl⟩; exact ho.body_bound hl hP⟩

end HeineShephard.Arithmetic.Shear
