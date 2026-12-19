module

public import HeineShephard.Planar.Geometry

/-! # Orientation-preserving changes of coordinates

The determinant factor in the mixed areas equals the factor transforming
the rotated edge covectors. A common determinant-one shear therefore
removes vertical edges from any finite tuple without changing the target.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace HeineShephard.Planar

variable {n : ℕ} {ι : Type*} [Fintype ι]

def frame (v w : Point) : Point →L[ℝ] Point := (frameMap v w).toContinuousLinearMap

theorem frame_apply (v w x : Point) : frame v w x = x.1 • v + x.2 • w := rfl

theorem frame_det (v w : Point) :
    LinearMap.det (frame v w).toLinearMap = determinant v w := frameMap_det v w

theorem normal_frame (v w e x : Point) :
    normal (frame v w e) (frame v w x) = determinant v w * normal e x := by
  simp only [normal_apply, frame_apply, determinant, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem represents_frame {P : PlanarBody} {e : ι → Point} (hP : Represents P e)
    (v w : Point) (h : 0 < determinant v w) :
    Represents (mapBody (frame v w) P) (fun u => frame v w (e u)) := by
  let F := frame v w
  let L := (F.toLinearMap.equivOfDetNeZero ((frame_det v w).trans_ne h.ne')).toContinuousLinearEquiv
  let G := L.symm.toContinuousLinearMap
  have hFG (x : Point) : F (G x) = x := L.apply_symm_apply x
  have hinv (A : PlanarBody) : mapBody F (mapBody G A) = A := by
    apply ConvexBody.ext
    simp only [coe_mapBody, Set.image_image, hFG]
    exact Set.image_id _
  have hn (x : Point) : determinant v w • (normal x).comp G = normal (F x) := by
    apply ContinuousLinearMap.ext
    intro y
    change determinant v w * normal x (G y) = normal (F x) y
    exact (normal_frame v w x (G y)).symm.trans (congrArg (normal (F x)) (hFG y))
  intro A
  have hm := mixedArea_mapBody F (mapBody G A) P
  rw [hinv, show LinearMap.det F.toLinearMap = determinant v w from frame_det v w, abs_of_pos h] at hm
  rw [hm, mul_left_comm, hP, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [support_mapBody, ← support_smul_functional _ _ h.le, hn]

theorem generic_shear {r : Fin n → ℕ} (e : ∀ i, Fin (r i) → Point) :
    ∃ a : ℝ, ∀ i u, (frame (1,0) (a,1) (e i u)).1 = 0 →
      frame (1,0) (a,1) (e i u) = 0 := by
  let bad : (Σ i, Fin (r i)) → ℝ := fun p => -(e p.1 p.2).1 / (e p.1 p.2).2
  obtain ⟨a, ha⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨a, fun i u hx => ?_⟩
  apply Prod.ext hx
  simp only [frame_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one] at hx
  simp only [frame_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add,
    Prod.snd_zero]
  by_contra hy
  apply ha
  refine ⟨⟨i, u⟩, ?_⟩
  apply (div_eq_iff hy).mpr
  linarith

/-- Pass from arbitrary finite edge representations to representations with
no nonzero vertical vector. The index lengths may vary across bodies. -/
theorem represented_no_vertical (K : Tuple n)
    (hr : ∀ i, ∃ r : ℕ, ∃ e : Fin r → Point, Represents (K i) e) :
    ∃ Q : Tuple n, mixedMatrix Q = mixedMatrix K ∧
      ∃ r : Fin n → ℕ, ∃ e : ∀ i, Fin (r i) → Point, (∀ i, Represents (Q i) (e i)) ∧
        ∀ i u, (e i u).1 = 0 → e i u = 0 := by
  choose r e he using hr
  obtain ⟨a, ha⟩ := generic_shear e
  have hd : determinant (1,0) (a,1) = 1 := by simp [determinant]
  let L := frame (1,0) (a,1)
  refine ⟨fun i => mapBody L (K i), ?_, r, fun i u => L (e i u), fun i =>
    represents_frame (he i) _ _ (by rw [hd]; exact one_pos), ha⟩
  ext i j
  simp only [mixedMatrix_apply, mixedArea_mapBody, L, frame_det, hd, abs_one, one_mul]

end HeineShephard.Planar
