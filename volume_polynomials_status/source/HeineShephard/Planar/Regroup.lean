module

public import HeineShephard.Planar.Frame
public import HeineShephard.Planar.Compact

/-! # Regrouping an arbitrary finite polygonal representation into tracks

We order the finite union of all slopes. On the lower chain the slope is
vertical increment divided by horizontal increment. On the upper chain the
denominator is its absolute value. The equality of first variations is
preserved for all test bodies, even when slopes coincide or edges vanish.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory OAI.Paper092
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace HeineShephard.Planar

variable {n k : ℕ} {ι : Type*} [Fintype ι]

def slope (e : Point) := e.2 / |e.1|

theorem sorted_slopes {r : Fin n → ℕ} (e : ∀ i, Fin (r i) → Point) :
    ∃ k : ℕ, ∃ y : Fin (k+1) ↪o ℝ, ∀ i u, ∃ j, y j = slope (e i u) := by
  classical
  let f : (Σ i, Fin (r i)) → ℝ := fun p => slope (e p.1 p.2)
  let S := insert 0 (univ.image f)
  have hs : 0 < S.card := card_pos.mpr ⟨0, mem_insert_self _ _⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  refine ⟨k, S.orderEmbOfFin hk, fun i u => ?_⟩
  have hm : slope (e i u) ∈ S :=
    mem_insert_of_mem (mem_image.mpr ⟨⟨i,u⟩, mem_univ _, rfl⟩)
  exact (show slope (e i u) ∈ Set.range (S.orderEmbOfFin hk) by
    rw [range_orderEmbOfFin]; exact hm)

def grouped (y : Fin (k+1) ↪o ℝ) (e : ι → Point) (σ : ℝ) (j : Fin (k+1)) : ℝ :=
  ∑ u, if y j = slope (e u) then max (σ * (e u).1) 0 else 0

theorem grouped_nonneg (y : Fin (k+1) ↪o ℝ) (e : ι → Point) (σ : ℝ) (j : Fin (k+1)) :
    0 ≤ grouped y e σ j := by
  apply sum_nonneg
  intro u _
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem grouped_sum (y : Fin (k+1) ↪o ℝ) (e : ι → Point) (σ : ℝ)
    (hs : ∀ u, ∃ j, y j = slope (e u)) (f : ℝ → ℝ) :
    (∑ j, grouped y e σ j * f (y j)) = ∑ u, max (σ * (e u).1) 0 * f (slope (e u)) := by
  simp only [grouped, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  obtain ⟨j, hj⟩ := hs u
  rw [Fintype.sum_eq_single j]
  · simp [hj]
  · intro a ha
    have hn : y a ≠ slope (e u) := fun he => ha (y.injective (he.trans hj.symm))
    simp [hn]

theorem grouped_total {P : PlanarBody} (y : Fin (k+1) ↪o ℝ) {e : ι → Point}
    (he : Represents P e) (hs : ∀ u, ∃ j, y j = slope (e u)) :
    (∑ j, grouped y e 1 j) = width P ∧ (∑ j, grouped y e (-1) j) = width P := by
  have h₁ := grouped_sum y e 1 hs (fun _ => 1)
  have h₂ := grouped_sum y e (-1) hs (fun _ => 1)
  simpa only [one_mul, neg_one_mul, mul_one, he.signed_variation.1, he.signed_variation.2.2.1]
    using And.intro h₁ h₂

def edgeSupport (A : PlanarBody) (e : Point) :=
  SupportGeometry.support (A : Set Point) (normal e)

theorem edgeSupport_step (A : PlanarBody) (σ r : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    edgeSupport A (step σ r a) = a * edgeSupport A (σ, r) := by
  have he : step σ r a = a • ((σ, r) : Point) := by ext <;> simp [step, mul_comm]
  unfold edgeSupport
  rw [he, normal_smul, support_smul_functional _ _ ha]

theorem edgeSupport_split (A : PlanarBody) (e : Point) (he : e.1 = 0 → e = 0) :
    edgeSupport A e = max e.1 0 * edgeSupport A (1, slope e) +
      max (-e.1) 0 * edgeSupport A (-1, slope e) := by
  rcases lt_trichotomy 0 e.1 with hp | hz | hn
  · have h : e = step 1 (slope e) e.1 := by
      ext <;> simp [step, slope, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
    rw [max_eq_left hp.le, max_eq_right (neg_nonpos.mpr hp.le), zero_mul, add_zero,
      ← edgeSupport_step _ _ _ hp.le, ← h]
  · obtain rfl := he hz.symm
    simp [edgeSupport]
  · have h : e = step (-1) (slope e) (-e.1) := by
      ext <;> simp [step, slope, abs_of_neg hn, mul_div_cancel₀ _ (neg_pos.mpr hn).ne']
    rw [max_eq_right hn.le, max_eq_left (neg_nonneg.mpr hn.le), zero_mul, zero_add,
      ← edgeSupport_step _ _ _ (neg_nonneg.mpr hn.le), ← h]

theorem represented_boundary (K : Tuple n)
    (hr : ∀ i, ∃ r : ℕ, ∃ e : Fin r → Point, Represents (K i) e) :
    ∃ s t : ℕ, Nonempty (Boundary (mixedMatrix K) s t) := by
  obtain ⟨Q, hQ, r, e, he, hn⟩ := represented_no_vertical K hr
  obtain ⟨k, y, hy⟩ := sorted_slopes e
  let m (i : Fin n) := width (Q i)
  let L : Track m k := ⟨fun u i => grouped y (e i) 1 u, y,
    fun u i => grouped_nonneg _ _ _ _, fun i => (grouped_total y (he i) (hy i)).1, y.monotone⟩
  let U : Track m k := ⟨fun u i => grouped y (e i) (-1) u, y,
    fun u i => grouped_nonneg _ _ _ _, fun i => (grouped_total y (he i) (hy i)).2, y.monotone⟩
  have hrep (i : Fin n) : Represents (Q i) (edgeFamily L U i) := by
    intro A
    rw [he i, Fintype.sum_sum_type]
    change (∑ u, edgeSupport A (e i u)) =
      (∑ u, edgeSupport A (step 1 (y u) (grouped y (e i) 1 u))) +
      ∑ u, edgeSupport A (step (-1) (y u) (grouped y (e i) (-1) u))
    simp_rw [edgeSupport_step A _ _ (grouped_nonneg y (e i) _ _)]
    rw [grouped_sum y (e i) 1 (hy i) (fun r => edgeSupport A (1, r)),
      grouped_sum y (e i) (-1) (hy i) (fun r => edgeSupport A (-1, r)),
      ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    simpa only [one_mul, neg_one_mul] using edgeSupport_split A (e i u) (hn i u)
  rw [← hQ, represented_matrix hrep]
  exact ⟨k, k, ⟨boundary_of_tracks L U (fun i => (hrep i).balance)⟩⟩

theorem Balanced.boundary {e : Code n ι} (he : Balanced e) :
    ∃ s t : ℕ, Nonempty (Boundary (edgeMatrix e) s t) := by
  obtain ⟨K, hK, hM⟩ := he.realize
  rw [← hM]
  apply represented_boundary
  intro i
  refine ⟨Fintype.card ι, fun u => e i ((Fintype.equivFin ι).symm u), ?_⟩
  intro A
  exact (hK i A).trans ((Fintype.equivFin ι).symm.sum_comp
    (fun u => edgeSupport A (e i u))).symm

theorem boundary_of_window {B : Mat n} {C : ℝ} (h : B ∈ window n C) :
    ∃ s t : ℕ, Nonempty (Boundary B s t) := by
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp h
  obtain ⟨t, e, ⟨_, he⟩, rfl⟩ := Set.mem_iUnion.mp hs
  exact Balanced.boundary he

end HeineShephard.Planar
