module

public import HeineShephard.Planar.Cone

/-! # A support change forces an intervening edge

In a finite hull, start at a vertex maximizing one of the two covectors,
breaking ties with the second. Increase the coefficient of the second
until the first tie with another vertex. This produces a genuine exposed
edge, hence a represented direction in the open sector.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Plucker

variable {ι : Type} [Fintype ι] {e : ι → Point} {A : PlanarBody} {u v : Point}

def Common (A : PlanarBody) (u v : Point) : Prop :=
  ∃ p ∈ A, Hits A p u ∧ Hits A p v

theorem Common.scale {a : ℝ} (A : PlanarBody) (u : Point) (ha : 0 ≤ a) :
    Common A u (a • u) := by
  obtain ⟨p, hp, h⟩ := hit A u
  refine ⟨p,hp,h,?_⟩
  unfold Hits at *
  rw [normal_smul, edgeSupport_smul _ _ ha, smul_apply, smul_eq_mul, h]

theorem hull_le {S : Finset Point} (hS : (A : Set Point) = convexHull ℝ (S : Set Point))
    {a : ℝ} (h : ∀ x ∈ S, normal u x ≤ a) : ∀ x ∈ A, normal u x ≤ a := by
  have hc : Convex ℝ {y : Point | normal u y ≤ a} :=
    (convex_Iic a).linear_preimage (normal u).toLinearMap
  exact fun _ hx => convexHull_min (s := (S : Set Point)) (fun x hx => h x hx) hc (hS ▸ hx)

theorem switch_vertex (hA : Represents A e) (h : ¬ Common A u v) :
    ∃ r : ℝ, 0 < r ∧ ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧
      ∀ x ∈ A, normal (u + r • v) x ≤ normal (u + r • v) p ∧
        normal (u + r • v) x ≤ normal (u + r • v) q := by
  classical
  obtain ⟨T, ht, ht'⟩ := finiteHull_of_representation hA
  let S := ht.toFinset
  have hS : (A : Set Point) = convexHull ℝ (S : Set Point) := by simpa [S] using ht'
  have hsub : ∀ x ∈ S, x ∈ A := by
    intro x hx
    change x ∈ (A : Set Point)
    rw [hS]
    exact subset_convexHull ℝ _ hx
  have hne : S.Nonempty := by
    by_contra! h0
    have he := A.nonempty
    rw [hS] at he
    simp [h0] at he
  obtain ⟨p₀, hp₀, hmax⟩ := S.exists_max_image (normal u) hne
  let U := S.filter fun x => normal u x = normal u p₀
  obtain ⟨p, hp, hp'⟩ := U.exists_max_image (normal v)
    ⟨p₀, mem_filter.mpr ⟨hp₀, rfl⟩⟩
  obtain ⟨hpS, hpu⟩ := mem_filter.mp hp
  have hu (x) (hx : x ∈ S) : normal u x ≤ normal u p := (hmax x hx).trans_eq hpu.symm
  let V := S.filter fun x => normal v p < normal v x
  have hv : V.Nonempty := by
    by_contra h0
    apply h
    refine ⟨p, hsub p hpS, (hits_iff (hsub p hpS)).mpr (hull_le hS hu),
      (hits_iff (hsub p hpS)).mpr (hull_le hS ?_)⟩
    exact fun x hx => le_of_not_gt fun hx' => h0 ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩
  let ratio (x : Point) := (normal u p - normal u x) / (normal v x - normal v p)
  obtain ⟨q, hq, hmin⟩ := V.exists_min_image ratio hv
  obtain ⟨hqS, hqv⟩ := mem_filter.mp hq
  have hqu := (hu q hqS).lt_of_ne fun he =>
    hqv.not_ge (hp' q (mem_filter.mpr ⟨hqS, he.trans hpu⟩))
  let r := ratio q
  have hr : 0 < r := div_pos (sub_pos.mpr hqu) (sub_pos.mpr hqv)
  have he (x : Point) :
      normal (u + r • v) x = normal u x + r * normal v x := by
    simpa using normal_combo 1 r u v x
  have heq : normal (u + r • v) p = normal (u + r • v) q := by
    rw [he, he]
    have hx : r * (normal v q - normal v p) = normal u p - normal u q :=
      div_mul_cancel₀ _ (sub_pos.mpr hqv).ne'
    linarith
  have hm (x) (hx : x ∈ S) : normal (u + r • v) x ≤ normal (u + r • v) p := by
    rw [he, he]
    rcases le_or_gt (normal v x) (normal v p) with ht | ht
    · exact add_le_add (hu x hx) (mul_le_mul_of_nonneg_left ht hr.le)
    have hl : r ≤ ratio x := hmin x (mem_filter.mpr ⟨hx, ht⟩)
    have hh := (le_div_iff₀ (sub_pos.mpr ht)).mp hl
    linarith
  exact ⟨r, hr, p, hsub _ hpS, q, hsub _ hqS, fun he => hqv.ne (congrArg (normal v) he),
    fun x hx => ⟨hull_le hS hm x hx, (hull_le hS hm x hx).trans_eq heq⟩⟩

theorem sector_edge (hA : Represents A e) (hd : determinant u v ≠ 0)
    (h : ¬ Common A u v) : ∃ i, Sector u v (e i) := by
  obtain ⟨r,hr,p,hp,q,hq,hne,hm⟩ := switch_vertex hA h
  have hs : Sector u v (u + r • v) := ⟨1,r,one_pos,hr,by rw [one_smul]⟩
  obtain ⟨i,hi⟩ := represented_direction hA (hs.nonzero hd) hp hq hne hm
  exact ⟨i, hs.scale hi⟩

theorem support_linear (hA : Represents A e) (hd : determinant u v ≠ 0)
    (h : ∀ i, ¬ Sector u v (e i)) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    edgeSupport A (r • u + s • v) = r * edgeSupport A u + s * edgeSupport A v := by
  have hc : Common A u v := by
    by_contra hn
    obtain ⟨i, hi⟩ := sector_edge hA hd hn
    exact h i hi
  obtain ⟨p,hp,hu,hv⟩ := hc
  exact support_combo_eq hp hu hv hr hs

end HeineShephard.Planar.Plucker
