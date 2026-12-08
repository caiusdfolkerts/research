module

public import nonsemialgebraic_volume_polynomials.proof_part_03

set_option Elab.async false

/- BEGIN SOURCE: VolumePolynomials/SimplexCone.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# The actual cone realizing the lifted slice

The cone is the image of a compact planar body times a coordinate simplex
under the explicit map `(a,y) ↦ (ρ(y) • a,y)`. Its convexity, exact fibers,
and finite convex-hull description are proved, including the zero-height
faces. These are geometric assertions about subsets, not assumed data in
a realization structure.
-/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.SimplexCone

open SimplexCoordinates ConvexFibers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coneSet (A : ConvexBody E) (k : ℕ) : Set (E × Space k) :=
  (fun p : E × Space k => (coneHeight p.2 • p.1, p.2)) ''
    ((A : Set E) ×ˢ simplex k)

theorem coneSet_compact (A : ConvexBody E) (k : ℕ) : IsCompact (coneSet A k) :=
  (A.isCompact.prod (simplex_compact k)).image
    (((continuous_coneHeight k).comp continuous_snd).smul continuous_fst |>.prodMk continuous_snd)

theorem coneSet_nonempty (A : ConvexBody E) (k : ℕ) : (coneSet A k).Nonempty :=
  (A.nonempty.prod ⟨0, zero_mem_simplex k⟩).image _

theorem coneSet_convex (A : ConvexBody E) (k : ℕ) : Convex ℝ (coneSet A k) := by
  first
  | rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩ _ ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩ a b ha hb hab
    let z : Space k := a • u + b • v
    let r : ℝ := coneHeight z
    have hz : z ∈ simplex k := simplex_convex k hu hv ha hb hab
    have hru : 0 ≤ coneHeight u := coneHeight_nonnegative hu
    have hrv : 0 ≤ coneHeight v := coneHeight_nonnegative hv
    have hr : 0 ≤ r := coneHeight_nonnegative hz
    have hre : r = a * coneHeight u + b * coneHeight v := coneHeight_affine u v hab
    by_cases hr0 : r = 0
    · have hu0 : a * coneHeight u = 0 := by nlinarith
      have hv0 : b * coneHeight v = 0 := by nlinarith
      obtain ⟨q, hq⟩ := A.nonempty
      refine ⟨(q, z), ⟨hq, hz⟩, Prod.ext ?_ rfl⟩
      change r • q = a • (coneHeight u • x) + b • (coneHeight v • y)
      simp only [hr0, zero_smul, smul_smul, hu0, hv0, add_zero]
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      let c : ℝ := a * coneHeight u / r
      let d : ℝ := b * coneHeight v / r
      have hc : 0 ≤ c := div_nonneg (mul_nonneg ha hru) hr
      have hd : 0 ≤ d := div_nonneg (mul_nonneg hb hrv) hr
      have hcd : c + d = 1 := by
        first
        | dsimp only [c, d]
          rw [← add_div, ← hre, div_self hr0]
      have hrc : r * c = a * coneHeight u := by dsimp [c]; field_simp
      have hrd : r * d = b * coneHeight v := by dsimp [d]; field_simp
      refine ⟨(c • x + d • y, z), ⟨A.convex hx hy hc hd hcd, hz⟩, Prod.ext ?_ rfl⟩
      change r • (c • x + d • y) = a • (coneHeight u • x) + b • (coneHeight v • y)
      simp only [smul_add, smul_smul, hrc, hrd]

def coneBody (A : ConvexBody E) (k : ℕ) : ConvexBody (E × Space k) :=
  ⟨coneSet A k, coneSet_convex A k, coneSet_compact A k, coneSet_nonempty A k⟩

theorem cone_projection (A : ConvexBody E) (k : ℕ) :
    projection (coneBody A k) = simplex k := by
  first
  | ext y
    constructor
    · rintro ⟨_, ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩, rfl⟩
      exact hz
    · intro hy
      obtain ⟨a, ha⟩ := A.nonempty
      exact ⟨(coneHeight y • a, y), ⟨(a, y), ⟨ha, hy⟩, rfl⟩, rfl⟩

theorem cone_fiber (A : ConvexBody E) (k : ℕ) {y : Space k} (hy : y ∈ simplex k) :
    fiberSet (coneBody A k) y = coneHeight y • (A : Set E) := by
  first
  | ext x
    constructor
    · rintro ⟨⟨a, z⟩, ⟨ha, hz⟩, heq⟩
      have hzy : z = y := congrArg Prod.snd heq
      subst z
      exact ⟨a, ha, congrArg Prod.fst heq⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(a, y), ⟨ha, hy⟩, rfl⟩

theorem cone_fiberBody (A : ConvexBody E) (k : ℕ) {y : Space k}
    (hy : y ∈ simplex k) :
    fiberBody (coneBody A k) y = coneHeight y • A := by
  first
  | apply ConvexBody.ext
    rw [coe_fiberBody _ (by rwa [cone_projection]), cone_fiber A k hy]
    rfl

def baseMap (k : ℕ) : E →L[ℝ] E × Space k :=
  (k + 1 : ℝ) • ContinuousLinearMap.inl ℝ E (Space k)

def apex (k : ℕ) (i : Fin k) : E × Space k := (0, Pi.single i 1)

theorem base_mem_cone (A : ConvexBody E) (k : ℕ) {a : E} (ha : a ∈ A) :
    baseMap k a ∈ coneSet A k := by
  first
  | refine ⟨(a, 0), ⟨ha, zero_mem_simplex k⟩, ?_⟩
    simp [baseMap, coneHeight, height]

theorem apex_mem_cone (A : ConvexBody E) (k : ℕ) (i : Fin k) :
    apex (E := E) k i ∈ coneSet A k := by
  first
  | obtain ⟨a, ha⟩ := A.nonempty
    refine ⟨(a, Pi.single i 1), ⟨ha, coordinate_mem_simplex i⟩, ?_⟩
    simp [apex, coneHeight, height]

/-- The convex-hull description in (6.5), with every base point retained. -/
theorem cone_eq_convexHull (A : ConvexBody E) (k : ℕ) :
    coneSet A k = convexHull ℝ
      ((baseMap k '' (A : Set E)) ∪ range (apex (E := E) k)) := by
  first
  | apply le_antisymm
    · rintro _ ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩
      let w : Fin (k + 1) → ℝ := Fin.cons (height y) y
      let v : Fin (k + 1) → E × Space k := Fin.cons (baseMap k a) (apex k)
      apply mem_convexHull_of_exists_fintype w v
      · intro i
        cases i using Fin.cases with
        | zero => exact height_nonnegative hy
        | succ i => exact hy.1 i
      · simp [w, Fin.sum_univ_succ, height]
      · intro i
        cases i using Fin.cases with
        | zero => exact Or.inl ⟨a, ha, rfl⟩
        | succ i => exact Or.inr (mem_range_self i)
      · apply Prod.ext
        · simp [w, v, baseMap, apex, Fin.sum_univ_succ, coneHeight, smul_smul, mul_comm,
            Prod.fst_sum]
        · ext j
          simp [w, v, baseMap, apex, Fin.sum_univ_succ, Finset.sum_apply, Pi.single_apply,
            Prod.snd_sum]
    · apply convexHull_min _ (coneSet_convex A k)
      rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
      · exact base_mem_cone A k ha
      · exact apex_mem_cone A k i

/-- A finite generating set for the planar body gives a finite generating
set for the lifted cone. This proves the polytope assertion in the converse. -/
theorem cone_finiteHull (A : ConvexBody E) (k : ℕ)
    (hA : PolytopeGeometry.IsFiniteHull (A : Set E)) :
    PolytopeGeometry.IsFiniteHull (coneSet A k) := by
  first
  | obtain ⟨S, hS, hA⟩ := hA
    refine ⟨baseMap k '' S ∪ range (apex (E := E) k),
      (hS.image _).union (Set.finite_range _), ?_⟩
    rw [cone_eq_convexHull, hA]
    have himage : baseMap k '' convexHull ℝ S = convexHull ℝ (baseMap k '' S) := by
      simpa only [ContinuousLinearMap.coe_coe] using
        (baseMap (E := E) k).toLinearMap.image_convexHull S
    rw [himage, convexHull_convexHull_union_left]

end VolumePolynomials.SimplexCone
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/SimplexCone.lean -/

/- BEGIN SOURCE: VolumePolynomials/HigherLiftConverse.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# The converse in the higher-dimensional lifting proposition

An arbitrary realization of the cubic slice is lifted by the actual cone
over a simplex. Fubini and its proved first two height moments produce
exactly `X₁^k P_{cₖ α,s,z}`. A positive Haar factor accounts for the chosen
coordinate equivalence and is removed by a common dilation.
-/

open Set MeasureTheory MvPolynomial
open scoped Pointwise BigOperators

namespace VolumePolynomials.HigherLift

open SimplexCoordinates SimplexCone ConvexFibers FiberVolume

def rawTuple (k : ℕ) (K : Fin 3 → Body 3) :
    Fin 3 → ConvexBody (Space 3 × Space k) :=
  ![coneBody (K 0) k, embedBody (K 1), embedBody (K 2)]

theorem raw_sum (k : ℕ) (K : Fin 3 → Body 3) (t : Fin 3 → ℝ) :
    (∑ i, t i • rawTuple k K i) =
      t 0 • coneBody (K 0) k + embedBody (t 1 • K 1 + t 2 • K 2) := by
  first
  | simp only [rawTuple, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      embedBody, mapBody_add, mapBody_smul, add_assoc]

theorem integrated_cubic {α s z : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (CubicSlice.coefficients α s z))
    (k : ℕ) (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∫ y in simplex k, bodyVolume
      ((t 0 * coneHeight y) • K 0 + t 1 • K 1 + t 2 • K 2)) =
      volume.real (simplex k) * CubicSlice.value (correction k * α) s z t := by
  first
  | let a₂ : ℝ := 3 * α * t 0 ^ 2 * t 1 + 3 * α * t 0 ^ 2 * t 2
    let a₁ : ℝ := 3 * t 0 * t 1 ^ 2 + 3 * s * t 0 * t 2 ^ 2 +
      6 * z * t 0 * t 1 * t 2
    let a₀ : ℝ := 3 * t 1 ^ 2 * t 2 + 3 * t 1 * t 2 ^ 2
    have heval (y : Space k) (hy : y ∈ simplex k) :
        bodyVolume ((t 0 * coneHeight y) • K 0 + t 1 • K 1 + t 2 • K 2) =
          a₂ * coneHeight y ^ 2 + a₁ * coneHeight y + a₀ := by
      first
      | have h := (CubicSlice.realizes_iff α s z K).mp hK
          ![t 0 * coneHeight y, t 1, t 2] (by
            intro i
            fin_cases i
            · exact mul_nonneg (ht 0) (coneHeight_nonnegative hy)
            · exact ht 1
            · exact ht 2)
        simp only [volumeFunction, weightedSum, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at h
        rw [h]
        dsimp only [CubicSlice.value, a₂, a₁, a₀]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
    have hρ : IntegrableOn (coneHeight : Space k → ℝ) (simplex k) :=
      (continuous_coneHeight k).continuousOn.integrableOn_compact (simplex_compact k)
    have hρ₂ : IntegrableOn (fun y : Space k => coneHeight y ^ 2) (simplex k) :=
      ((continuous_coneHeight k).pow 2).continuousOn.integrableOn_compact (simplex_compact k)
    have hconst : IntegrableOn (fun _ : Space k => a₀) (simplex k) :=
      integrableOn_const (simplex_compact k).measure_ne_top
    calc
      _ = ∫ y in simplex k, a₂ * coneHeight y ^ 2 + a₁ * coneHeight y + a₀ := by
        first
        | apply setIntegral_congr_fun (simplex_compact k).measurableSet
          exact heval
      _ = a₂ * (∫ y in simplex k, coneHeight y ^ 2) +
          a₁ * (∫ y in simplex k, coneHeight y) + a₀ * volume.real (simplex k) := by
        first
        | rw [integral_add
            (f := fun y : Space k => a₂ * coneHeight y ^ 2 + a₁ * coneHeight y)
            (g := fun _ : Space k => a₀)
            ((hρ₂.const_mul a₂).add (hρ.const_mul a₁)) hconst,
            integral_add (f := fun y : Space k => a₂ * coneHeight y ^ 2)
              (g := fun y : Space k => a₁ * coneHeight y)
              (hρ₂.const_mul a₂) (hρ.const_mul a₁),
            integral_const_mul, integral_const_mul, setIntegral_const]
          simp only [smul_eq_mul, mul_comm a₀]
      _ = _ := by
        first
        | rw [integral_coneHeight_sq, integral_coneHeight]
          dsimp only [a₂, a₁, a₀, CubicSlice.value, correction]
          ring

/-- The full volume identity before the harmless common dilation. -/
theorem raw_volume {α s z : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (CubicSlice.coefficients α s z))
    {k : ℕ} (hk : 0 < k) (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    volume.real ((∑ i, t i • rawTuple k K i : ConvexBody (Space 3 × Space k)) : Set (Space 3 × Space k)) =
      volume.real (simplex k) * evaluate (coefficients k α s z) t := by
  first
  | rw [raw_sum, realVolume_scaled_sum (by simpa [Space] using hk)
      (coneBody (K 0) k) (t 1 • K 1 + t 2 • K 2) (ht 0), cone_projection]
    have hinner : (∫ y in simplex k, volume.real
        ((t 0 • fiberBody (coneBody (K 0) k) y +
          (t 1 • K 1 + t 2 • K 2) : Body 3) : Set (Space 3))) =
        ∫ y in simplex k, bodyVolume
          ((t 0 * coneHeight y) • K 0 + t 1 • K 1 + t 2 • K 2) := by
      first
      | apply setIntegral_congr_fun (simplex_compact k).measurableSet
        intro y hy
        dsimp only
        rw [cone_fiberBody (K 0) k hy, smul_smul, ← add_assoc]
        rfl
    rw [hinner, integrated_cubic hK k t ht, evaluate_coefficients]
    simp only [Space, Module.finrank_pi, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    ring

def productLinearEquiv (k : ℕ) : (Space 3 × Space k) ≃ₗ[ℝ] Space (3 + k) where
  toFun p := Fin.addCases p.1 p.2
  invFun x := (fun i => x (Fin.castAdd k i), fun j => x (Fin.natAdd 3 j))
  left_inv p := by ext <;> simp
  right_inv x := by
    first
    | funext i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp
      · intro j; simp
  map_add' p q := by
    first
    | funext i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp
      · intro j; simp
  map_smul' r p := by
    first
    | funext i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp
      · intro j; simp

def productEquiv (k : ℕ) : (Space 3 × Space k) ≃L[ℝ] Space (3 + k) :=
  (productLinearEquiv k).toContinuousLinearEquiv

def rawScale (k : ℕ) : ℝ :=
  volume.real (simplex k) / (LinearFrame.volumeFactor (productEquiv k) : ℝ)

theorem rawScale_pos (k : ℕ) : 0 < rawScale k :=
  div_pos (simplex_volume_pos k) (by exact_mod_cast LinearFrame.volumeFactor_pos (productEquiv k))

def coordinateTuple (k : ℕ) (K : Fin 3 → Body 3) : Fin 3 → Body (3 + k) :=
  fun i => mapBody (productEquiv k).toContinuousLinearMap (rawTuple k K i)

theorem coordinate_realizes {α s z : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (CubicSlice.coefficients α s z)) {k : ℕ} (hk : 0 < k) :
    Realizes (coordinateTuple k K) (rawScale k • coefficients k α s z) := by
  first
  | intro t ht
    rw [evaluate_smul]
    have hsum : weightedSum (coordinateTuple k K) t =
        mapBody (productEquiv k).toContinuousLinearMap (∑ i, t i • rawTuple k K i) := by
      first
      | rw [show mapBody (productEquiv k).toContinuousLinearMap (∑ i, t i • rawTuple k K i) =
            ∑ i, mapBody (productEquiv k).toContinuousLinearMap (t i • rawTuple k K i) from
          map_sum (mapBodyHom (productEquiv k).toContinuousLinearMap) _ _]
        simp only [weightedSum, coordinateTuple, mapBody_smul]
    have hmeasure := LinearFrame.realVolume_eq_factor_mul_image (productEquiv k)
      ((∑ i, t i • rawTuple k K i : ConvexBody (Space 3 × Space k)) : Set (Space 3 × Space k))
    rw [raw_volume hK hk t ht] at hmeasure
    rw [volumeFunction, hsum]
    change rawScale k * evaluate (coefficients k α s z) t =
      volume.real (productEquiv k '' ((∑ i, t i • rawTuple k K i : ConvexBody _) : Set _))
    have hf : (LinearFrame.volumeFactor (productEquiv k) : ℝ) ≠ 0 :=
      (show 0 < (LinearFrame.volumeFactor (productEquiv k) : ℝ) by
        exact_mod_cast LinearFrame.volumeFactor_pos (productEquiv k)).ne'
    unfold rawScale
    field_simp
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hmeasure

def dilation (k : ℕ) : ℝ := (rawScale k)⁻¹ ^ (((3 + k : ℕ) : ℝ)⁻¹)

def liftedTuple (k : ℕ) (K : Fin 3 → Body 3) : Fin 3 → Body (3 + k) :=
  fun i => dilation k • coordinateTuple k K i

/-- Every cubic realization lifts, without restrictions on its shape or
on the parameters beyond the original realization itself. -/
theorem lifted_realizes {α s z : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (CubicSlice.coefficients α s z)) {k : ℕ} (hk : 0 < k) :
    Realizes (liftedTuple k K) (coefficients k α s z) := by
  first
  | have hr : 0 ≤ dilation k := Real.rpow_nonneg (inv_pos.mpr (rawScale_pos k)).le _
    have hpow : dilation k ^ (3 + k) = (rawScale k)⁻¹ := by
      first
      | exact Real.rpow_inv_natCast_pow (inv_pos.mpr (rawScale_pos k)).le (by omega)
    have h := (coordinate_realizes hK hk).dilate hr
    rw [hpow, smul_smul, inv_mul_cancel₀ (rawScale_pos k).ne', one_smul] at h
    exact h

theorem mem_volumeLocus_of_cubic {α s z : ℝ}
    (h : CubicSlice.coefficients α s z ∈ VolumeLocus 3 3) {k : ℕ} (hk : 0 < k) :
    coefficients k α s z ∈ VolumeLocus 3 (3 + k) := by
  first
  | obtain ⟨K, hK⟩ := h
    exact ⟨liftedTuple k K, lifted_realizes hK hk⟩

/-- Finite convex hulls remain finite convex hulls through the construction. -/
theorem lifted_finiteHull (k : ℕ) (K : Fin 3 → Body 3)
    (hK : ∀ i, PolytopeGeometry.IsFiniteHull (K i : Set (Space 3))) (i : Fin 3) :
    PolytopeGeometry.IsFiniteHull (liftedTuple k K i : Set (Space (3 + k))) := by
  first
  | apply PolytopeGeometry.IsFiniteHull.smul
    apply PolytopeGeometry.IsFiniteHull.linear_image
    fin_cases i
    · exact cone_finiteHull (K 0) k (hK 0)
    · exact (hK 1).linear_image (ContinuousLinearMap.inl ℝ (Space 3) (Space k)).toLinearMap
    · exact (hK 2).linear_image (ContinuousLinearMap.inl ℝ (Space 3) (Space k)).toLinearMap

end VolumePolynomials.HigherLift
end -- closes the original EOF section from source line 13
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/HigherLiftConverse.lean -/

/- BEGIN SOURCE: TauCeti/LinearAlgebra/AffineSpace/Basis.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Affine equivalences between affine bases

Two affine bases indexed by the same type are related by an affine equivalence: there is an affine
equivalence sending the points of one basis to the corresponding points of the other
(`AffineBasis.exists_affineEquiv_apply_eq`), and every affine map that does so preserves
barycentric coordinates (`AffineBasis.coord_apply_of_forall_apply_eq`). This is how a statement
about barycentric coordinates relative to an arbitrary affine basis is reduced to one about a
fixed reference basis.

The file also computes the barycentric coordinates of a point after a homothety about the centroid
of an affine basis (`AffineBasis.coord_homothety_centroid`), which describes the homothetic images
of the simplex spanned by the basis.

## Main statements

* `AffineBasis.coord_apply_of_forall_apply_eq`: an affine map sending the affine basis `b` to the
  affine basis `b₂` carries barycentric coordinates relative to `b` to those relative to `b₂`;
* `AffineBasis.exists_affineEquiv_apply_eq`: there is an affine equivalence sending `b` to `b₂`;
* `AffineBasis.coord_homothety_centroid`: the barycentric coordinates of the image of a point under
  a homothety about the centroid of an affine basis.
-/

public section

namespace AffineBasis

variable {ι k V P V₂ P₂ : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂] (b : AffineBasis ι k P)
  (b₂ : AffineBasis ι k P₂)

/-- An affine map sending each point `b i` of an affine basis to the point `b₂ i` of another affine
basis preserves barycentric coordinates. -/
theorem coord_apply_of_forall_apply_eq {f : P →ᵃ[k] P₂} (hf : ∀ i, f (b i) = b₂ i) (i : ι)
    (x : P) : b₂.coord i (f x) = b.coord i x := by
  have h : (b₂.coord i).comp f = b.coord i := by
    refine AffineMap.ext_on b.tot ?_
    rintro - ⟨j, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    · simp [hf, coord_apply_eq]
    · simp [hf, coord_apply_ne _ hij]
  exact congr($h x)

/-- Two affine bases indexed by the same type are related by an affine equivalence sending each
point of the first basis to the corresponding point of the second. -/
theorem exists_affineEquiv_apply_eq : ∃ T : P ≃ᵃ[k] P₂, ∀ i, T (b i) = b₂ i := by
  obtain ⟨i₀⟩ := b.nonempty
  -- Translate `b i₀` to the origin, map the linear basis `b.basisOf i₀` to `b₂.basisOf i₀`, and
  -- translate the origin to `b₂ i₀`.
  let L : V ≃ₗ[k] V₂ := (b.basisOf i₀).equiv (b₂.basisOf i₀) (Equiv.refl _)
  refine ⟨((AffineEquiv.vaddConst k (b i₀)).symm.trans L.toAffineEquiv).trans
    (AffineEquiv.vaddConst k (b₂ i₀)), fun i => ?_⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · simp
  · have hL : L (b i -ᵥ b i₀) = b₂ i -ᵥ b₂ i₀ := by
      rw [← b.basisOf_apply i₀ ⟨i, hi⟩, Module.Basis.equiv_apply, Equiv.refl_apply,
        basisOf_apply]
    simp [hL]

end AffineBasis

namespace AffineBasis

variable {ι k V P : Type*} [Fintype ι] [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [AddTorsor V P] (b : AffineBasis ι k P)

/-- The barycentric coordinates relative to an affine basis `b` of the image of a point `z` under
the homothety of ratio `t` about the centroid of `b`: the homothety moves each coordinate
`b.coord i z` towards the centroid's coordinate `1 / card ι` by the factor `t`. -/
theorem coord_homothety_centroid (t : k) (z : P) (i : ι) :
    b.coord i (AffineMap.homothety (Finset.univ.centroid k b) t z) =
      (1 - t) / Fintype.card ι + t * b.coord i z := by
  rw [AffineMap.homothety_eq_lineMap, AffineMap.apply_lineMap,
    b.coord_apply_centroid (Finset.mem_univ i), Finset.card_univ, AffineMap.lineMap_apply_ring']
  ring

end AffineBasis
end -- closes the original EOF section from source line 33
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/LinearAlgebra/AffineSpace/Basis.lean -/

/- BEGIN SOURCE: TauCeti/LinearAlgebra/AffineSpace/Matrix.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Determinants of matrices of barycentric coordinates

Fix an affine basis `b` of an affine space `P`. For a family `q` of points of `P`, the matrix
`b.toMatrix q` has the barycentric coordinates of `q i` with respect to `b` as its rows, and when
`q` is indexed like `b` its determinant is the signed (oriented) volume of the simplex with vertices
`q i`, measured relative to the simplex of `b`; the unsigned relative volume is its absolute value.

Replacing the vertex `q i` of an affine basis `q` by a point `x` scales this determinant by the
barycentric coordinate of `x` at `i` with respect to `q`
(`AffineBasis.det_toMatrix_update`). This is Cramer's rule for barycentric coordinates
(`AffineBasis.det_smul_coords_eq_cramer_coords`) read as a statement about volumes, and it is the
reason a simplex of maximal volume inside a set controls the barycentric coordinates of all points
of the set.

## Main statements

* `AffineBasis.toMatrix_update`: replacing a point of the family replaces the corresponding row by
  its barycentric coordinates;
* `AffineBasis.det_toMatrix_update`: replacing the vertex `q i` of an affine basis `q` by `x`
  multiplies the determinant by `q.coord i x`.
-/

public section

open Matrix

namespace AffineBasis

variable {ι ι' k V P : Type*} [AddCommGroup V] [AddTorsor V P]

section Ring

variable [Ring k] [Module k V] (b : AffineBasis ι k P)

/-- Replacing the point `q i` of a family by `x` replaces the `i`-th row of the matrix of
barycentric coordinates by the coordinates of `x`. -/
@[simp]
theorem toMatrix_update [DecidableEq ι'] (q : ι' → P) (i : ι') (x : P) :
    b.toMatrix (Function.update q i x) = (b.toMatrix q).updateRow i (b.coords x) := by
  ext j l
  rcases eq_or_ne j i with rfl | hj
  · simp [toMatrix_apply]
  · simp [toMatrix_apply, hj]

end Ring

section CommRing

variable [CommRing k] [Module k V] [Fintype ι] [DecidableEq ι] (b b₂ : AffineBasis ι k P)

/-- Replacing the vertex `b₂ i` of the affine basis `b₂` by a point `x` multiplies the determinant
of the matrix of barycentric coordinates relative to `b` by the barycentric coordinate of `x` at
`i` with respect to `b₂`. -/
theorem det_toMatrix_update (i : ι) (x : P) :
    (b.toMatrix (Function.update b₂ i x)).det = (b.toMatrix b₂).det * b₂.coord i x := by
  have h := congr_fun (b.det_smul_coords_eq_cramer_coords b₂ x) i
  rw [Pi.smul_apply, coords_apply, smul_eq_mul, cramer_apply, updateCol_transpose,
    det_transpose] at h
  rw [toMatrix_update, h]

end CommRing

end AffineBasis
end -- closes the original EOF section from source line 33
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/LinearAlgebra/AffineSpace/Matrix.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Convex/AffineNormalization.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Affine normalization of convex bodies

A convex body in an `n`-dimensional real affine space can be moved by an affine equivalence to a
position between two balls whose radii depend only on the space. This is the normalization that
lets estimates for convex sets be proved for sets of unit size and transferred back; in the
regularity theory of the Monge–Ampère equation it is applied to the sections
`{y | u y < u x + ⟪p, y - x⟫ + h}` of a convex function `u`.

The normalization comes from a simplex of maximal volume. Let `K` be a compact set whose affine
span is the whole `n`-dimensional space, and choose `n + 1` points of `K` spanning a simplex of
maximal volume, where volume is measured by the absolute value of the determinant of the matrix of
barycentric coordinates relative to a fixed affine basis (the determinant itself is the signed
volume). Replacing the vertex `b i` by a point `x` multiplies this determinant by the barycentric
coordinate `b.coord i x` (`AffineBasis.det_toMatrix_update`), so maximality of its absolute value
forces `|b.coord i x| ≤ 1` for every `x ∈ K`
(`IsCompact.exists_affineBasis_abs_coord_le_one`).

In terms of the simplex `Δ = convexHull (range b)` with centroid `c`, the points whose barycentric
coordinates are all at most `1` form the image of `Δ` under the homothety of ratio `-n` about `c`
(`AffineBasis.mem_image_homothety_convexHull_iff`). Thus every compact spanning `K` contains the
vertices of a simplex `Δ` and lies inside its homothetic image of ratio `-n`
(`IsCompact.exists_affineBasis_subset_image_homothety_convexHull`); when `K` is convex it contains
`Δ` itself. Mapping `Δ` to a fixed reference simplex by an affine equivalence then gives the
normalization by balls (`TauCeti.exists_affineEquiv_ball_subset_image_subset_ball`).

John's theorem gives the sharper statement in which the simplex is replaced by the ellipsoid of
maximal volume and the ratio `-n` by `n`, or by `√n` for centrally symmetric bodies. For the
normalization, a ratio depending only on the dimension suffices.

## Main statements

* `IsCompact.exists_affineBasis_abs_coord_le_one`: a compact set spanning a finite-dimensional real
  affine space contains an affine basis relative to which all its points have barycentric
  coordinates in `[-1, 1]`;
* `AffineBasis.mem_image_homothety_convexHull_iff`: the image of the simplex of an affine basis
  under the homothety of ratio `-n` about its centroid is the set of points whose barycentric
  coordinates are at most `1`;
* `IsCompact.exists_affineBasis_subset_image_homothety_convexHull`: a compact spanning set contains
  the vertices of a simplex and lies in the image of that simplex under the homothety of ratio `-n`
  about its centroid;
* `TauCeti.exists_affineEquiv_ball_subset_image_subset_ball`: in a finite-dimensional real normed
  space there is `r > 0` such that every bounded convex set with nonempty interior is mapped by
  some affine equivalence to a set between the balls of radii `r` and `1` about `0`.

## References

* F. John, *Extremum problems with inequalities as subsidiary conditions*, Studies and Essays
  Presented to R. Courant on his 60th Birthday, Interscience, 1948, 187–204.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016, §1.8 (normalized convex sets).
* K. Ball, *An elementary introduction to modern convex geometry*, in *Flavors of Geometry*,
  MSRI Publications 31, Cambridge University Press, 1997, Lecture 3.
-/

public section

open Set Module Metric

/-! ### A simplex of maximal volume -/

section Compact

variable {ι V P : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P]

/-- **Affine bases with bounded barycentric coordinates.** A compact set `K` whose affine span is
the whole finite-dimensional real affine space contains an affine basis `b`, indexed by any type
with `finrank + 1` elements, such that every point of `K` has all its barycentric coordinates
relative to `b` in `[-1, 1]`. -/
theorem IsCompact.exists_affineBasis_abs_coord_le_one {K : Set P} (hK : IsCompact K)
    (hspan : affineSpan ℝ K = ⊤) (hι : Fintype.card ι = finrank ℝ V + 1) :
    ∃ b : AffineBasis ι ℝ P, (∀ i, b i ∈ K) ∧ ∀ x ∈ K, ∀ i, |b.coord i x| ≤ 1 := by
  classical
  -- A reference affine basis with vertices in `K`.
  obtain ⟨s, hsK, b₀, hb₀⟩ := AffineBasis.exists_affine_subbasis hspan
  lift s to Finset P using b₀.setFinite
  let b₁ : AffineBasis ι ℝ P :=
    b₀.reindex (Fintype.equivOfCardEq (by rw [hι, ← b₀.card_eq_finrank_add_one]))
  have hb₁ : ∀ i, b₁ i ∈ K := fun i => by
    simp only [b₁, AffineBasis.reindex_apply, hb₀]
    exact hsK (Subtype.prop _)
  -- Choose vertices in `K` maximizing the volume `|det|` relative to `b₁`.
  let f : (ι → P) → ℝ := fun q => |(b₁.toMatrix q).det|
  -- Continuity goes through the linear part: Mathlib's `continuous_barycentric_coord` assumes
  -- `MetricSpace P`, which this pseudometric setting does not provide.
  have hcoord : ∀ j, Continuous (b₁.coord j) := fun j =>
    AffineMap.continuous_linear_iff.1 (b₁.coord j).linear.continuous_of_finiteDimensional
  have hf : Continuous f :=
    ((continuous_matrix fun i j => (hcoord j).comp (continuous_apply i)).matrix_det).abs
  obtain ⟨q, hqK, hq⟩ := (isCompact_univ_pi fun _ => hK).exists_isMaxOn
    ⟨b₁, fun i _ => hb₁ i⟩ hf.continuousOn
  have hfq : 0 < f q := by
    have hb₁K : (b₁ : ι → P) ∈ univ.pi fun _ => K := fun i _ => hb₁ i
    have := hq hb₁K
    simp only [mem_ofPred_eq, b₁.toMatrix_self, Matrix.det_one, abs_one, f] at this
    linarith
  -- A family of points of nonzero volume is an affine basis.
  obtain ⟨hind, htot⟩ := (b₁.isUnit_toMatrix_iff q).1 <|
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (abs_pos.1 hfq))
  let b : AffineBasis ι ℝ P := ⟨q, hind, htot⟩
  have hbq : (b : ι → P) = q := rfl
  have hbK : ∀ j, b j ∈ K := fun j => hbq ▸ hqK j (mem_univ j)
  refine ⟨b, hbK, fun x hx i => ?_⟩
  -- Replacing the vertex `b i` by `x` multiplies the volume by `|b.coord i x|`.
  have hle : f (Function.update b i x) ≤ f b := by
    rw [hbq]
    refine hq fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simpa [hj, hbq] using hbK j
  have hupdate : f (Function.update b i x) = f b * |b.coord i x| := by
    simp only [f, b₁.det_toMatrix_update b, abs_mul]
  rw [hupdate] at hle
  exact (mul_le_iff_le_one_right (hbq ▸ hfq)).1 hle

end Compact

/-! ### The homothetic image of a simplex -/

section Homothety

variable {ι k E : Type*} [Fintype ι] [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [AddCommGroup E] [Module k E] (b : AffineBasis ι k E)

/-- The image of the simplex spanned by an affine basis of an `n`-dimensional space under the
homothety of ratio `-n` about its centroid is the set of points whose barycentric coordinates are
all at most `1`. -/
theorem AffineBasis.mem_image_homothety_convexHull_iff {x : E} :
    x ∈ AffineMap.homothety (Finset.univ.centroid k b) (-(finrank k E : k)) ''
        convexHull k (range b) ↔ ∀ i, b.coord i x ≤ 1 := by
  have hn : (0 : k) ≤ finrank k E := Nat.cast_nonneg _
  have hn1 : (finrank k E : k) + 1 ≠ 0 := by positivity
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    rw [b.convexHull_eq_nonneg_coord] at hz
    rw [b.coord_homothety_centroid, b.card_eq_finrank_add_one, Nat.cast_add_one,
      div_eq_one_iff_eq hn1 |>.2 (by ring)]
    nlinarith [hz i]
  · intro hx
    rcases hn.eq_or_lt with h0 | hpos
    · -- In dimension zero the homothety is constant and the space is a point.
      have : Subsingleton E := by
        have := b.finiteDimensional
        exact finrank_zero_iff.1 (by exact_mod_cast h0.symm)
      obtain ⟨i⟩ := b.nonempty
      exact ⟨b i, subset_convexHull k _ (mem_range_self i), Subsingleton.elim _ _⟩
    · refine ⟨AffineMap.homothety (Finset.univ.centroid k b) (-(finrank k E : k)⁻¹) x, ?_, ?_⟩
      · rw [b.convexHull_eq_nonneg_coord]
        intro i
        rw [b.coord_homothety_centroid, b.card_eq_finrank_add_one, Nat.cast_add_one]
        have := hx i
        field_simp
        nlinarith
      · rw [← AffineMap.homothety_mul_apply, neg_mul_neg, mul_inv_cancel₀ hpos.ne',
          AffineMap.homothety_one, AffineMap.id_apply]

end Homothety

section CompactHomothety

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Affine normalization of compact sets.** A compact set `K` whose affine span is the whole
`n`-dimensional real normed space contains the vertices of a simplex `Δ` and lies in the image of
`Δ` under the homothety of ratio `-n` about the centroid of `Δ`. When `K` is convex, it also
contains `Δ`, by `convexHull_min`. -/
theorem IsCompact.exists_affineBasis_subset_image_homothety_convexHull {K : Set E}
    (hK : IsCompact K) (hspan : affineSpan ℝ K = ⊤) (hι : Fintype.card ι = finrank ℝ E + 1) :
    ∃ b : AffineBasis ι ℝ E, (∀ i, b i ∈ K) ∧
      K ⊆ AffineMap.homothety (Finset.univ.centroid ℝ b) (-(finrank ℝ E : ℝ)) ''
        convexHull ℝ (range b) := by
  obtain ⟨b, hbK, hb⟩ := hK.exists_affineBasis_abs_coord_le_one hspan hι
  exact ⟨b, hbK, fun x hx => b.mem_image_homothety_convexHull_iff.2 fun i =>
    (le_abs_self _).trans (hb x hx i)⟩

end CompactHomothety

/-! ### Normalization by balls -/

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Normalization of convex bodies.** In a finite-dimensional real normed space `E` there is a
radius `r > 0`, depending only on `E`, such that every bounded convex set `s` with nonempty
interior is mapped by some affine equivalence `T` to a set between the balls of radii `r` and `1`
about `0`. -/
theorem exists_affineEquiv_ball_subset_image_subset_ball :
    ∃ r > 0, ∀ s : Set E, Convex ℝ s → Bornology.IsBounded s → (interior s).Nonempty →
      ∃ T : E ≃ᵃ[ℝ] E, ball 0 r ⊆ T '' s ∧ T '' s ⊆ ball 0 1 := by
  -- A reference simplex: its interior contains a ball about its centroid `c`, and the points with
  -- barycentric coordinates in `[-1, 1]` lie in the ball of radius `∑ i, ‖b₁ i‖` about `0`.
  let ι := Fin (finrank ℝ E + 1)
  have hι : Fintype.card ι = finrank ℝ E + 1 := Fintype.card_fin _
  obtain ⟨b₁⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := E) hι
  set c := Finset.univ.centroid ℝ b₁
  have hc : c ∈ interior (convexHull ℝ (range b₁)) := b₁.centroid_mem_interior_convexHull
  rw [b₁.interior_convexHull] at hc
  have hopen : IsOpen {y | ∀ i, 0 < b₁.coord i y} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (continuous_barycentric_coord b₁ i)
  obtain ⟨ρ, hρ, hball⟩ := isOpen_iff.1 hopen c hc
  have hbound : ∀ y, (∀ i, |b₁.coord i y| ≤ 1) → ‖y‖ ≤ ∑ i, ‖b₁ i‖ := fun y hy => by
    conv_lhs => rw [← b₁.linear_combination_coord_eq_self y]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hy i)
  set R := ∑ i, ‖b₁ i‖ + ‖c‖ + 1
  have hR : 0 < R := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (b₁ i)
    have := norm_nonneg c
    linarith
  refine ⟨ρ / R, div_pos hρ hR, fun s hs hsb hsi => ?_⟩
  -- An affine basis in the closure of `s` relative to which the barycentric coordinates of the
  -- points of the closure lie in `[-1, 1]`.
  have hspan : affineSpan ℝ (closure s) = ⊤ :=
    top_unique <| (isOpen_interior.affineSpan_eq_top hsi).symm.le.trans
      (affineSpan_mono ℝ (interior_subset.trans subset_closure))
  obtain ⟨b, hbs, hb⟩ := hsb.isCompact_closure.exists_affineBasis_abs_coord_le_one hspan hι
  -- Move it onto the reference simplex, then recentre at `0` and rescale by `R⁻¹`.
  obtain ⟨T₀, hT₀⟩ := b.exists_affineEquiv_apply_eq b₁
  have hcoord : ∀ x i, b₁.coord i (T₀ x) = b.coord i x := fun x i =>
    b.coord_apply_of_forall_apply_eq b₁ (f := T₀.toAffineMap) hT₀ i x
  let T : E ≃ᵃ[ℝ] E := (T₀.trans (AffineEquiv.constVAdd ℝ E (-c))).trans
    (AffineEquiv.homothetyUnitsMulHom (0 : E) (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')))
  have hT : ∀ x, T x = R⁻¹ • (T₀ x - c) := fun x => by
    simp [T, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
      neg_add_eq_sub]
  refine ⟨T, fun y hy => ?_, ?_⟩
  · -- The preimage of a small ball lies in the interior of the simplex of `b`, inside `s`.
    have hy' : T₀.symm (c + R • y) ∈ s := by
      have hpos : ∀ i, 0 < b.coord i (T₀.symm (c + R • y)) := fun i => by
        rw [← hcoord, AffineEquiv.apply_symm_apply]
        refine hball ?_ i
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
        rw [mem_ball_zero_iff, lt_div_iff₀ hR] at hy
        linarith
      have hhull : convexHull ℝ (range b) ⊆ closure s :=
        convexHull_min (range_subset_iff.2 hbs) hs.closure
      have hmem : T₀.symm (c + R • y) ∈ interior (convexHull ℝ (range b)) := by
        rw [b.interior_convexHull]
        exact hpos
      exact interior_subset (hs.interior_closure_eq_interior_of_nonempty_interior hsi ▸
        interior_mono hhull hmem)
    refine ⟨_, hy', ?_⟩
    rw [hT, AffineEquiv.apply_symm_apply, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hR.ne', one_smul]
  · -- The image of `s` lies within distance `R - 1` of `c` before rescaling.
    rintro - ⟨x, hx, rfl⟩
    have hle := hbound (T₀ x) fun i => by
      rw [hcoord]
      exact hb x (subset_closure hx) i
    rw [mem_ball_zero_iff, hT, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le),
      inv_mul_lt_iff₀ hR, mul_one]
    linarith [norm_sub_le (T₀ x) c]

end TauCeti
end -- closes the original EOF section from source line 70
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Convex/AffineNormalization.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Convex/Measure.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Measure of convex sets

The frontier of a convex set in a finite-dimensional real normed space is null for any additive
Haar measure (`Convex.addHaar_frontier`). Consequently, almost every point of the set is in its
interior (`Convex.ae_mem_interior`), so the interior meets every set that the convex set meets in
positive measure (`Convex.interior_inter_nonempty_of_addHaar_inter_ne_zero`). A convex set has
positive Haar measure exactly when its interior is nonempty, equivalently when its affine span is
the whole space
(`Convex.addHaar_pos_iff_interior_nonempty`, `Convex.addHaar_pos_iff_affineSpan_eq_top`).

For the same reason, convex sets with disjoint interiors are almost everywhere disjoint
(`Convex.aedisjoint_of_disjoint_interior`), and so are unions of countably many of them
(`TauCeti.aedisjoint_iUnion_of_convex`). Hence Haar measure is additive over countable families of
convex sets with pairwise disjoint interiors (`TauCeti.addHaar_iUnion_of_convex`), and finitely
many interior-disjoint translates of a convex set `K` have total measure `card ι * μ K`
(`Convex.addHaar_iUnion_vadd`). These are the volume computations for packings of lattice
translates of a convex body in the proof of the upper half of Minkowski's second theorem by
M. Henk, *Successive minima and lattice points*, Rend. Circ. Mat. Palermo (2) Suppl. 70 (2002),
377–384, §3, arXiv:math/0204158.

A convex set containing a ball of radius `r > 0` and a point at distance `L` from its centre has
measure at least `2 ^ (-(n + 1)) * μ (ball 0 1) * L * r ^ (n - 1)`, which is the order of the
volume of the cone spanned by the ball and the point
(`Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le`). This is the volume estimate behind the
Aleksandrov maximum principle for the Monge–Ampère equation.

A convex set with nonempty interior in a finite-dimensional real normed space has finite
Haar measure exactly when it is bounded. Consequently, a set of positive finite measure
which agrees almost everywhere with a convex set has a compact convex representative
with nonempty interior. No Borel measurability or closedness of the original set is needed.
This permits geometric arguments on compact convex sets to apply to essentially convex sets.

The boundedness argument uses `Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le`, the
ball-and-point volume estimate. The representative is the closure of the convex set;
Mathlib's `Convex.addHaar_frontier` ensures that taking this closure changes only a null set.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Metric Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}

/-- Almost every point of a convex set in a finite-dimensional real normed space is an interior
point, since the frontier of the set is null for every additive Haar measure. -/
theorem Convex.ae_mem_interior (hs : Convex ℝ s) : ∀ᵐ x ∂μ, x ∈ s → x ∈ interior s :=
  (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ)).symm.le

/-- If a convex set in a finite-dimensional real normed space meets a set `t` in positive additive
Haar measure, then its interior meets `t`, since almost every point of the convex set is
interior. -/
theorem Convex.interior_inter_nonempty_of_addHaar_inter_ne_zero (hs : Convex ℝ s) {t : Set E}
    (h : μ (s ∩ t) ≠ 0) : (interior s ∩ t).Nonempty := by
  first
  | by_contra hne
    have hnull : μ (s \ interior s) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 (hs.ae_mem_interior.mono fun x hx h ↦ h.2 (hx h.1))
    exact h (measure_mono_null (fun x (hx : x ∈ s ∩ t) ↦
      (⟨hx.1, fun hi ↦ hne ⟨x, hi, hx.2⟩⟩ : x ∈ s \ interior s)) hnull)

/-- A convex set in a finite-dimensional real normed space has zero additive Haar measure exactly
when its interior is empty. -/
theorem Convex.addHaar_eq_zero_iff_interior_eq_empty (hs : Convex ℝ s) :
    μ s = 0 ↔ interior s = ∅ := by
  first
  | rw [← measure_interior_of_null_frontier (hs.addHaar_frontier μ)]
    exact isOpen_interior.measure_eq_zero_iff μ

/-- A convex set in a finite-dimensional real normed space has positive additive Haar measure
exactly when its interior is nonempty. -/
theorem Convex.addHaar_pos_iff_interior_nonempty (hs : Convex ℝ s) :
    0 < μ s ↔ (interior s).Nonempty := by
  first
  | simpa only [pos_iff_ne_zero, Set.nonempty_iff_ne_empty] using
      not_congr hs.addHaar_eq_zero_iff_interior_eq_empty

/-- A convex set in a finite-dimensional real normed space has positive additive Haar measure
exactly when its affine span is the whole space. -/
theorem Convex.addHaar_pos_iff_affineSpan_eq_top (hs : Convex ℝ s) :
    0 < μ s ↔ affineSpan ℝ s = ⊤ := by
  first
  | rw [hs.addHaar_pos_iff_interior_nonempty, hs.interior_nonempty_iff_affineSpan_eq_top]

/-- **A convex set containing a ball and a point is large.** In a finite-dimensional real normed
space `E` of dimension `n`, if a convex set `s` contains the ball of radius `r > 0` about `x` and
the point `y`, then `dist y x * r ^ (n - 1) * μ (ball 0 1) ≤ 2 ^ (n + 1) * μ s` for every
additive Haar measure `μ`. -/
theorem Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le [Nontrivial E] (hs : Convex ℝ s) {x y : E}
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ s) (hy : y ∈ s) :
    ENNReal.ofReal (dist y x * r ^ (finrank ℝ E - 1)) * μ (ball 0 1) ≤
      2 ^ (finrank ℝ E + 1) * μ s := by
  first
  | set n := finrank ℝ E
    set L := dist y x
    have hL₀ : 0 ≤ L := dist_nonneg
    rcases hL₀.eq_or_lt with hL | hL
    · rw [← hL, zero_mul, ENNReal.ofReal_zero, zero_mul]
      exact bot_le
    -- The set `s` contains the balls of radius `r / 2` about the points of the segment from `x` to
    -- the midpoint of `x` and `y`. The centres `c j = x + (j * r / L) • (y - x)` for
    -- `j ≤ m = ⌊L / (2 * r)⌋` lie on that half-segment at mutual distance at least `r`, so the
    -- `m + 1 > L / (2 * r)` balls about them are pairwise disjoint.
    set m := ⌊L / (2 * r)⌋₊
    set c : ℕ → E := fun j => x + ((j : ℝ) * r / L) • (y - x)
    have hyx : ‖y - x‖ = L := (dist_eq_norm y x).symm
    have hdist : ∀ i j : ℕ, dist (c i) (c j) = |(i : ℝ) - j| * r := fun i j => by
      simp only [c, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hyx,
        Real.norm_eq_abs, ← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hr]
      rw [abs_of_pos hL]
      field_simp
    have hsub : ∀ j ∈ Finset.range (m + 1), ball (c j) (r / 2) ⊆ s := fun j hj z hz => by
      set t := (j : ℝ) * r / L
      have ht₀ : 0 ≤ t := by positivity
      have ht : t ≤ 1 / 2 := by
        have hj : (j : ℝ) ≤ L / (2 * r) :=
          (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans
            (Nat.floor_le (by positivity))
        rw [div_le_iff₀ hL]
        rw [le_div_iff₀ (by positivity)] at hj
        linarith
      -- `z = (1 - t) • b + t • y` with `b = x + (1 - t)⁻¹ • (z - c j)` in `ball x r`.
      have hb : x + (1 - t)⁻¹ • (z - c j) ∈ ball x r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos (by linarith), ← dist_eq_norm, inv_mul_lt_iff₀ (by linarith)]
        rw [mem_ball] at hz
        nlinarith
      convert hs (hball hb) hy (by linarith : (0 : ℝ) ≤ 1 - t) ht₀ (by ring) using 1
      have hc : c j = x + t • (y - x) := rfl
      rw [smul_add, smul_smul, mul_inv_cancel₀ (by linarith : (1 - t) ≠ 0), one_smul, hc]
      first | module
    have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint fun j => ball (c j) (r / 2) :=
      fun i _ j _ hij => ball_disjoint_ball <| by
        rw [hdist, add_halves]
        have : (1 : ℝ) ≤ |(i : ℝ) - j| := by
          rcases lt_or_gt_of_ne hij with h | h
          · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
            exact le_abs.2 (Or.inr (by linarith))
          · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
            exact le_abs.2 (Or.inl (by linarith))
        nlinarith
    have hn : 1 ≤ n := finrank_pos
    have hm : L / (2 * r) < m + 1 := Nat.lt_floor_add_one _
    calc ENNReal.ofReal (L * r ^ (n - 1)) * μ (ball 0 1)
        ≤ ENNReal.ofReal (2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n)) * μ (ball 0 1) := by
          gcongr ENNReal.ofReal ?_ * _
          have hrn : r ^ n = r * r ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
          have h2 : (2 : ℝ) ^ (n + 1) * (r / 2) ^ n = 2 * r ^ n := by
            rw [div_pow, pow_succ]
            field_simp
          rw [div_lt_iff₀ (by positivity)] at hm
          calc L * r ^ (n - 1) ≤ (m + 1) * (2 * r) * r ^ (n - 1) := by gcongr
            _ = 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n) := by
              rw [mul_left_comm (2 ^ (n + 1) : ℝ), h2, hrn]
              ring
      _ = 2 ^ (n + 1) * ∑ j ∈ Finset.range (m + 1), μ (ball (c j) (r / 2)) := by
          simp only [addHaar_ball μ _ (by positivity : 0 ≤ r / 2), Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
          push_cast
          rw [ENNReal.ofReal_add (by positivity) zero_le_one]
          simp [mul_assoc, n]
      _ = 2 ^ (n + 1) * μ (⋃ j ∈ Finset.range (m + 1), ball (c j) (r / 2)) := by
          rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball]
      _ ≤ 2 ^ (n + 1) * μ s := by
          gcongr
          exact iUnion₂_subset hsub

open Function
open scoped Pointwise

/-- Two convex sets in a finite-dimensional real normed space whose interiors are disjoint meet in
a null set for every additive Haar measure, since each differs from its interior by a subset of
its null frontier. The sets need not be closed, bounded or full-dimensional. -/
theorem Convex.aedisjoint_of_disjoint_interior (hs : Convex ℝ s) {t : Set E} (ht : Convex ℝ t)
    (h : Disjoint (interior s) (interior t)) : AEDisjoint μ s t :=
  h.aedisjoint.congr (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ)).symm
    (interior_ae_eq_of_null_frontier (ht.addHaar_frontier μ)).symm

namespace TauCeti

/-- **Unions of convex sets with disjoint interiors.** If every interior of a member of the
countable family `A` is disjoint from every interior of a member of the countable family `B`, and
all members are convex, then the unions `⋃ i, A i` and `⋃ j, B j` meet in a null set for every
additive Haar measure. The unions need not be convex, and the members need not be closed or
bounded. -/
theorem aedisjoint_iUnion_of_convex {ι κ : Sort*} [Countable ι] [Countable κ] {A : ι → Set E}
    {B : κ → Set E} (hA : ∀ i, Convex ℝ (A i)) (hB : ∀ j, Convex ℝ (B j))
    (h : ∀ i j, Disjoint (interior (A i)) (interior (B j))) :
    AEDisjoint μ (⋃ i, A i) (⋃ j, B j) :=
  AEDisjoint.iUnion_left_iff.2 fun i ↦ AEDisjoint.iUnion_right_iff.2 fun j ↦
    (hA i).aedisjoint_of_disjoint_interior (hB j) (h i j)

/-- **Additivity over convex sets with disjoint interiors.** For a countable family of convex
sets whose interiors are pairwise disjoint, the additive Haar measure of the union is the sum of
the measures of the members, although the members may share boundary points. -/
theorem addHaar_iUnion_of_convex {ι : Type*} [Countable ι] {A : ι → Set E}
    (hA : ∀ i, Convex ℝ (A i)) (h : Pairwise (Disjoint on fun i ↦ interior (A i))) :
    μ (⋃ i, A i) = ∑' i, μ (A i) :=
  measure_iUnion₀ (fun _ _ hij ↦ (hA _).aedisjoint_of_disjoint_interior (hA _) (h hij))
    fun i ↦ (hA i).nullMeasurableSet μ

end TauCeti

/-- **Volume of interior-disjoint translates.** If the translates `v i +ᵥ interior K` of the
interior of a convex set `K` are pairwise disjoint, then the union of the finitely many translates
`v i +ᵥ K` has `card ι` times the additive Haar measure of `K`. The translates may share boundary
points, and `K` need not be closed, bounded or full-dimensional. -/
theorem Convex.addHaar_iUnion_vadd {K : Set E} (hK : Convex ℝ K) {ι : Type*} [Fintype ι]
    {v : ι → E} (h : Pairwise (Disjoint on fun i ↦ v i +ᵥ interior K)) :
    μ (⋃ i, v i +ᵥ K) = Fintype.card ι * μ K := by
  first
  | rw [TauCeti.addHaar_iUnion_of_convex (fun i ↦ hK.vadd (v i))
      (by simpa only [interior_vadd] using h)]
    simp

open Bornology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ] {s : Set E}

/-- A convex set with nonempty interior has finite Haar measure if and only if it is bounded.
The interior hypothesis is essential: an unbounded proper subspace has zero ambient measure. -/
theorem isBounded_iff_measure_ne_top_of_convex (hs : Convex ℝ s)
    (hi : (interior s).Nonempty) : IsBounded s ↔ μ s ≠ ∞ := by
  first
  | refine ⟨fun hb ↦ hb.measure_lt_top.ne, fun hfin ↦ ?_⟩
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact (Set.toFinite s).isBounded
    obtain ⟨x, hx⟩ := hi
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    have hunit : 0 < (μ (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_ne_top
    have hcoeff : 0 < r ^ (finrank ℝ E - 1) * (μ (ball (0 : E) 1)).toReal :=
      mul_pos (pow_pos hr _) hunit
    refine (isBounded_iff_subset_closedBall x).2
      ⟨(2 ^ (finrank ℝ E + 1) * (μ s).toReal) /
        (r ^ (finrank ℝ E - 1) * (μ (ball (0 : E) 1)).toReal), fun y hy ↦ ?_⟩
    rw [mem_closedBall, le_div_iff₀ hcoeff]
    have h := ENNReal.toReal_mono (by finiteness :
        (2 : ℝ≥0∞) ^ (finrank ℝ E + 1) * μ s ≠ ∞)
      (hs.ofReal_dist_mul_pow_mul_addHaar_ball_le hr hball hy)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal,
      dist_nonneg, le_of_lt hr, mul_assoc] using h

/-- Every positive finite-measure set that agrees almost everywhere with a convex set
has a compact convex representative with nonempty interior. In particular, this applies
to convex sets themselves. Equality is with respect to the given additive Haar measure. -/
theorem exists_isCompact_convex_ae_eq (hpos : 0 < μ s) (hfin : μ s ≠ ∞)
    (hc : ∃ C : Set E, Convex ℝ C ∧ s =ᵐ[μ] C) :
    ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ s =ᵐ[μ] K := by
  first
  | obtain ⟨C, hC, heq⟩ := hc
    have hvol : μ C = μ s := (measure_congr heq).symm
    have hi : (interior C).Nonempty := by
      by_contra hempty
      have hz : μ C = 0 := by
        rw [← measure_interior_of_null_frontier (hC.addHaar_frontier μ),
          Set.not_nonempty_iff_eq_empty.1 hempty, measure_empty]
      exact (hpos.ne' (hvol.symm.trans hz))
    have hb := (isBounded_iff_measure_ne_top_of_convex μ hC hi).2 (hvol.trans_ne hfin)
    exact ⟨closure C, isCompact_of_isClosed_isBounded isClosed_closure hb.closure, hC.closure,
      hi.mono (interior_mono subset_closure),
      heq.trans (closure_ae_eq_of_null_frontier (hC.addHaar_frontier μ)).symm⟩

end MeasureTheory.Measure
end -- closes the original EOF section from source line 50
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Convex/Measure.lean -/

/- BEGIN SOURCE: VolumePolynomials/BodyNormalization.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# Uniform normalization of actual realizing tuples

This is a geometric compactness normalization. Its radius depends only on the
ambient dimension. It is deliberately distinct from the explicit numerical
radius needed by the paper's computable grid construction.
-/

noncomputable section
open Set MeasureTheory Finset Metric
open scoped Pointwise BigOperators

namespace VolumePolynomials

theorem affine_image_eq_translate_linear_image {d : ℕ}
    (T : Space d ≃ᵃ[ℝ] Space d) (K : Body d) :
    T '' (K : Set (Space d)) =
      (translateBody (T 0) (mapBody T.linear.toContinuousLinearEquiv.toContinuousLinearMap K) :
        Set (Space d)) := by
  first
  | ext y
    simp only [coe_translateBody, coe_mapBody, Set.mem_vadd_set]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨T.linear x, ⟨x, hx, rfl⟩, ?_⟩
      simpa only [vadd_eq_add, add_zero, add_comm] using (T.map_vadd 0 x).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change T x = T 0 + T.linear x
      simpa only [vadd_eq_add, add_zero, add_comm] using T.map_vadd 0 x

theorem bodyVolume_affine_image {d : ℕ} (T : Space d ≃ᵃ[ℝ] Space d) (K : Body d) :
    volume.real (T '' (K : Set (Space d))) =
      |LinearMap.det T.linear.toLinearMap| * bodyVolume K := by
  first
  | rw [affine_image_eq_translate_linear_image]
    change bodyVolume (translateBody _ (mapBody _ K)) = _
    rw [bodyVolume_translate, bodyVolume_map]
    rfl

/-- Every total-volume-one realization admits independently translated bodies
and a common linear volume normalization inside a fixed ball. No coefficient
positivity or polynomial-existence assertion is used as an assumption. -/
theorem exists_uniform_normalization (d : ℕ) (hd : 0 < d) :
    ∃ R > 0, ∀ (n : ℕ) (K : Fin n → Body d) (c : Coefficients n d),
      Realizes K c → (∑ α, c α) = 1 →
      ∃ L : Fin n → Body d, Realizes L c ∧
        ∀ i, (0 : Space d) ∈ L i ∧ (L i : Set (Space d)) ⊆ closedBall 0 R := by
  first
  | classical
    obtain ⟨r, hr, hnormal⟩ :=
      TauCeti.exists_affineEquiv_ball_subset_image_subset_ball (Space d)
    let m : ℝ := volume.real (ball (0 : Space d) r)
    have hm : 0 < m := ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_ne_top
    let q : ℝ := m ^ (-((d : ℝ)⁻¹))
    have hq : 0 < q := Real.rpow_pos_of_pos hm _
    refine ⟨2 * q, mul_pos zero_lt_two hq, ?_⟩
    intro n K c hK hc
    let S : Body d := ∑ i, K i
    have hSvol : bodyVolume S = 1 := hK.sum_coefficients.symm.trans hc
    have hSpos : 0 < volume (S : Set (Space d)) := by
      first
      | have ht : 0 < (volume (S : Set (Space d))).toReal := by
          change 0 < bodyVolume S
          rw [hSvol]
          exact zero_lt_one
        exact (ENNReal.toReal_pos_iff.mp ht).1
    obtain ⟨T, hsmall, hlarge⟩ := hnormal (S : Set (Space d)) S.convex S.isBounded
      ((S.convex.addHaar_pos_iff_interior_nonempty (μ := volume)).mp hSpos)
    let f : Space d →L[ℝ] Space d := T.linear.toContinuousLinearEquiv.toContinuousLinearMap
    let D : ℝ := |LinearMap.det f.toLinearMap|
    have hTD : volume.real (T '' (S : Set (Space d))) = D := by
      first
      | rw [bodyVolume_affine_image, hSvol, mul_one]
        rfl
    have hmD : m ≤ D := by
      first
      | rw [← hTD]
        exact measureReal_mono hsmall (by
          rw [affine_image_eq_translate_linear_image]
          exact (translateBody (T 0) (mapBody f S)).isCompact.measure_lt_top.ne)
    have hD : 0 < D := hm.trans_le hmD
    let a : ℝ := D ^ (-((d : ℝ)⁻¹))
    have ha : 0 < a := Real.rpow_pos_of_pos hD _
    have haq : a ≤ q := Real.rpow_le_rpow_of_nonpos hm hmD
      (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg d)))
    have hapow : a ^ d = D⁻¹ := by
      first
      | dsimp [a]
        rw [Real.rpow_neg hD.le, inv_pow, Real.rpow_inv_natCast_pow hD.le hd.ne']
    choose p hp using fun i => (K i).nonempty
    let P : Fin n → Body d := fun i => translateBody (-p i) (K i)
    have hP0 : ∀ i, (0 : Space d) ∈ P i := by
      first
      | intro i
        simpa [P, mem_translateBody] using hp i
    have hpsum : (∑ i, p i) ∈ S := by
      first
      | exact (mem_sum_body K _).mpr ⟨p, hp, rfl⟩
    have hPsum : ∑ i, P i = translateBody (-(∑ i, p i)) S := by
      first
      | simpa only [weightedSum_one, one_smul, Finset.sum_neg_distrib, P, S] using
          weightedSum_translate K (fun i => -p i) (fun _ => 1)
    have hfnorm : ∀ u ∈ (∑ i, P i : Body d), ‖f u‖ < 2 := by
      first
      | intro u hu
        rw [hPsum, mem_translateBody, sub_neg_eq_add] at hu
        have h₁ := hlarge (Set.mem_image_of_mem T hu)
        have h₂ := hlarge (Set.mem_image_of_mem T hpsum)
        rw [mem_ball_zero_iff] at h₁ h₂
        have hfu : f u = T (u + ∑ i, p i) - T (∑ i, p i) := by
          apply eq_sub_iff_add_eq.mpr
          change T.linear u + T (∑ i, p i) = T (u + ∑ i, p i)
          simpa only [vadd_eq_add] using (T.map_vadd (∑ i, p i) u).symm
        rw [hfu]
        exact (norm_sub_le _ _).trans_lt (by linarith)
    let L : Fin n → Body d := fun i => a • mapBody f (P i)
    have hreal : Realizes L c := by
      first
      | have h := ((hK.translate (fun i => -p i)).map f).dilate ha.le
        have hscale : a ^ d • (D • c) = c := by
          rw [smul_smul, hapow, inv_mul_cancel₀ hD.ne', one_smul]
        change Realizes L (a ^ d • (D • c)) at h
        rwa [hscale] at h
    refine ⟨L, hreal, fun i => ⟨?_, ?_⟩⟩
    · change (0 : Space d) ∈ a • (mapBody f (P i) : Set (Space d))
      exact ⟨0, ⟨0, hP0 i, map_zero f⟩, smul_zero _⟩
    · rintro y ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha.le]
      have huS := body_le_sum_of_zero_mem P hP0 i hu
      have hbound := hfnorm u huS
      calc
        a * ‖f u‖ ≤ a * 2 := mul_le_mul_of_nonneg_left hbound.le ha.le
        _ ≤ q * 2 := mul_le_mul_of_nonneg_right haq zero_le_two
        _ = 2 * q := mul_comm _ _

end VolumePolynomials
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BodyNormalization.lean -/

/- BEGIN SOURCE: VolumePolynomials/ClosedVolumeLocus.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# Closedness of the literal volume-polynomial realization locus

The argument includes zero-volume limits. Compactness is used for tuples with
normalized total volume, and geometric monotonicity controls the zero stratum.
No general mixed-volume or coefficient-positivity theorem is assumed.
-/

noncomputable section
open Set MeasureTheory Finset Metric Filter Topology
open scoped Pointwise BigOperators

namespace VolumePolynomials

theorem continuous_coefficientSum (n d : ℕ) :
    Continuous (fun c : Coefficients n d => ∑ α, c α) := by fun_prop

theorem normalized_mem_boundedLocus {d : ℕ} (hd : 0 < d) {R : ℝ}
    (hR : ∀ (n : ℕ) (K : Fin n → Body d) (c : Coefficients n d),
      Realizes K c → (∑ α, c α) = 1 →
      ∃ L : Fin n → Body d, Realizes L c ∧
        ∀ i, (0 : Space d) ∈ L i ∧ (L i : Set (Space d)) ⊆ closedBall 0 R)
    {n : ℕ} {c : Coefficients n d} (hc : c ∈ VolumeLocus n d)
    (hs : 0 < ∑ α, c α) :
    (∑ α, c α)⁻¹ • c ∈ boundedVolumeLocus n d (closedBall 0 R) := by
  first
  | have hmem := smul_mem_volumeLocus hd hc (inv_nonneg.mpr hs.le)
    obtain ⟨K, hK⟩ := hmem
    have hsum : ∑ α, ((∑ β, c β)⁻¹ • c) α = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    obtain ⟨L, hL, hbound⟩ := hR n K _ hK hsum
    exact ⟨L, hbound, hL⟩

/-- The realization locus for arbitrary compact convex bodies is closed in the
full finite-dimensional coefficient space, in every positive dimension. -/
theorem isClosed_volumeLocus (n d : ℕ) (hd : 0 < d) : IsClosed (VolumeLocus n d) := by
  first
  | obtain ⟨R, hRpos, hR⟩ := exists_uniform_normalization d hd
    have hcompact := isCompact_boundedVolumeLocus n d (isCompact_closedBall (0 : Space d) R)
    apply IsSeqClosed.isClosed
    intro u c hu huc
    have hsum : Tendsto (fun k => ∑ α, u k α) atTop (𝓝 (∑ α, c α)) :=
      (continuous_coefficientSum n d).continuousAt.tendsto.comp huc
    have hsum_nonneg : 0 ≤ ∑ α, c α := by
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds hsum
      intro k
      obtain ⟨K, hK⟩ := hu k
      exact hK.sum_coefficients_nonneg
    by_cases hs0 : (∑ α, c α) = 0
    · have hc0 : c = 0 := by
        apply coefficients_eq_of_evaluate_nonneg
        intro t ht
        have heval : Tendsto (fun k => evaluate (u k) t) atTop (𝓝 (evaluate c t)) :=
          (continuous_evaluate t).continuousAt.tendsto.comp huc
        have hlow : 0 ≤ evaluate c t := by
          apply le_of_tendsto_of_tendsto' tendsto_const_nhds heval
          intro k
          obtain ⟨K, hK⟩ := hu k
          exact hK.evaluate_nonneg ht
        have hupp : evaluate c t ≤ (1 + ∑ i, t i) ^ d * ∑ α, c α := by
          apply le_of_tendsto_of_tendsto' heval (tendsto_const_nhds.mul hsum)
          intro k
          obtain ⟨K, hK⟩ := hu k
          exact hK.evaluate_le_sum t ht
        rw [hs0, mul_zero] at hupp
        simpa [evaluate] using le_antisymm hupp hlow
      rw [hc0]
      exact zero_mem_volumeLocus hd
    · have hspos : 0 < ∑ α, c α := lt_of_le_of_ne hsum_nonneg (Ne.symm hs0)
      have hevent : ∀ᶠ k in atTop, 0 < ∑ α, u k α := hsum.eventually_const_lt hspos
      have hnorm : Tendsto (fun k => (∑ α, u k α)⁻¹ • u k) atTop
          (𝓝 ((∑ α, c α)⁻¹ • c)) := (hsum.inv₀ hs0).smul huc
      have hnormalized : (∑ α, c α)⁻¹ • c ∈ boundedVolumeLocus n d (closedBall 0 R) := by
        apply hcompact.isClosed.mem_of_tendsto hnorm
        filter_upwards [hevent] with k hk
        exact normalized_mem_boundedLocus hd hR (hu k) hk
      have hmem := smul_mem_volumeLocus hd
        (boundedVolumeLocus_subset n d _ hnormalized) hspos.le
      simpa only [smul_smul, mul_inv_cancel₀ hs0, one_smul] using hmem

end VolumePolynomials
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/ClosedVolumeLocus.lean -/

/- BEGIN SOURCE: TauCeti/Data/List/PermanencesMinusVariations.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Permanences minus variations with zero gaps

`List.permanencesMinusVariations` is the integer-valued sign statistic used in
signed subresultant formulas for Cauchy indices. Leading and trailing zeros are
ignored. Two consecutive nonzero entries with `k` intervening zeros contribute
`(-1) ^ (Nat.choose k 2) * sign(a) * sign(b)` when `k` is even, and zero otherwise.
In particular, interior zeros cannot simply be deleted.

The zero-gap recursion characterizes the statistic, and sign-preserving and
sign-reversing maps preserve it; in particular, so does scaling every entry by a
nonzero constant. For a list without zeros it is the number of
adjacent pairs minus twice Mathlib's `List.signVariations`.

## References

S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*,
second edition, Chapter 4 (permanences minus variations of signed subresultants).
-/

public section

namespace TauCeti

private def gapWeight (k : ℕ) : ℤ :=
  if Even k then (-1) ^ (Nat.choose k 2) else 0

private def pmvAux (a : SignType) (k : ℕ) : List SignType → ℤ
  | [] => 0
  | b :: l => if b = 0 then pmvAux a (k + 1) l
    else gapWeight k * (a : ℤ) * (b : ℤ) + pmvAux b 0 l

private theorem pmvAux_zero (k : ℕ) (l : List SignType) :
    pmvAux 0 k l = pmvAux 0 0 l := by
  induction l generalizing k with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = 0
    · simp [pmvAux, hb, ih]
    · simp [pmvAux, hb]

private theorem pmvAux_replicate (a : SignType) (k n : ℕ) :
    pmvAux a k (List.replicate n 0) = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pmvAux, ih]

private theorem pmvAux_replicate_append (a : SignType) (k n : ℕ) (l : List SignType) :
    pmvAux a k (List.replicate n 0 ++ l) = pmvAux a (k + n) l := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, pmvAux, ite_true, ih]
    exact congrArg (fun t => pmvAux a t l) (by omega)

/-- Sum over consecutive nonzero entries, retaining the parity and length of
each intervening zero gap. Leading and trailing zeros contribute nothing. -/
def _root_.List.permanencesMinusVariations {R : Type*} [Zero R] [LinearOrder R]
    (l : List R) : ℤ := pmvAux 0 0 (l.map SignType.sign)

variable {R S : Type*} [Zero R] [LinearOrder R] [Zero S] [LinearOrder S]

@[simp] theorem _root_.List.permanencesMinusVariations_nil :
    ([] : List R).permanencesMinusVariations = 0 := (rfl)

@[simp] theorem _root_.List.permanencesMinusVariations_zero_cons (l : List R) :
    (0 :: l).permanencesMinusVariations = l.permanencesMinusVariations := by
  simp [List.permanencesMinusVariations, pmvAux, pmvAux_zero]

@[simp] theorem _root_.List.permanencesMinusVariations_singleton (a : R) :
    [a].permanencesMinusVariations = 0 := by
  simp [List.permanencesMinusVariations, pmvAux]

@[simp] theorem _root_.List.permanencesMinusVariations_replicate_zero (n : ℕ) :
    (List.replicate n (0 : R)).permanencesMinusVariations = 0 := by
  simp [List.permanencesMinusVariations, pmvAux_replicate]

/-- A prefix of zeros is ignored. -/
@[simp] theorem _root_.List.permanencesMinusVariations_replicate_zero_append
    (n : ℕ) (l : List R) :
    (List.replicate n 0 ++ l).permanencesMinusVariations =
      l.permanencesMinusVariations := by
  simp [List.permanencesMinusVariations, pmvAux_replicate_append, pmvAux_zero]

private theorem pmvAux_append_replicate (a : SignType) (k n : ℕ) (l : List SignType) :
    pmvAux a k (l ++ List.replicate n 0) = pmvAux a k l := by
  induction l generalizing a k with
  | nil => simp [pmvAux, pmvAux_replicate]
  | cons b l ih => simp [pmvAux, ih]

/-- A suffix of zeros is ignored. -/
@[simp] theorem _root_.List.permanencesMinusVariations_append_replicate_zero
    (l : List R) (n : ℕ) :
    (l ++ List.replicate n 0).permanencesMinusVariations =
      l.permanencesMinusVariations := by
  simp [List.permanencesMinusVariations, pmvAux_append_replicate]

/-- A list with only its head possibly nonzero has no adjacent nonzero pair. -/
@[simp] theorem _root_.List.permanencesMinusVariations_cons_replicate_zero
    (a : R) (n : ℕ) : (a :: List.replicate n 0).permanencesMinusVariations = 0 := by
  simpa using List.permanencesMinusVariations_append_replicate_zero [a] n

/-- Recursion across a zero gap ending at a nonzero entry. This also specifies
the sign correction for even gaps and the cancellation for odd gaps. -/
theorem _root_.List.permanencesMinusVariations_cons_replicate_zero_append
    {a b : R} (hb : b ≠ 0) (k : ℕ) (l : List R) :
    (a :: (List.replicate k 0 ++ b :: l)).permanencesMinusVariations =
      (if Even k then (-1 : ℤ) ^ (Nat.choose k 2) *
        (SignType.sign a : ℤ) * (SignType.sign b : ℤ) else 0) +
      (b :: l).permanencesMinusVariations := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [List.permanencesMinusVariations, pmvAux, ha, hb,
      pmvAux_replicate_append, gapWeight]

/-- Without an intervening zero, an adjacent pair contributes the product of
its signs. -/
theorem _root_.List.permanencesMinusVariations_cons_cons {a b : R}
    (hb : b ≠ 0) (l : List R) :
    (a :: b :: l).permanencesMinusVariations =
      (SignType.sign a : ℤ) * (SignType.sign b : ℤ) +
        (b :: l).permanencesMinusVariations := by
  simpa using List.permanencesMinusVariations_cons_replicate_zero_append hb 0 l

private theorem pmvAux_append_cons (s a : SignType) (ha : a ≠ 0) (k : ℕ)
    (l m : List SignType) :
    pmvAux s k (l ++ a :: m) = pmvAux s k (l ++ [a]) + pmvAux a 0 m := by
  induction l generalizing s k with
  | nil => simp [pmvAux, ha]
  | cons b l ih =>
    simp only [List.cons_append, pmvAux, ih]
    split_ifs <;> omega

/-- Joining two blocks whose boundary entries are nonzero adds precisely the
contribution of the intervening zero gap to their separate statistics. -/
theorem _root_.List.permanencesMinusVariations_append_replicate_zero_cons
    (l m : List R) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ) :
    (l ++ a :: (List.replicate k 0 ++ b :: m)).permanencesMinusVariations =
      (l ++ [a]).permanencesMinusVariations +
        (if Even k then (-1 : ℤ) ^ (Nat.choose k 2) *
          (SignType.sign a : ℤ) * (SignType.sign b : ℤ) else 0) +
        (b :: m).permanencesMinusVariations := by
  simp only [List.permanencesMinusVariations, List.map_append, List.map_cons,
    List.map_replicate, sign_zero, List.map_nil]
  rw [pmvAux_append_cons _ _ (sign_ne_zero.mpr ha)]
  simp [pmvAux_replicate_append, pmvAux, hb, gapWeight, add_assoc]

/-- The statistic depends only on the ordered list of signs, including zeros. -/
theorem _root_.List.permanencesMinusVariations_congr {l : List R} {m : List S}
    (h : l.map SignType.sign = m.map SignType.sign) :
    l.permanencesMinusVariations = m.permanencesMinusVariations := by
  simp only [List.permanencesMinusVariations, h]

/-- Sign-preserving maps preserve permanences minus variations. -/
theorem _root_.List.permanencesMinusVariations_map {f : R → S}
    (hf : ∀ x, SignType.sign (f x) = SignType.sign x) (l : List R) :
    (l.map f).permanencesMinusVariations = l.permanencesMinusVariations := by
  apply List.permanencesMinusVariations_congr
  simp only [List.map_map]
  exact List.map_congr_left fun x _ => hf x

@[simp] theorem _root_.List.permanencesMinusVariations_map_sign (l : List R) :
    (l.map SignType.sign).permanencesMinusVariations = l.permanencesMinusVariations := by
  apply List.permanencesMinusVariations_map
  intro x
  cases SignType.sign x <;> decide

private theorem pmvAux_neg (a : SignType) (k : ℕ) (l : List SignType) :
    pmvAux (-a) k (l.map (- ·)) = pmvAux a k l := by
  induction l generalizing a k with
  | nil => rfl
  | cons b l ih => simp [pmvAux, ih]

/-- Reversing every sign preserves the products of consecutive nonzero signs. -/
theorem _root_.List.permanencesMinusVariations_map_of_sign_eq_neg {f : R → S}
    (hf : ∀ x, SignType.sign (f x) = -SignType.sign x) (l : List R) :
    (l.map f).permanencesMinusVariations = l.permanencesMinusVariations := by
  have h : (l.map f).map SignType.sign = (l.map SignType.sign).map (- ·) := by
    simp only [List.map_map]
    exact List.map_congr_left fun x _ => hf x
  simp only [List.permanencesMinusVariations, h]
  simpa using pmvAux_neg 0 0 (l.map SignType.sign)

/-- Multiplying every entry by a nonzero constant preserves permanences minus
variations. -/
@[simp] theorem _root_.List.permanencesMinusVariations_map_mul_left {K : Type*} [Ring K]
    [LinearOrder K] [IsStrictOrderedRing K] {c : K} (hc : c ≠ 0) (l : List K) :
    (l.map (c * ·)).permanencesMinusVariations = l.permanencesMinusVariations := by
  rcases hc.lt_or_gt with hc | hc
  · exact List.permanencesMinusVariations_map_of_sign_eq_neg
      (fun x => by simp [sign_mul, sign_neg hc]) l
  · exact List.permanencesMinusVariations_map (fun x => by simp [sign_mul, sign_pos hc]) l

/-- On a list with no zeros, permanences minus variations is the number of
adjacent pairs minus twice the number of sign changes. -/
theorem _root_.List.permanencesMinusVariations_eq_length_sub_two_mul_signVariations
    (l : List R) (h : ∀ a ∈ l, a ≠ 0) :
    l.permanencesMinusVariations = ((l.length - 1 : ℕ) : ℤ) - 2 * l.signVariations := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have ha := h a (by simp)
      have hb := h b (by simp)
      have ht : ∀ x ∈ b :: l, x ≠ 0 := fun x hx => h x (by simp [hx])
      rw [List.permanencesMinusVariations_cons_cons hb,
        List.signVariations_cons_cons_of_ne_zero _ ha hb, ih ht]
      have hs : (SignType.sign a : ℤ) * (SignType.sign b : ℤ) =
          1 - 2 * (if SignType.sign a = SignType.sign b then (0 : ℤ) else 1) := by
        have ha' := sign_ne_zero.mpr ha
        have hb' := sign_ne_zero.mpr hb
        revert ha' hb'
        cases SignType.sign a <;> cases SignType.sign b <;> decide
      simp only [hs, List.length_cons, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one, Nat.cast_ite, Nat.cast_zero]
      omega

end TauCeti
end -- closes the original EOF section from source line 30
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/List/PermanencesMinusVariations.lean -/

/- BEGIN SOURCE: TauCeti/Data/Set/Lattice.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Sets cut out by conditions on a tuple of values

A set defined by a condition `Φ` on the tuple of values of a family of functions is the union,
over the tuples satisfying `Φ`, of the fibres of the family over those tuples.

## Main results

* `TauCeti.setOf_apply_eq_biUnion_iInter`:
  `{x | Φ (g · x)} = ⋃ ε ∈ {ε | Φ ε}, ⋂ i, {x | g i x = ε i}`.
-/

public section

open Set

namespace TauCeti

/-- The set of points where a family of functions `g i` satisfies a condition `Φ` on its tuple of
values is the union, over the tuples `ε` satisfying `Φ`, of the sets where `g i = ε i` for all
`i`. -/
theorem setOf_apply_eq_biUnion_iInter {α β ι : Type*} (g : ι → α → β) (Φ : (ι → β) → Prop) :
    {x | Φ fun i => g i x} = ⋃ ε ∈ {ε | Φ ε}, ⋂ i, {x | g i x = ε i} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨ε, hε, h⟩ => (funext h).symm ▸ hε⟩

end TauCeti
end -- closes the original EOF section from source line 22
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/Set/Lattice.lean -/

/- BEGIN SOURCE: TauCeti/MeasureTheory/SetAlgebra.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Algebras of sets generated by sign conditions

Given a class of functions `α → R`, consider the algebra of sets generated by their zero sets
`{x | f x = 0}` and positivity sets `{x | 0 < f x}`. Every member of it is described by a condition
on the signs of finitely many functions of the class.

## Main results

* `TauCeti.exists_eq_setOf_sign_of_mem_generateSetAlgebra`: the sign-condition normal form.
* `MeasureTheory.IsSetAlgebra.preimage`: the sets whose preimages under a fixed map lie in an
  algebra of sets form an algebra of sets.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- **Sign-condition normal form.** Every member of the algebra of sets generated by the zero sets
and the positivity sets of the functions `f : α → R` satisfying `P` is described by a condition on
the signs of finitely many functions satisfying `P`. -/
theorem exists_eq_setOf_sign_of_mem_generateSetAlgebra {α R : Type*} [Zero R] [LinearOrder R]
    {P : (α → R) → Prop} {t : Set α}
    (ht : t ∈ generateSetAlgebra ({t | ∃ f, P f ∧ t = {x | f x = 0}} ∪
      {t | ∃ f, P f ∧ t = {x | 0 < f x}})) :
    ∃ (m : ℕ) (f : Fin m → α → R), (∀ i, P (f i)) ∧
      ∃ Φ : (Fin m → SignType) → Prop, t = {x | Φ fun i => SignType.sign (f i x)} := by
  induction ht using generateSetAlgebra_induction with
  | base u hu =>
    rcases hu with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
    · exact ⟨1, fun _ => f, fun _ => hf, fun ε => ε 0 = 0, by simp⟩
    · exact ⟨1, fun _ => f, fun _ => hf, fun ε => ε 0 = 1, by simp [sign_eq_one_iff]⟩
  | empty => exact ⟨0, Fin.elim0, fun i => i.elim0, fun _ => False, by simp⟩
  | compl u _ ih =>
    obtain ⟨m, f, hf, Φ, rfl⟩ := ih
    exact ⟨m, f, hf, fun ε => ¬Φ ε, compl_ofPred _⟩
  | union u v _ _ ihu ihv =>
    obtain ⟨m, f, hf, Φ, rfl⟩ := ihu
    obtain ⟨m', f', hf', Φ', rfl⟩ := ihv
    refine ⟨m + m', Fin.append f f', Fin.addCases (by simpa using hf) (by simpa using hf'),
      fun ε => Φ (fun i => ε (Fin.castAdd m' i)) ∨ Φ' (fun i => ε (Fin.natAdd m i)), ?_⟩
    ext x
    simp

end TauCeti

namespace MeasureTheory.IsSetAlgebra

/-- The sets whose preimages under a map `g` lie in an algebra of sets form an algebra of sets.
Combined with `IsSetAlgebra.generateSetAlgebra_subset`, this shows that a preimage of a member of
a generated algebra lies in a given algebra once the preimages of the generators do. -/
theorem preimage {α β : Type*} {𝒜 : Set (Set β)} (h𝒜 : IsSetAlgebra 𝒜) (g : β → α) :
    IsSetAlgebra {t : Set α | g ⁻¹' t ∈ 𝒜} where
  empty_mem := h𝒜.empty_mem
  compl_mem _ ht := h𝒜.compl_mem ht
  union_mem _ _ ht ht' := h𝒜.union_mem ht ht'

end MeasureTheory.IsSetAlgebra
end -- closes the original EOF section from source line 25
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/MeasureTheory/SetAlgebra.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Semialgebraic sets

A subset of `σ → R`, for a commutative ring `R` with a chosen linear order, is *semialgebraic* when
it is a finite Boolean combination of polynomial zero sets `{x | p(x) = 0}` and positivity sets
`{x | 0 < p(x)}`. We define `TauCeti.IsSemialgebraic` as membership in the algebra of sets
(`MeasureTheory.generateSetAlgebra`) generated by these basic sets. This is the intrinsic,
quantifier-free definition. When `R` is a real closed field, closure under coordinate projection is
the Tarski–Seidenberg theorem, a consequence of cylindrical algebraic decomposition; projection
closure is not built into the definition.

Every closure property proved here follows directly from the definition:

* the Boolean operations, including finite unions and intersections;
* every polynomial sign condition, such as `{x | p(x) ≤ q(x)}` or `{x | sign p(x) = ε}`;
* any condition on the signs of finitely many polynomials
  (`TauCeti.isSemialgebraic_setOf_sign_eval`), in particular a prescribed permanences minus
  variations of their values (`TauCeti.isSemialgebraic_setOf_permanencesMinusVariations_eval`);
* the vanishing of a prescribed set of coefficients of a polynomial family
  `P : Polynomial (MvPolynomial σ R)` (`TauCeti.isSemialgebraic_setOf_forall_coeff_eq_zero`);
* inverse images under polynomial maps (`TauCeti.IsSemialgebraic.preimage_eval`), and hence
  under changes of coordinates, in particular coordinate permutations;
* products, in the form `σ ⊕ τ → R` and in the form `Fin (m + n) → R`;
* the sections `{x : Fin n → R | Fin.cons t x ∈ s}` and `{y : Fin 1 → R | Fin.cons (y 0) x ∈ s}`
  of a subset of `Fin (n + 1) → R`, which are the horizontal and vertical slices of a cylinder
  over `Fin n → R` with distinguished coordinate `0`; the vertical slice is a subset of
  `Fin 1 → R`, the one-coordinate space of the definition.

Conversely, every semialgebraic set is described by a condition on the signs of finitely many
polynomials (`TauCeti.IsSemialgebraic.exists_eq_setOf_sign_eval`), and so membership in it depends
on only finitely many coordinates (`TauCeti.IsSemialgebraic.exists_finset_mem_iff_of_eqOn`).

Closure under projection is recorded as the property `TauCeti.HasSemialgebraicProjections R` of the
ordered ring `R`, with field `TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail`.
Its consequences, such as quantifier elimination and the image and composition laws of
semialgebraic functions, are stated under this assumption.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Chapter 2, for semi-algebraic sets.

The generated algebra of sets is Mathlib's `MeasureTheory.generateSetAlgebra`, from
`Mathlib/MeasureTheory/SetAlgebra.lean` by Etienne Marion.
-/

public section

open MvPolynomial MeasureTheory Set

namespace TauCeti

variable {σ τ R : Type*} [CommRing R] [LinearOrder R]

/-- A set `s ⊆ σ → R` is *semialgebraic* if it belongs to the algebra of sets (closed under
complements and finite unions) generated by the polynomial zero sets `{x | p(x) = 0}` and the
positivity sets `{x | 0 < p(x)}`, for `p : MvPolynomial σ R`. -/
def IsSemialgebraic (s : Set (σ → R)) : Prop :=
  s ∈ generateSetAlgebra
    (range (fun p : MvPolynomial σ R => {x | eval x p = 0}) ∪
      range (fun p : MvPolynomial σ R => {x | 0 < eval x p}))

/-- A set is semialgebraic if and only if it belongs to the algebra of sets generated by the
polynomial zero sets and the polynomial positivity sets. -/
theorem isSemialgebraic_def {s : Set (σ → R)} :
    IsSemialgebraic s ↔ s ∈ generateSetAlgebra
      (range (fun p : MvPolynomial σ R => {x | eval x p = 0}) ∪
        range (fun p : MvPolynomial σ R => {x | 0 < eval x p})) :=
  Iff.rfl

/-- The zero set of a polynomial is semialgebraic. -/
theorem isSemialgebraic_eval_eq_zero (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p = 0} :=
  self_subset_generateSetAlgebra (Or.inl ⟨p, rfl⟩)

/-- The positivity set of a polynomial is semialgebraic. -/
theorem isSemialgebraic_eval_pos (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | 0 < eval x p} :=
  self_subset_generateSetAlgebra (Or.inr ⟨p, rfl⟩)

/-- The semialgebraic sets form an algebra of sets. -/
theorem isSetAlgebra_setOf_isSemialgebraic :
    IsSetAlgebra {s : Set (σ → R) | IsSemialgebraic s} :=
  isSetAlgebra_generateSetAlgebra

/-- The semialgebraic sets form the smallest algebra of sets containing every polynomial zero set
and every polynomial positivity set. -/
theorem setOf_isSemialgebraic_subset {ℬ : Set (Set (σ → R))} (hℬ : IsSetAlgebra ℬ)
    (eq_zero : ∀ p : MvPolynomial σ R, {x | eval x p = 0} ∈ ℬ)
    (pos : ∀ p : MvPolynomial σ R, {x | 0 < eval x p} ∈ ℬ) :
    {s : Set (σ → R) | IsSemialgebraic s} ⊆ ℬ :=
  hℬ.generateSetAlgebra_subset <| union_subset (range_subset_iff.2 eq_zero)
    (range_subset_iff.2 pos)

/-- Induction principle for semialgebraic sets: a property of sets that holds for polynomial zero
sets, polynomial positivity sets and the empty set, and is preserved by complements and binary
unions, holds for every semialgebraic set. -/
@[elab_as_elim]
theorem IsSemialgebraic.induction {motive : Set (σ → R) → Prop}
    (eq_zero : ∀ p : MvPolynomial σ R, motive {x | eval x p = 0})
    (pos : ∀ p : MvPolynomial σ R, motive {x | 0 < eval x p})
    (empty : motive ∅) (compl : ∀ s, IsSemialgebraic s → motive s → motive sᶜ)
    (union : ∀ s t, IsSemialgebraic s → IsSemialgebraic t → motive s → motive t →
      motive (s ∪ t))
    {s : Set (σ → R)} (hs : IsSemialgebraic s) : motive s := by
  induction hs using generateSetAlgebra_induction with
  | base u hu => rcases hu with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> simp only [eq_zero, pos]
  | empty => exact empty
  | compl u hu ih => exact compl u hu ih
  | union u v hu hv ihu ihv => exact union u v hu hv ihu ihv

/-! ### Boolean operations -/

/-- The empty set is semialgebraic. -/
@[simp]
theorem isSemialgebraic_empty : IsSemialgebraic (∅ : Set (σ → R)) :=
  isSetAlgebra_setOf_isSemialgebraic.empty_mem

/-- The whole space is semialgebraic. -/
@[simp]
theorem isSemialgebraic_univ : IsSemialgebraic (univ : Set (σ → R)) :=
  isSetAlgebra_setOf_isSemialgebraic.univ_mem

/-- The complement of a semialgebraic set is semialgebraic. -/
theorem IsSemialgebraic.compl {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic sᶜ :=
  isSetAlgebra_setOf_isSemialgebraic.compl_mem hs

/-- A set whose complement is semialgebraic is semialgebraic. -/
theorem IsSemialgebraic.of_compl {s : Set (σ → R)} (hs : IsSemialgebraic sᶜ) :
    IsSemialgebraic s :=
  compl_compl s ▸ hs.compl

/-- The complement of a set is semialgebraic if and only if the set is. -/
@[simp]
theorem isSemialgebraic_compl_iff {s : Set (σ → R)} :
    IsSemialgebraic sᶜ ↔ IsSemialgebraic s :=
  ⟨.of_compl, .compl⟩

/-- The union of two semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.union {s t : Set (σ → R)} (hs : IsSemialgebraic s)
    (ht : IsSemialgebraic t) : IsSemialgebraic (s ∪ t) :=
  isSetAlgebra_setOf_isSemialgebraic.union_mem hs ht

/-- The intersection of two semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.inter {s t : Set (σ → R)} (hs : IsSemialgebraic s)
    (ht : IsSemialgebraic t) : IsSemialgebraic (s ∩ t) :=
  isSetAlgebra_setOf_isSemialgebraic.inter_mem hs ht

/-- The difference of two semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.sdiff {s t : Set (σ → R)} (hs : IsSemialgebraic s)
    (ht : IsSemialgebraic t) : IsSemialgebraic (s \ t) :=
  isSetAlgebra_setOf_isSemialgebraic.sdiff_mem hs ht

/-- A finite union of semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.biUnion {ι : Type*} {S : Set ι} (hS : S.Finite)
    {s : ι → Set (σ → R)} (hs : ∀ i ∈ S, IsSemialgebraic (s i)) :
    IsSemialgebraic (⋃ i ∈ S, s i) := by
  simpa using isSetAlgebra_setOf_isSemialgebraic.biUnion_mem hS.toFinset (by simpa using hs)

/-- A finite intersection of semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.biInter {ι : Type*} {S : Set ι} (hS : S.Finite)
    {s : ι → Set (σ → R)} (hs : ∀ i ∈ S, IsSemialgebraic (s i)) :
    IsSemialgebraic (⋂ i ∈ S, s i) := by
  simpa using isSetAlgebra_setOf_isSemialgebraic.biInter_mem hS.toFinset (by simpa using hs)

/-- A union of finitely many semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.iUnion {ι : Type*} [Finite ι] {s : ι → Set (σ → R)}
    (hs : ∀ i, IsSemialgebraic (s i)) : IsSemialgebraic (⋃ i, s i) := by
  simpa using IsSemialgebraic.biUnion finite_univ fun i _ => hs i

/-- An intersection of finitely many semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.iInter {ι : Type*} [Finite ι] {s : ι → Set (σ → R)}
    (hs : ∀ i, IsSemialgebraic (s i)) : IsSemialgebraic (⋂ i, s i) := by
  simpa using IsSemialgebraic.biInter finite_univ fun i _ => hs i

/-! ### Polynomial sign conditions -/

/-- The set where a polynomial does not vanish is semialgebraic. -/
theorem isSemialgebraic_eval_ne_zero (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p ≠ 0} := by
  simpa only [compl_ofPred] using (isSemialgebraic_eval_eq_zero p).compl

/-- The set where two polynomials agree is semialgebraic. -/
theorem isSemialgebraic_eval_eq (p q : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p = eval x q} := by
  simpa [sub_eq_zero] using isSemialgebraic_eval_eq_zero (p - q)

/-- The set where a polynomial is nonpositive is semialgebraic. -/
theorem isSemialgebraic_eval_nonpos (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p ≤ 0} := by
  simpa only [compl_ofPred, not_lt] using (isSemialgebraic_eval_pos p).compl

/-- The set where a polynomial is negative is semialgebraic. -/
theorem isSemialgebraic_eval_neg (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p < 0} := by
  convert ((isSemialgebraic_eval_eq_zero p).union (isSemialgebraic_eval_pos p)).compl using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or, not_lt]
  rw [lt_iff_le_and_ne]
  exact and_comm

/-- The set where a polynomial is nonnegative is semialgebraic. -/
theorem isSemialgebraic_eval_nonneg (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | 0 ≤ eval x p} := by
  simpa only [compl_ofPred, not_lt] using (isSemialgebraic_eval_neg p).compl

/-- The set where one polynomial is less than another is semialgebraic. -/
theorem isSemialgebraic_eval_lt [IsOrderedAddMonoid R] (p q : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p < eval x q} := by
  simpa using isSemialgebraic_eval_pos (q - p)

/-- The set where one polynomial is at most another is semialgebraic. -/
theorem isSemialgebraic_eval_le [IsOrderedAddMonoid R] (p q : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p ≤ eval x q} := by
  simpa only [compl_ofPred, not_lt] using (isSemialgebraic_eval_lt q p).compl

/-- The set where a polynomial has a prescribed sign is semialgebraic. -/
theorem isSemialgebraic_sign_eval_eq (p : MvPolynomial σ R) (ε : SignType) :
    IsSemialgebraic {x : σ → R | SignType.sign (eval x p) = ε} := by
  rcases ε with _ | _ | _
  · simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using isSemialgebraic_eval_eq_zero p
  · simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] using isSemialgebraic_eval_neg p
  · simpa only [SignType.pos_eq_one, sign_eq_one_iff] using isSemialgebraic_eval_pos p

/-- A sign condition on finitely many polynomials defines a semialgebraic set: membership may
depend in any way on the signs of their values. -/
theorem isSemialgebraic_setOf_sign_eval {ι : Type*} [Finite ι] (p : ι → MvPolynomial σ R)
    (Φ : (ι → SignType) → Prop) :
    IsSemialgebraic {x : σ → R | Φ fun i => SignType.sign (eval x (p i))} := by
  rw [setOf_apply_eq_biUnion_iInter (fun i x => SignType.sign (eval x (p i)))]
  exact .biUnion (toFinite _) fun ε _ => .iInter fun i => isSemialgebraic_sign_eval_eq _ _

/-- A condition on the permanences minus variations of the values of finitely many polynomials
defines a semialgebraic set, since the statistic depends only on the signs of the values. -/
theorem isSemialgebraic_setOf_permanencesMinusVariations_eval
    (l : List (MvPolynomial σ R)) (c : ℤ) :
    IsSemialgebraic {x : σ → R | (l.map (eval x)).permanencesMinusVariations = c} := by
  have h (x : σ → R) : (l.map (eval x)).permanencesMinusVariations =
      (List.ofFn fun i : Fin l.length =>
        SignType.sign (eval x l[i])).permanencesMinusVariations := by
    rw [← List.permanencesMinusVariations_map_sign, List.map_map]
    exact congrArg List.permanencesMinusVariations (List.ofFn_getElem_eq_map l _).symm
  simpa only [h] using isSemialgebraic_setOf_sign_eval (fun i : Fin l.length => l[i])
    fun ε => (List.ofFn ε).permanencesMinusVariations = c

/-- The parameters at which the coefficients of `P` of index in `s` all vanish form a
semialgebraic set. -/
theorem isSemialgebraic_setOf_forall_coeff_eq_zero (P : Polynomial (MvPolynomial σ R))
    (s : Set ℕ) :
    IsSemialgebraic {x : σ → R | ∀ n ∈ s, eval x (P.coeff n) = 0} := by
  have : {x : σ → R | ∀ n ∈ s, eval x (P.coeff n) = 0} =
      ⋂ n ∈ s ∩ P.support, {x | eval x (P.coeff n) = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, Finset.mem_coe]
    refine ⟨fun h n hn => h n hn.1, fun h n hn => ?_⟩
    by_cases hP : n ∈ P.support
    · exact h n ⟨hn, hP⟩
    · rw [Polynomial.notMem_support_iff.mp hP, map_zero]
  rw [this]
  exact .biInter (P.support.finite_toSet.inter_of_right s) fun n _ =>
    isSemialgebraic_eval_eq_zero _

/-! ### Finite sets -/

/-- In finitely many coordinates, a point is semialgebraic. -/
theorem isSemialgebraic_singleton [Finite σ] (a : σ → R) :
    IsSemialgebraic ({a} : Set (σ → R)) := by
  have : ({a} : Set (σ → R)) = ⋂ i, {x | eval x (X i - C (a i)) = 0} := by
    ext x
    simp [funext_iff, sub_eq_zero]
  rw [this]
  exact .iInter fun i => isSemialgebraic_eval_eq_zero _

/-- In finitely many coordinates, a finite set is semialgebraic. -/
theorem _root_.Set.Finite.isSemialgebraic [Finite σ] {s : Set (σ → R)} (hs : s.Finite) :
    IsSemialgebraic s := by
  simpa using IsSemialgebraic.biUnion hs fun a _ => isSemialgebraic_singleton a

/-! ### Inverse images and products -/

/-- The inverse image of a semialgebraic set under a polynomial map is semialgebraic. -/
theorem IsSemialgebraic.preimage_eval {s : Set (τ → R)} (hs : IsSemialgebraic s)
    (f : τ → MvPolynomial σ R) :
    IsSemialgebraic ((fun x i => eval x (f i)) ⁻¹' s) := by
  have hbind (x : σ → R) (p : MvPolynomial τ R) :
      eval (fun i => eval x (f i)) p = eval x (bind₁ f p) := by
    simp only [← coe_aeval_eq_eval]
    exact (aeval_bind₁ x f p).symm
  refine setOf_isSemialgebraic_subset (ℬ := {t | IsSemialgebraic ((fun x i => eval x (f i)) ⁻¹' t)})
    ⟨by simp, fun t ht => ?_, fun t u ht hu => ?_⟩ (fun p => ?_) (fun p => ?_) hs
  · simpa using ht.compl
  · simpa using ht.union hu
  · simpa [hbind] using isSemialgebraic_eval_eq_zero (bind₁ f p)
  · simpa [hbind] using isSemialgebraic_eval_pos (bind₁ f p)

/-- The inverse image of a semialgebraic set under a change of coordinates `x ↦ x ∘ f` is
semialgebraic. -/
theorem IsSemialgebraic.preimage_comp {s : Set (τ → R)} (hs : IsSemialgebraic s) (f : τ → σ) :
    IsSemialgebraic ((fun x : σ → R => x ∘ f) ⁻¹' s) := by
  simpa [Function.comp_def] using hs.preimage_eval fun i => X (f i)

/-- Semialgebraicity is invariant under a bijective change of coordinates, such as a coordinate
permutation. -/
@[simp]
theorem isSemialgebraic_preimage_comp_equiv {s : Set (τ → R)} (e : τ ≃ σ) :
    IsSemialgebraic ((fun x : σ → R => x ∘ e) ⁻¹' s) ↔ IsSemialgebraic s := by
  refine ⟨fun hs => ?_, fun hs => hs.preimage_comp e⟩
  convert hs.preimage_comp e.symm
  ext x
  simp [Function.comp_def]

/-- The product of semialgebraic sets, as a subset of `σ ⊕ τ → R`, is semialgebraic. -/
theorem IsSemialgebraic.preimage_sumArrowEquivProdArrow_prod {s : Set (σ → R)}
    {t : Set (τ → R)} (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s ×ˢ t) :=
  (hs.preimage_comp Sum.inl).inter (ht.preimage_comp Sum.inr)

/-- The product of semialgebraic sets, as a subset of `Fin (m + n) → R`, is semialgebraic. -/
theorem IsSemialgebraic.image_appendEquiv_prod {m n : ℕ} {s : Set (Fin m → R)}
    {t : Set (Fin n → R)} (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    IsSemialgebraic (Fin.appendEquiv m n '' s ×ˢ t) := by
  rw [Equiv.image_eq_preimage_symm]
  exact (hs.preimage_comp (Fin.castAdd n)).inter (ht.preimage_comp (Fin.natAdd m))

/-- The cylinder `Fin.tail ⁻¹' s` over a semialgebraic subset `s` of `Fin n → R`, with
distinguished coordinate `0`, is semialgebraic. -/
theorem IsSemialgebraic.preimage_tail {n : ℕ} {s : Set (Fin n → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic (Fin.tail ⁻¹' s : Set (Fin (n + 1) → R)) :=
  hs.preimage_comp Fin.succ

/-- The horizontal section at height `t` of a semialgebraic subset of `Fin (n + 1) → R`, whose
distinguished coordinate is `0`, is semialgebraic. -/
theorem IsSemialgebraic.preimage_cons_left {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : IsSemialgebraic s) (t : R) :
    IsSemialgebraic {x : Fin n → R | Fin.cons t x ∈ s} := by
  have hf : (fun x i => eval x ((Fin.cons (C t) X : Fin (n + 1) → MvPolynomial (Fin n) R) i)) =
      fun x : Fin n → R => (Fin.cons t x : Fin (n + 1) → R) := by
    funext x i
    cases i using Fin.cases <;> simp
  have h := hs.preimage_eval (Fin.cons (C t) X : Fin (n + 1) → MvPolynomial (Fin n) R)
  rw [hf] at h
  exact h

/-- The vertical section over a base point `x` of a semialgebraic subset of `Fin (n + 1) → R`,
whose distinguished coordinate is `0`, is semialgebraic as a subset of `Fin 1 → R`. -/
theorem IsSemialgebraic.preimage_cons_right {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : IsSemialgebraic s) (x : Fin n → R) :
    IsSemialgebraic {y : Fin 1 → R | Fin.cons (y 0) x ∈ s} := by
  have hf : (fun y i => eval y
      ((Fin.cons (X 0) fun j => C (x j) : Fin (n + 1) → MvPolynomial (Fin 1) R) i)) =
      fun y : Fin 1 → R => (Fin.cons (y 0) x : Fin (n + 1) → R) := by
    funext y i
    cases i using Fin.cases <;> simp
  have h := hs.preimage_eval
    (Fin.cons (X 0) fun j => C (x j) : Fin (n + 1) → MvPolynomial (Fin 1) R)
  rw [hf] at h
  exact h

/-! ### Sign-condition normal form -/

/-- **Sign-condition normal form.** Every semialgebraic set is described by a condition on the
signs of finitely many polynomials. -/
theorem IsSemialgebraic.exists_eq_setOf_sign_eval {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial σ R) (Φ : (Fin m → SignType) → Prop),
      s = {x | Φ fun i => SignType.sign (eval x (p i))} := by
  obtain ⟨m, f, hf, Φ, rfl⟩ := exists_eq_setOf_sign_of_mem_generateSetAlgebra
    (P := fun f : (σ → R) → R => ∃ p, f = fun x => eval x p) <| generateSetAlgebra_mono
      (union_subset_union (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)
        (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)) hs
  choose p hp using hf
  exact ⟨m, p, Φ, by simp only [hp]⟩

/-- **Finitely many coordinates.** Membership in a semialgebraic set depends on only finitely
many coordinates: those of the variables of the polynomials describing it. -/
theorem IsSemialgebraic.exists_finset_mem_iff_of_eqOn {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    ∃ F : Finset σ, ∀ x y : σ → R, EqOn x y F → (x ∈ s ↔ y ∈ s) := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  refine ⟨Finset.univ.biUnion fun i => (p i).vars, fun x y hxy => ?_⟩
  have h (i : Fin m) : eval x (p i) = eval y (p i) :=
    eval₂Hom_congr' rfl (fun j hj _ => hxy (by simpa using ⟨i, hj⟩)) rfl
  simp [h]

/-! ### Projection closure -/

variable (R) in
/-- Semialgebraic subsets of the coordinate spaces over `R` *have semialgebraic projections* if,
for every `n`, forgetting the coordinate `0` (`Fin.tail`) maps semialgebraic subsets of
`Fin (n + 1) → R` to semialgebraic subsets of `Fin n → R`. For `R = ℝ` this is the
Tarski–Seidenberg theorem, proved by cylindrical algebraic decomposition in
`TauCeti.Geometry.RealAlgebraic.CAD.Existence`. It fails for some ordered fields: over `ℚ`,
forgetting `t` maps the parabola `{(t, x) | t ^ 2 = x}` to the set of rational squares, which is
dense and codense in the positive rationals and so is not semialgebraic. -/
class HasSemialgebraicProjections : Prop where
  /-- Forgetting the coordinate `0` maps semialgebraic sets to semialgebraic sets. -/
  isSemialgebraic_image_tail {n : ℕ} {s : Set (Fin (n + 1) → R)} :
    IsSemialgebraic s → IsSemialgebraic (Fin.tail '' s)

end TauCeti
end -- closes the original EOF section from source line 64
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Basic.lean -/

/- BEGIN SOURCE: VolumePolynomials/LiftedSliceCoordinates.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! The literal affine coefficient slice in every dimension at least three.
Its coordinate formulas prove both continuity and polynomial preimage
compatibility. Its fibers refer to the original realization locus. -/

open Set MeasureTheory MvPolynomial
open scoped BigOperators

namespace VolumePolynomials.HigherLift

@[simp] theorem coefficients_zero (α s z : ℝ) :
    coefficients 0 α s z = CubicSlice.coefficients α s z := by
  first
  | have hc : correction 0 = 1 := by norm_num [correction]
    simp only [coefficients, polynomial, pow_zero, one_mul, hc, CubicSlice.coefficients]

theorem mem_volumeLocus_of_cubic_all (k : ℕ) {α s z : ℝ}
    (h : CubicSlice.coefficients α s z ∈ VolumeLocus 3 3) :
    coefficients k α s z ∈ VolumeLocus 3 (3 + k) := by
  first
  | rcases k with _ | k
    · simpa only [coefficients_zero] using h
    · exact mem_volumeLocus_of_cubic h (Nat.succ_pos k)

def sliceTerm (k : ℕ) : Fin 7 → MvPolynomial (Fin 2) ℝ :=
  ![C (6 * correction k) * X 0, C (6 * correction k) * X 0,
    C 3, C 3, C 3 * X 0, C 3, C 6 * X 1]

theorem eval_sliceTerm (k : ℕ) (p : Fin 2 → ℝ) (j : Fin 7) :
    MvPolynomial.eval p (sliceTerm k j) = termCoefficient k (2 * p 0) (p 0) (p 1) j := by
  first
  | fin_cases j <;> simp only [sliceTerm, termCoefficient, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
      MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] <;> ring

def sliceCoordinate (k : ℕ) (β : MultiIndex 3 (3 + k)) : MvPolynomial (Fin 2) ℝ :=
  ∑ j : Fin 7, if termExponent k j = exponent β then sliceTerm k j else 0

theorem eval_sliceCoordinate (k : ℕ) (p : Fin 2 → ℝ) (β : MultiIndex 3 (3 + k)) :
    MvPolynomial.eval p (sliceCoordinate k β) = coefficients k (2 * p 0) (p 0) (p 1) β := by
  first
  | classical
    rw [sliceCoordinate, MvPolynomial.eval_sum, coefficients_eq_terms]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · exact eval_sliceTerm k p j
    · exact map_zero _

def coefficientSlice (k : ℕ) : Set (Fin 2 → ℝ) :=
  {p | coefficients k (2 * p 0) (p 0) (p 1) ∈ VolumeLocus 3 (3 + k)}

theorem coefficientSlice_eq_preimage (k : ℕ) :
    coefficientSlice k = (fun p β => MvPolynomial.eval p (sliceCoordinate k β)) ⁻¹'
      VolumeLocus 3 (3 + k) := by
  first
  | ext p
    simp only [Set.mem_preimage, coefficientSlice, Set.mem_setOf_eq,
      eval_sliceCoordinate]

theorem continuous_slice_map (k : ℕ) :
    Continuous (fun p : Fin 2 → ℝ => coefficients k (2 * p 0) (p 0) (p 1)) := by
  first
  | apply continuous_pi
    intro β
    have heq : (fun p : Fin 2 → ℝ => coefficients k (2 * p 0) (p 0) (p 1) β) =
        fun p => MvPolynomial.eval p (sliceCoordinate k β) := by
      first
      | funext p
        exact (eval_sliceCoordinate k p β).symm
    rw [heq]
    exact (sliceCoordinate k β).continuous_eval

theorem isClosed_coefficientSlice (k : ℕ) : IsClosed (coefficientSlice k) :=
  (isClosed_volumeLocus 3 (3 + k) (by omega)).preimage (continuous_slice_map k)

theorem isSemialgebraic_coefficientSlice (k : ℕ)
    (h : TauCeti.IsSemialgebraic (VolumeLocus 3 (3 + k))) :
    TauCeti.IsSemialgebraic (coefficientSlice k) := by
  first
  | rw [coefficientSlice_eq_preimage]
    exact h.preimage_eval (sliceCoordinate k)

def fiberValues (k : ℕ) (s : ℝ) : Set ℝ :=
  {z | coefficients k (2 * s) s z ∈ VolumeLocus 3 (3 + k)}

def boundaryValue (k : ℕ) (s : ℝ) : ℝ := sInf (fiberValues k s)

theorem fiberValues_closed (k : ℕ) (s : ℝ) : IsClosed (fiberValues k s) := by
  first
  | have hc : Continuous (fun z : ℝ => (![s, z] : Fin 2 → ℝ)) := by fun_prop
    exact (isClosed_coefficientSlice k).preimage hc

theorem fiberValues_nonnegative {k : ℕ} {s z : ℝ} (hz : z ∈ fiberValues k s) : 0 ≤ z := by
  first
  | obtain ⟨K, hK⟩ := hz
    exact triple_parameter_nonnegative hK

theorem fiberValues_bddBelow (k : ℕ) (s : ℝ) : BddBelow (fiberValues k s) :=
  ⟨0, fun _ hz => fiberValues_nonnegative hz⟩

theorem boundaryValue_attained_of_nonempty (k : ℕ) (s : ℝ)
    (hne : (fiberValues k s).Nonempty) :
    boundaryValue k s ∈ fiberValues k s ∧
      ∀ z ∈ fiberValues k s, boundaryValue k s ≤ z := by
  first
  | exact ⟨(fiberValues_closed k s).csInf_mem hne (fiberValues_bddBelow k s),
      fun _ hz => csInf_le (fiberValues_bddBelow k s) hz⟩

end VolumePolynomials.HigherLift
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/LiftedSliceCoordinates.lean -/

/- BEGIN SOURCE: VolumePolynomials/GeneralInteractionGap.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The upper logarithmic interaction deficit for arbitrary convex bodies

Separate polygon deficits are retained throughout approximation. They converge
to the prescribed common deficit, so no exact-area approximation theorem is
silently assumed.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092 PolytopeGeometry

theorem polygon_interaction_with_deficits (B C : ConvexBody Plane)
    (hB : IsFiniteHull (B : Set Plane)) (hC : IsFiniteHull (C : Set Plane))
    (hBa : 0 < volume.real (B : Set Plane)) (hCa : 0 < volume.real (C : Set Plane))
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1) :
    ∃ Q : ConvexBody Plane, IsInteraction B C Q ∧
      ∀ δB δC : ℝ, 0 < δB → 0 < δC →
        2 * δB ≤ min (1 / 64) (Real.exp (-1)) →
        2 * δC ≤ min (1 / 64) (Real.exp (-1)) →
        volume.real (B : Set Plane) = 1 / 2 - δB →
        volume.real (C : Set Plane) = 1 / 2 - δC →
        1 / 2 - volume.real (Q : Set Plane) ≤
          2176 * (δB ^ 2 * Real.log (1 / δB) + δC ^ 2 * Real.log (1 / δC)) := by
  first
  | obtain ⟨m, b, hb⟩ := exists_representation B hB hBa
    obtain ⟨n, c, hc⟩ := exists_representation C hC hCa
    obtain ⟨Q, hQw, hQh, hQV, _, hQrep⟩ := finite_interaction_body hb hc hBw hBh hCw hCh
    refine ⟨Q, ⟨hQw, hQh, hQV⟩, ?_⟩
    intro δB δC hδB hδC hsmallB hsmallC hareaB hareaC
    exact productEdge_body_logarithmic_deficits hb hc hBw hBh hCw hCh hQrep hQw hQh
      hδB hδC hsmallB hsmallC hareaB hareaC

theorem tendsto_deficit_log_square {δ : ℝ} (hδ : 0 < δ) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 δ)) :
    Tendsto (fun n => d n ^ 2 * Real.log (1 / d n)) atTop
      (𝓝 (δ ^ 2 * Real.log (1 / δ))) := by
  first
  | have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hd hδ.ne'
    have hlog := (Real.continuousAt_log (by positivity : (1 : ℝ) / δ ≠ 0)).tendsto.comp hinv
    exact (hd.pow 2).mul hlog

/-- Corollary 5.3 with an explicit absolute constant. It holds for every
interaction body satisfying the already proved geometric identity, since
that identity determines its area uniquely. -/
theorem corollary_5_3 {B C Q : ConvexBody Plane}
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1)
    (hQ : IsInteraction B C Q) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : 2 * δ < min (1 / 64) (Real.exp (-1)))
    (hBa : volume.real (B : Set Plane) = 1 / 2 - δ)
    (hCa : volume.real (C : Set Plane) = 1 / 2 - δ) :
    1 / 2 - volume.real (Q : Set Plane) ≤ 4352 * δ ^ 2 * Real.log (1 / δ) := by
  first
  | have hδhalf : δ < 1 / 2 := by
      first
      | have hs := hsmall.trans_le (min_le_left (1 / 64 : ℝ) (Real.exp (-1)))
        linarith
    have hBpos : 0 < volume.real (B : Set Plane) := by rw [hBa]; linarith
    have hCpos : 0 < volume.real (C : Set Plane) := by rw [hCa]; linarith
    obtain ⟨Bn, hBn, hBlim⟩ := exists_unit_polygon_sequence B hBpos hBw hBh
    obtain ⟨Cn, hCn, hClim⟩ := exists_unit_polygon_sequence C hCpos hCw hCh
    have hp (n : ℕ) := polygon_interaction_with_deficits (Bn n) (Cn n)
      (hBn n).1 (hCn n).1 (hBn n).2.2.2.2 (hCn n).2.2.2.2
      (hBn n).2.2.1 (hBn n).2.2.2.1 (hCn n).2.2.1 (hCn n).2.2.2.1
    choose R hRI hRbound using hp
    choose p hpR using fun n => (R n).nonempty
    let S : ℕ → ConvexBody Plane := fun n => translateBody (-(p n)) (R n)
    have hSI (n : ℕ) : IsInteraction (Bn n) (Cn n) (S n) := (hRI n).translate _
    have hSc (n : ℕ) : S n ∈ centeredUnitBodies :=
      ⟨zero_mem_translateBody_neg (hpR n), (hSI n).1, (hSI n).2.1⟩
    have hSa (n : ℕ) : volume.real (S n : Set Plane) = volume.real (R n : Set Plane) :=
      area_translate _ _
    obtain ⟨L, hLc, φ, hφ, hLlim⟩ := isCompact_centeredUnitBodies.tendsto_subseq hSc
    have hB' := hBlim.comp hφ.tendsto_atTop
    have hC' := hClim.comp hφ.tendsto_atTop
    have hLI : IsInteraction B C L := by
      first
      | refine ⟨hLc.2.1, hLc.2.2, ?_⟩
        intro A
        have hleft := (tendsto_const_nhds (x := (6 : ℝ))).mul
          ((continuous_triple A).continuousAt.tendsto.comp (hB'.prodMk_nhds hC'))
        have hright := (tendsto_const_nhds (x := (2 : ℝ))).mul
          ((continuous_mixedArea_right A).continuousAt.tendsto.comp hLlim)
        exact (isClosed_eq continuous_fst continuous_snd).mem_of_tendsto
          (hleft.prodMk_nhds hright) (Filter.Eventually.of_forall (fun n => (hSI (φ n)).2.2 A))
    have harea := interaction_area_unique hQ hLI
    rw [harea]
    let dB : ℕ → ℝ := fun n => 1 / 2 - volume.real (Bn (φ n) : Set Plane)
    let dC : ℕ → ℝ := fun n => 1 / 2 - volume.real (Cn (φ n) : Set Plane)
    have hdB : Tendsto dB atTop (𝓝 δ) := by
      first
      | have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
          ((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hB')
        simpa only [Function.comp_apply, hBa, sub_sub_cancel, dB] using h
    have hdC : Tendsto dC atTop (𝓝 δ) := by
      first
      | have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
          ((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hC')
        simpa only [Function.comp_apply, hCa, sub_sub_cancel, dC] using h
    have heB := hdB.eventually (Ioi_mem_nhds hδ)
    have heC := hdC.eventually (Ioi_mem_nhds hδ)
    have hsB := ((tendsto_const_nhds (x := (2 : ℝ))).mul hdB).eventually (Iio_mem_nhds hsmall)
    have hsC := ((tendsto_const_nhds (x := (2 : ℝ))).mul hdC).eventually (Iio_mem_nhds hsmall)
    have hbound : ∀ᶠ n in atTop,
        1 / 2 - volume.real (S (φ n) : Set Plane) ≤
          2176 * (dB n ^ 2 * Real.log (1 / dB n) + dC n ^ 2 * Real.log (1 / dC n)) := by
      first
      | filter_upwards [heB, heC, hsB, hsC] with n hb hc hsb hsc
        rw [hSa]
        exact hRbound (φ n) (dB n) (dC n) hb hc hsb.le hsc.le (by dsimp [dB]; ring)
          (by dsimp [dC]; ring)
    have hleft := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hLlim)
    have hright := (tendsto_const_nhds (x := (2176 : ℝ))).mul
      ((tendsto_deficit_log_square hδ hdB).add (tendsto_deficit_log_square hδ hdC))
    have h := le_of_tendsto_of_tendsto hleft hright hbound
    nlinarith

end VolumePolynomials.PlanarInteraction
end -- closes the original EOF section from source line 15
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/GeneralInteractionGap.lean -/

/- BEGIN SOURCE: VolumePolynomials/HalfZonotopeCaps.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Literal convex caps obtained by halving planar zonotopes

These are actual compact convex sets with Lebesgue area, not formal edge lists.
The cut through the center divides the area equally because negation exchanges
the two halves and their common line has measure zero. Nonnegative horizontal
and nonpositive vertical generators with sum `(1,-1)` give exact unit widths.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

def diagonalMap : Plane →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

@[simp] theorem diagonalMap_apply (p : Plane) : diagonalMap p = p.1 + p.2 := rfl

theorem volume_diagonal_zero : volume {p : Plane | p.1 + p.2 = 0} = 0 := by
  first
  | change volume (LinearMap.ker diagonalMap : Set Plane) = 0
    apply Measure.addHaar_submodule volume
    intro h
    have hmem : ((1, 0) : Plane) ∈ LinearMap.ker diagonalMap := by
      first
      | rw [h]
        trivial
    norm_num [LinearMap.mem_ker, diagonalMap] at hmem

theorem neg_mem_zonotope {vs : List Plane} {x : Plane} (hx : x ∈ zonotope vs) :
    -x ∈ zonotope vs := by
  first
  | induction vs generalizing x with
    | nil => simpa [zonotope] using hx
    | cons v vs ih =>
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        obtain ⟨t, ht, rfl⟩ := hz
        refine ⟨-y, ih hy, (-t) • v, ?_, ?_⟩
        · exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
        · simp [add_comm]

theorem neg_mem_zonotope_iff (vs : List Plane) (x : Plane) :
    -x ∈ zonotope vs ↔ x ∈ zonotope vs := by
  first
  | constructor
    · intro h
      simpa using neg_mem_zonotope h
    · exact neg_mem_zonotope

def lowerHalf (vs : List Plane) : Set Plane :=
  zonotope vs ∩ {p | p.1 + p.2 ≤ 0}

def upperHalf (vs : List Plane) : Set Plane :=
  zonotope vs ∩ {p | 0 ≤ p.1 + p.2}

theorem lowerHalf_compact (vs : List Plane) : IsCompact (lowerHalf vs) :=
  (zonotope_compact vs).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

theorem upperHalf_compact (vs : List Plane) : IsCompact (upperHalf vs) :=
  (zonotope_compact vs).inter_right
    (isClosed_le continuous_const (continuous_fst.add continuous_snd))

theorem lowerHalf_convex (vs : List Plane) : Convex ℝ (lowerHalf vs) := by
  first
  | intro x hx y hy a b ha hb hab
    refine ⟨zonotope_convex vs hx.1 hy.1 ha hb hab, ?_⟩
    change (a • x + b • y).1 + (a • x + b • y).2 ≤ 0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hax := mul_nonpos_of_nonneg_of_nonpos ha hx.2
    have hby := mul_nonpos_of_nonneg_of_nonpos hb hy.2
    nlinarith

theorem upperHalf_eq_neg_preimage (vs : List Plane) :
    upperHalf vs = Neg.neg ⁻¹' lowerHalf vs := by
  first
  | ext x
    simp only [upperHalf, lowerHalf, mem_inter_iff, mem_setOf_eq, mem_preimage,
      neg_mem_zonotope_iff, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩

theorem lowerHalf_union_upperHalf (vs : List Plane) :
    lowerHalf vs ∪ upperHalf vs = zonotope vs := by
  first
  | ext x
    simp only [lowerHalf, upperHalf, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      rcases le_total (x.1 + x.2) 0 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩

theorem volume_lowerHalf_inter_upperHalf (vs : List Plane) :
    volume (lowerHalf vs ∩ upperHalf vs) = 0 := by
  first
  | apply measure_mono_null _ volume_diagonal_zero
    intro x hx
    exact le_antisymm hx.1.2 hx.2.2

/-- Halving is a literal Lebesgue-area identity, including degenerate zonotopes. -/
theorem area_lowerHalf (vs : List Plane) :
    volume.real (lowerHalf vs) = pairArea vs / 2 := by
  first
  | have hneg : volume.real (upperHalf vs) = volume.real (lowerHalf vs) := by
      first
      | rw [upperHalf_eq_neg_preimage]
        exact congrArg ENNReal.toReal (Measure.measure_preimage_neg volume (lowerHalf vs))
    have hsplit := measureReal_union_add_inter
      (μ := (volume : Measure Plane)) (s := lowerHalf vs) (t := upperHalf vs)
      (upperHalf_compact vs).measurableSet
      (lowerHalf_compact vs).measure_lt_top.ne (upperHalf_compact vs).measure_lt_top.ne
    rw [lowerHalf_union_upperHalf, area_zonotope, hneg] at hsplit
    have hzero : volume.real (lowerHalf vs ∩ upperHalf vs) = 0 := by
      first
      | simp only [measureReal_def, volume_lowerHalf_inter_upperHalf, ENNReal.toReal_zero]
    rw [hzero] at hsplit
    linarith

/-- Translation places the diagonal endpoints at `(0,1)` and `(1,0)` when the
generators sum to `(1,-1)`. -/
def cap (vs : List Plane) : Set Plane :=
  {((1 / 2, 1 / 2) : Plane)} + lowerHalf vs

theorem cap_compact (vs : List Plane) : IsCompact (cap vs) :=
  isCompact_singleton.add (lowerHalf_compact vs)

theorem cap_convex (vs : List Plane) : Convex ℝ (cap vs) :=
  (convex_singleton _).add (lowerHalf_convex vs)

theorem area_cap (vs : List Plane) : volume.real (cap vs) = pairArea vs / 2 := by
  first
  | unfold cap
    rw [Set.singleton_add]
    simp only [measureReal_def, Set.image_add_left, measure_preimage_add]
    exact area_lowerHalf vs

theorem constant_parameter_mem_zonotope (vs : List Plane) (t : ℝ)
    (ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) : t • vs.sum ∈ zonotope vs := by
  first
  | induction vs with
    | nil => simp [zonotope]
    | cons v vs ih =>
        refine ⟨t • vs.sum, ih, t • v, ⟨t, ht, rfl⟩, ?_⟩
        simp only [List.sum_cons, smul_add]
        exact add_comm _ _

theorem diagonal_endpoints_mem_cap {vs : List Plane} (hsum : vs.sum = (1, -1)) :
    ((0, 1) : Plane) ∈ cap vs ∧ ((1, 0) : Plane) ∈ cap vs := by
  first
  | constructor
    · refine ⟨(1 / 2, 1 / 2), rfl, (-1 / 2 : ℝ) • vs.sum, ?_, ?_⟩
      · refine ⟨constant_parameter_mem_zonotope vs _ ⟨by norm_num, by norm_num⟩, ?_⟩
        norm_num [hsum]
      · norm_num [hsum]
    · refine ⟨(1 / 2, 1 / 2), rfl, (1 / 2 : ℝ) • vs.sum, ?_, ?_⟩
      · refine ⟨constant_parameter_mem_zonotope vs _ ⟨by norm_num, by norm_num⟩, ?_⟩
        norm_num [hsum]
      · norm_num [hsum]

theorem zonotope_coordinate_bounds {vs : List Plane} {x : Plane} (hx : x ∈ zonotope vs) :
    |x.1| ≤ (vs.map (fun v => |v.1|)).sum / 2 ∧
      |x.2| ≤ (vs.map (fun v => |v.2|)).sum / 2 := by
  first
  | induction vs generalizing x with
    | nil =>
        have hx0 : x = 0 := hx
        subst x
        simp
    | cons v vs ih =>
        obtain ⟨y, hy, z, hz, rfl⟩ := hx
        obtain ⟨t, ht, rfl⟩ := hz
        have hi := ih hy
        have ht' : |t| ≤ 1 / 2 := abs_le.mpr ht
        have hfst := mul_le_mul_of_nonneg_right ht' (abs_nonneg v.1)
        have hsnd := mul_le_mul_of_nonneg_right ht' (abs_nonneg v.2)
        simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        constructor
        · have htri := abs_add_le y.1 (t * v.1)
          rw [abs_mul] at htri
          linarith [hi.1]
        · have htri := abs_add_le y.2 (t * v.2)
          rw [abs_mul] at htri
          linarith [hi.2]

theorem sum_abs_coordinates {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    (vs.map (fun v => |v.1|)).sum = vs.sum.1 ∧
      (vs.map (fun v => |v.2|)).sum = -vs.sum.2 := by
  first
  | induction vs with
    | nil => simp
    | cons v vs ih =>
        have hv := hvs v (List.mem_cons_self)
        have hi := ih (fun w hw => hvs w (List.mem_cons_of_mem v hw))
        simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add,
          abs_of_nonneg hv.1, abs_of_nonpos hv.2, hi.1, hi.2]
        constructor
        · trivial
        · ring

theorem cap_subset_unitSquare {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hsum : vs.sum = (1, -1)) :
    cap vs ⊆ Icc ((0, 0) : Plane) (1, 1) := by
  first
  | intro x hx
    obtain ⟨c, hc, y, hy, rfl⟩ := hx
    change c = (1 / 2, 1 / 2) at hc
    subst c
    have hb := zonotope_coordinate_bounds hy.1
    have ha := sum_abs_coordinates hvs
    rw [ha.1, ha.2, hsum] at hb
    have hx := abs_le.mp hb.1
    have hy' := abs_le.mp hb.2
    constructor <;> constructor <;> simp only [Prod.fst_add, Prod.snd_add] <;>
      norm_num at * <;> linarith

/-- Both coordinate projections are the entire unit interval, not merely subsets. -/
theorem cap_coordinate_projections {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hsum : vs.sum = (1, -1)) :
    Prod.fst '' cap vs = Icc (0 : ℝ) 1 ∧ Prod.snd '' cap vs = Icc (0 : ℝ) 1 := by
  first
  | have hb := cap_subset_unitSquare hvs hsum
    obtain ⟨h01, h10⟩ := diagonal_endpoints_mem_cap hsum
    have hdiag (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t, 1 - t) ∈ cap vs := by
      first
      | have h := cap_convex vs h01 h10 (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
        convert h using 1 <;> ext <;> simp <;> ring
    constructor
    · apply Subset.antisymm
      · rintro t ⟨x, hx, rfl⟩
        exact ⟨(hb hx).1.1, (hb hx).2.1⟩
      · intro t ht
        exact ⟨(t, 1 - t), hdiag t ht, rfl⟩
    · apply Subset.antisymm
      · rintro t ⟨x, hx, rfl⟩
        exact ⟨(hb hx).1.2, (hb hx).2.2⟩
      · intro t ht
        refine ⟨(1 - t, t), ?_, rfl⟩
        convert hdiag (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ using 1 <;>
          ext <;> simp <;> ring

end VolumePolynomials.HalfZonotope
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/HalfZonotopeCaps.lean -/

/- BEGIN SOURCE: VolumePolynomials/FiniteCornerCaps.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The exact corner deficit of a finite half-zonotope cap -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

def cornerInteraction (v w : Plane) : ℝ :=
  min (v.1 * (-w.2)) (w.1 * (-v.2))

def cornerEnergy : List Plane → ℝ
  | [] => 0
  | v :: vs => cornerEnergy vs + v.1 * (-v.2) +
      2 * (vs.map (cornerInteraction v)).sum

theorem abs_sub_add_two_min (a b : ℝ) : |a - b| + 2 * min a b = a + b := by
  first
  | rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
      ring

theorem pair_corner_identity (v w : Plane) :
    |determinant v w| + 2 * cornerInteraction v w =
      v.1 * (-w.2) + w.1 * (-v.2) := by
  first
  | have h := abs_sub_add_two_min (v.1 * (-w.2)) (w.1 * (-v.2))
    have he : v.1 * (-w.2) - w.1 * (-v.2) = -determinant v w := by
      first
      | simp only [determinant]
        ring
    rw [he, abs_neg] at h
    exact h

theorem sum_pair_corner_identity (v : Plane) (vs : List Plane) :
    (vs.map (fun w => |determinant v w|)).sum +
        2 * (vs.map (cornerInteraction v)).sum =
      v.1 * (-vs.sum.2) + vs.sum.1 * (-v.2) := by
  first
  | induction vs with
    | nil => simp
    | cons w vs ih =>
        have hp := pair_corner_identity v w
        simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add]
        nlinarith

/-- The full rectangle product is the sum of the zonotope area and the
double corner energy. This is an exact finite algebraic identity. -/
theorem pairArea_add_cornerEnergy (vs : List Plane) :
    pairArea vs + cornerEnergy vs = vs.sum.1 * (-vs.sum.2) := by
  first
  | induction vs with
    | nil => simp [pairArea, cornerEnergy]
    | cons v vs ih =>
        have hc := sum_pair_corner_identity v vs
        simp only [pairArea, cornerEnergy, List.sum_cons, Prod.fst_add, Prod.snd_add]
        nlinarith

/-- The area identity is proved for the actual cap defined by a halfspace cut. -/
theorem area_cap_eq_rectangle_sub_cornerEnergy (vs : List Plane) :
    volume.real (cap vs) = (vs.sum.1 * (-vs.sum.2) - cornerEnergy vs) / 2 := by
  first
  | rw [area_cap]
    linarith [pairArea_add_cornerEnergy vs]

theorem area_unit_cap {vs : List Plane} (hsum : vs.sum = (1, -1)) :
    volume.real (cap vs) = 1 / 2 - cornerEnergy vs / 2 := by
  first
  | rw [area_cap_eq_rectangle_sub_cornerEnergy, hsum]
    norm_num
    ring

theorem cornerInteraction_nonneg {v w : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (hw : 0 ≤ w.1 ∧ w.2 ≤ 0) :
    0 ≤ cornerInteraction v w :=
  le_min (mul_nonneg hv.1 (neg_nonneg.mpr hw.2))
    (mul_nonneg hw.1 (neg_nonneg.mpr hv.2))

theorem cornerEnergy_nonneg {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) : 0 ≤ cornerEnergy vs := by
  first
  | induction vs with
    | nil => rfl
    | cons v vs ih =>
        have hv := hvs v List.mem_cons_self
        have ht := fun w hw => hvs w (List.mem_cons_of_mem v hw)
        have hs : 0 ≤ (vs.map (cornerInteraction v)).sum := by
          first
          | apply List.sum_nonneg
            intro x hx
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
            exact cornerInteraction_nonneg hv (ht w hw)
        dsimp only [cornerEnergy]
        exact add_nonneg (add_nonneg (ih ht) (mul_nonneg hv.1 (neg_nonneg.mpr hv.2)))
          (mul_nonneg (by norm_num) hs)

theorem cornerInteraction_smul (t : ℝ) (v w : Plane) :
    cornerInteraction (t • v) (t • w) = t ^ 2 * cornerInteraction v w := by
  first
  | simp only [cornerInteraction, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h₁ : t * v.1 * -(t * w.2) = t ^ 2 * (v.1 * (-w.2)) := by ring
    have h₂ : t * w.1 * -(t * v.2) = t ^ 2 * (w.1 * (-v.2)) := by ring
    rw [h₁, h₂, ← mul_min_of_nonneg _ _ (sq_nonneg t)]

theorem cornerEnergy_smul (t : ℝ) (vs : List Plane) :
    cornerEnergy (vs.map (fun v => t • v)) = t ^ 2 * cornerEnergy vs := by
  first
  | induction vs with
    | nil => simp [cornerEnergy]
    | cons v vs ih =>
        simp only [List.map_cons, cornerEnergy, ih, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, List.map_map, Function.comp_def, cornerInteraction_smul]
        rw [List.sum_map_mul_left]
        ring

theorem cornerEnergy_cons_horizontal {r : ℝ} (hr : 0 ≤ r) {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerEnergy ((r, 0) :: vs) = cornerEnergy vs := by
  first
  | have hs : (vs.map (cornerInteraction (r, 0))).sum = 0 := by
      first
      | apply List.sum_eq_zero
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        simp only [cornerInteraction, neg_zero, mul_zero]
        exact min_eq_right (mul_nonneg hr (neg_nonneg.mpr (hvs v hv).2))
    simp [cornerEnergy, hs]

theorem cornerEnergy_cons_vertical {r : ℝ} (hr : 0 ≤ r) {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerEnergy ((0, -r) :: vs) = cornerEnergy vs := by
  first
  | have hs : (vs.map (cornerInteraction (0, -r))).sum = 0 := by
      first
      | apply List.sum_eq_zero
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        simp only [cornerInteraction, zero_mul, neg_neg]
        exact min_eq_left (mul_nonneg (hvs v hv).1 hr)
    simp [cornerEnergy, hs]

/-- Adding the two axis directions restores widths while preserving the
quadratic scaling of the genuine area deficit. -/
def interpolatedGenerators (t : ℝ) (vs : List Plane) : List Plane :=
  (1 - t, 0) :: (0, -(1 - t)) :: vs.map (fun v => t • v)

theorem interpolatedGenerators_signed {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {vs : List Plane} (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    ∀ v ∈ interpolatedGenerators t vs, 0 ≤ v.1 ∧ v.2 ≤ 0 := by
  first
  | intro v hv
    simp only [interpolatedGenerators, List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | rfl | ⟨w, hw, rfl⟩
    · exact ⟨sub_nonneg.mpr ht.2, le_rfl⟩
    · exact ⟨le_rfl, neg_nonpos.mpr (sub_nonneg.mpr ht.2)⟩
    · exact ⟨mul_nonneg ht.1 (hvs w hw).1,
        mul_nonpos_of_nonneg_of_nonpos ht.1 (hvs w hw).2⟩

theorem interpolatedGenerators_sum (t : ℝ) {vs : List Plane}
    (hsum : vs.sum = (1, -1)) : (interpolatedGenerators t vs).sum = (1, -1) := by
  first
  | simp only [interpolatedGenerators, List.sum_cons, ← List.smul_sum, hsum]
    ext <;> simp <;> ring

theorem cornerEnergy_interpolated {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {vs : List Plane} (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerEnergy (interpolatedGenerators t vs) = t ^ 2 * cornerEnergy vs := by
  first
  | have hm : ∀ w ∈ vs.map (fun v => t • v), 0 ≤ w.1 ∧ w.2 ≤ 0 := by
      first
      | intro w hw
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        exact ⟨mul_nonneg ht.1 (hvs v hv).1,
          mul_nonpos_of_nonneg_of_nonpos ht.1 (hvs v hv).2⟩
    unfold interpolatedGenerators
    rw [cornerEnergy_cons_horizontal (sub_nonneg.mpr ht.2),
      cornerEnergy_cons_vertical (sub_nonneg.mpr ht.2) hm, cornerEnergy_smul]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨le_rfl, neg_nonpos.mpr (sub_nonneg.mpr ht.2)⟩
    · exact hm v hv

theorem area_interpolated_cap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {vs : List Plane} (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0)
    (hsum : vs.sum = (1, -1)) :
    volume.real (cap (interpolatedGenerators t vs)) =
      1 / 2 - t ^ 2 * (1 / 2 - volume.real (cap vs)) := by
  first
  | rw [area_unit_cap (interpolatedGenerators_sum t hsum), area_unit_cap hsum,
      cornerEnergy_interpolated ht hvs]
    ring

end VolumePolynomials.HalfZonotope
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FiniteCornerCaps.lean -/

/- BEGIN SOURCE: VolumePolynomials/FiniteCornerMeasures.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Actual slope measures and the exact area of finite convex caps -/

noncomputable section
open MeasureTheory Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

def edgeSlope (v : Plane) : ℝ := Real.log ((-v.2) / v.1)

def edgeWeight (v : Plane) : ℝ≥0 :=
  NNReal.mk (Real.sqrt (v.1 * (-v.2))) (Real.sqrt_nonneg _)

def edgeVector (v : Plane) : Lp ℝ 2 (volume : Measure ℝ) :=
  (edgeWeight v : ℝ) • cornerFeature (edgeSlope v)

def edgeMeasure (v : Plane) : Measure ℝ :=
  edgeWeight v • Measure.dirac (edgeSlope v)

instance edgeMeasure_finite (v : Plane) : IsFiniteMeasure (edgeMeasure v) := by
  first
  | unfold edgeMeasure
    infer_instance

def cornerMeasure : List Plane → Measure ℝ
  | [] => 0
  | v :: vs => cornerMeasure vs + edgeMeasure v

instance cornerMeasure_finite (vs : List Plane) : IsFiniteMeasure (cornerMeasure vs) := by
  first
  | induction vs with
    | nil => dsimp only [cornerMeasure]; infer_instance
    | cons v vs ih =>
        letI : IsFiniteMeasure (cornerMeasure vs) := ih
        change IsFiniteMeasure (cornerMeasure vs + edgeMeasure v)
        infer_instance

theorem integrable_edgeMeasure (v : Plane) (f : ℝ → ℝ) : Integrable f (edgeMeasure v) :=
  (integrable_dirac (f := f) (a := edgeSlope v) enorm_lt_top).smul_measure_nnreal

theorem integrable_cornerMeasure (vs : List Plane) (f : ℝ → ℝ) :
    Integrable f (cornerMeasure vs) := by
  first
  | induction vs with
    | nil => exact integrable_zero_measure
    | cons v vs ih => exact ih.add_measure (integrable_edgeMeasure v f)

theorem integral_edgeMeasure (v : Plane) (f : ℝ → ℝ) :
    (∫ x, f x ∂edgeMeasure v) = (edgeWeight v : ℝ) * f (edgeSlope v) := by
  first
  | change (∫ x, f x ∂(edgeWeight v • Measure.dirac (edgeSlope v))) = _
    rw [integral_smul_nnreal_measure, integral_dirac]
    rfl

theorem edgeMeasure_exponential_moments_le {v : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) :
    (∫ x, Real.exp (-x / 2) ∂edgeMeasure v) ≤ v.1 ∧
      (∫ x, Real.exp (x / 2) ∂edgeMeasure v) ≤ -v.2 := by
  first
  | rw [integral_edgeMeasure, integral_edgeMeasure]
    change Real.sqrt (v.1 * (-v.2)) * Real.exp (-Real.log ((-v.2) / v.1) / 2) ≤ v.1 ∧
      Real.sqrt (v.1 * (-v.2)) * Real.exp (Real.log ((-v.2) / v.1) / 2) ≤ -v.2
    by_cases ha : v.1 = 0
    · simpa [ha] using neg_nonneg.mpr hv.2
    by_cases hb : v.2 = 0
    · simpa [hb] using hv.1
    have hm := atom_exponential_moments (lt_of_le_of_ne hv.1 (Ne.symm ha))
      (neg_pos.mpr (lt_of_le_of_ne hv.2 hb))
    exact ⟨hm.1.le, hm.2.le⟩

/-- Omitting axis edges can only decrease the signed coordinate totals. -/
theorem cornerMeasure_exponential_moments_le {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    (∫ x, Real.exp (-x / 2) ∂cornerMeasure vs) ≤ vs.sum.1 ∧
      (∫ x, Real.exp (x / 2) ∂cornerMeasure vs) ≤ -vs.sum.2 := by
  first
  | induction vs with
    | nil => simp [cornerMeasure]
    | cons v vs ih =>
        have hv := edgeMeasure_exponential_moments_le (hvs v List.mem_cons_self)
        have ht := ih (fun w hw => hvs w (List.mem_cons_of_mem v hw))
        simp only [cornerMeasure, integral_add_measure (integrable_cornerMeasure vs _)
          (integrable_edgeMeasure v _), List.sum_cons, Prod.fst_add, Prod.snd_add]
        constructor <;> linarith

/-- The genuine nonnegative integrals, so nonintegrability cannot make the
moment condition vacuous. -/
theorem unit_cornerMeasure_lintegral_moments {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hsum : vs.sum = (1, -1)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-x / 2)) ∂cornerMeasure vs) ≤ 1 ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (x / 2)) ∂cornerMeasure vs) ≤ 1 := by
  first
  | have h := cornerMeasure_exponential_moments_le hvs
    rw [hsum] at h
    constructor
    · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cornerMeasure vs _)
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h.1
    · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cornerMeasure vs _)
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
      simpa using ENNReal.ofReal_le_ofReal h.2

theorem inner_edgeVector {v w : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (hw : 0 ≤ w.1 ∧ w.2 ≤ 0) :
    ⟪edgeVector v, edgeVector w⟫_ℝ = cornerInteraction v w := by
  first
  | have h := weighted_cornerKernel hv.1 (neg_nonneg.mpr hv.2)
      hw.1 (neg_nonneg.mpr hw.2)
    simpa only [edgeVector, real_inner_smul_left, real_inner_smul_right, inner_cornerFeature,
      edgeWeight, edgeSlope, NNReal.coe_mk, cornerInteraction,
      mul_comm, mul_left_comm, mul_assoc] using h

theorem cornerMean_edgeMeasure (v : Plane) : cornerMean (edgeMeasure v) = edgeVector v := by
  first
  | simp only [cornerMean, edgeMeasure, integral_smul_nnreal_measure, integral_dirac,
      NNReal.smul_def, edgeVector]

theorem cornerMean_cons (v : Plane) (vs : List Plane) :
    cornerMean (cornerMeasure (v :: vs)) = cornerMean (cornerMeasure vs) + edgeVector v := by
  first
  | change (∫ x, cornerFeature x ∂(cornerMeasure vs + edgeMeasure v)) = _
    rw [integral_add_measure (integrable_cornerFeature _) (integrable_cornerFeature _)]
    exact congrArg (cornerMean (cornerMeasure vs) + ·) (cornerMean_edgeMeasure v)

theorem inner_cornerMean_edgeVector {vs : List Plane} {v : Plane}
    (hvs : ∀ w ∈ vs, 0 ≤ w.1 ∧ w.2 ≤ 0) (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) :
    ⟪cornerMean (cornerMeasure vs), edgeVector v⟫_ℝ =
      (vs.map (cornerInteraction v)).sum := by
  first
  | induction vs with
    | nil => simp [cornerMeasure, cornerMean]
    | cons w vs ih =>
        rw [cornerMean_cons, inner_add_left, ih (fun z hz => hvs z (List.mem_cons_of_mem w hz)),
          real_inner_comm (edgeVector v) (edgeVector w),
          inner_edgeVector hv (hvs w List.mem_cons_self)]
        simp only [List.map_cons, List.sum_cons, add_comm]

/-- The finite algebraic energy equals the genuine double exponential-kernel
integral of the actual slope measure. Axis generators automatically carry zero mass. -/
theorem cornerEnergy_eq_mean_norm {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerEnergy vs = ‖cornerMean (cornerMeasure vs)‖ ^ 2 := by
  first
  | induction vs with
    | nil => simp [cornerEnergy, cornerMeasure, cornerMean]
    | cons v vs ih =>
        have hv := hvs v List.mem_cons_self
        have ht := fun w hw => hvs w (List.mem_cons_of_mem v hw)
        rw [cornerMean_cons, norm_add_sq_real,
          inner_cornerMean_edgeVector ht hv, ← ih ht]
        have hn : ‖edgeVector v‖ ^ 2 = v.1 * (-v.2) := by
          first
          | rw [← real_inner_self_eq_norm_sq, inner_edgeVector hv hv]
            simp [cornerInteraction]
        rw [hn]
        dsimp only [cornerEnergy]
        ring

theorem area_cap_eq_kernel_energy {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hsum : vs.sum = (1, -1)) :
    volume.real (cap vs) = 1 / 2 -
      (1 / 2) * (∫ x, ∫ y, cornerKernel x y ∂cornerMeasure vs ∂cornerMeasure vs) := by
  first
  | rw [area_unit_cap hsum, cornerEnergy_eq_mean_norm hvs, norm_cornerMean_sq]
    ring

end VolumePolynomials.HalfZonotope
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FiniteCornerMeasures.lean -/

/- BEGIN SOURCE: VolumePolynomials/FiniteCornerInteraction.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Literal finite cap interactions and their convolution measures

This module identifies the constructed cap's area and slope measure. The
separate mixed-volume identity of Proposition 4.3 is not assumed here.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal MeasureTheory ComplexConjugate

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

def interactionVector (v w : Plane) : Plane := ((-v.2) * w.1, v.1 * w.2)

def interactionGenerators (vs ws : List Plane) : List Plane :=
  vs.flatMap (fun v => ws.map (interactionVector v))

theorem interactionVector_signed {v w : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (hw : 0 ≤ w.1 ∧ w.2 ≤ 0) :
    0 ≤ (interactionVector v w).1 ∧ (interactionVector v w).2 ≤ 0 :=
  ⟨mul_nonneg (neg_nonneg.mpr hv.2) hw.1, mul_nonpos_of_nonneg_of_nonpos hv.1 hw.2⟩

theorem interactionGenerators_signed {vs ws : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0)
    (hw : ∀ w ∈ ws, 0 ≤ w.1 ∧ w.2 ≤ 0) :
    ∀ z ∈ interactionGenerators vs ws, 0 ≤ z.1 ∧ z.2 ≤ 0 := by
  first
  | intro z hz
    obtain ⟨v, hv', hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hz
    exact interactionVector_signed (hv v hv') (hw w hw')

theorem sum_interactionVector (v : Plane) (ws : List Plane) :
    (ws.map (interactionVector v)).sum = interactionVector v ws.sum := by
  first
  | induction ws with
    | nil => ext <;> simp [interactionVector]
    | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ext <;> simp [interactionVector, mul_add]

theorem interactionGenerators_sum (vs ws : List Plane) :
    (interactionGenerators vs ws).sum = interactionVector vs.sum ws.sum := by
  first
  | induction vs with
    | nil => ext <;> simp [interactionGenerators, interactionVector]
    | cons v vs ih =>
        simp only [interactionGenerators, List.flatMap_cons, List.sum_append,
          sum_interactionVector, List.sum_cons] at *
        rw [ih]
        ext <;> simp [interactionVector, add_mul] <;> ring

theorem interactionGenerators_unit {vs ws : List Plane}
    (hv : vs.sum = (1, -1)) (hw : ws.sum = (1, -1)) :
    (interactionGenerators vs ws).sum = (1, -1) := by
  first
  | rw [interactionGenerators_sum, hv, hw]
    norm_num [interactionVector]

theorem edgeWeight_interaction {v w : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (hw : 0 ≤ w.1 ∧ w.2 ≤ 0) :
    edgeWeight (interactionVector v w) = edgeWeight v * edgeWeight w := by
  first
  | apply NNReal.eq
    change Real.sqrt (((-v.2) * w.1) * (-(v.1 * w.2))) =
      Real.sqrt (v.1 * (-v.2)) * Real.sqrt (w.1 * (-w.2))
    rw [show ((-v.2) * w.1) * (-(v.1 * w.2)) =
      (v.1 * (-v.2)) * (w.1 * (-w.2)) by ring]
    exact Real.sqrt_mul (mul_nonneg hv.1 (neg_nonneg.mpr hv.2)) _

theorem edgeSlope_interaction {v w : Plane}
    (hv : 0 < v.1 ∧ v.2 < 0) (hw : 0 < w.1 ∧ w.2 < 0) :
    edgeSlope (interactionVector v w) = edgeSlope w - edgeSlope v := by
  first
  | have hv2 : 0 < -v.2 := neg_pos.mpr hv.2
    have hw2 : 0 < -w.2 := neg_pos.mpr hw.2
    change Real.log ((-(v.1 * w.2)) / ((-v.2) * w.1)) =
      Real.log ((-w.2) / w.1) - Real.log ((-v.2) / v.1)
    rw [neg_mul_eq_mul_neg, Real.log_div (mul_pos hv.1 hw2).ne'
        (mul_pos hv2 hw.1).ne',
      Real.log_mul hv.1.ne' hw2.ne', Real.log_mul hv2.ne' hw.1.ne',
      Real.log_div hw2.ne' hw.1.ne', Real.log_div hv2.ne' hv.1.ne']
    ring

theorem coordinates_positive_of_edgeWeight_ne_zero {v : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (hn : edgeWeight v ≠ 0) :
    0 < v.1 ∧ v.2 < 0 := by
  first
  | constructor
    · by_contra h
      have he : v.1 = 0 := le_antisymm (le_of_not_gt h) hv.1
      apply hn
      apply NNReal.eq
      change Real.sqrt (v.1 * (-v.2)) = 0
      simp [he]
    · by_contra h
      have he : v.2 = 0 := le_antisymm hv.2 (le_of_not_gt h)
      apply hn
      apply NNReal.eq
      change Real.sqrt (v.1 * (-v.2)) = 0
      simp [he]

theorem conv_nnreal_smul (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a b : ℝ≥0) : (a • μ) ∗ (b • ν) = (a * b) • (μ ∗ ν) := by
  first
  | rw [← Measure.coe_nnreal_smul a, ← Measure.coe_nnreal_smul b,
      Measure.conv_smul_left, Measure.conv_smul_right, smul_smul,
      ← ENNReal.coe_mul, Measure.coe_nnreal_smul]

/-- Each non-axis pair has difference logarithmic slope and product mass;
axis pairs have zero mass on both sides of the same measure identity. -/
theorem edgeMeasure_interaction {v w : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (hw : 0 ≤ w.1 ∧ w.2 ≤ 0) :
    edgeMeasure (interactionVector v w) =
      (edgeMeasure v).map Neg.neg ∗ edgeMeasure w := by
  first
  | rw [edgeMeasure, edgeWeight_interaction hv hw]
    unfold edgeMeasure
    rw [Measure.map_smul _ (by fun_prop), Measure.map_dirac' (by fun_prop),
      conv_nnreal_smul, Measure.dirac_conv_dirac]
    by_cases hzv : edgeWeight v = 0
    · simp [hzv]
    by_cases hzw : edgeWeight w = 0
    · simp [hzw]
    rw [edgeSlope_interaction (coordinates_positive_of_edgeWeight_ne_zero hv hzv)
      (coordinates_positive_of_edgeWeight_ne_zero hw hzw)]
    congr 2
    ring

theorem cornerMeasure_append (vs ws : List Plane) :
    cornerMeasure (vs ++ ws) = cornerMeasure vs + cornerMeasure ws := by
  first
  | induction vs with
    | nil => simp [cornerMeasure]
    | cons v vs ih => simp [cornerMeasure, ih, add_assoc, add_comm, add_left_comm]

theorem cornerMeasure_map_interaction {v : Plane} {ws : List Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (hw : ∀ w ∈ ws, 0 ≤ w.1 ∧ w.2 ≤ 0) :
    cornerMeasure (ws.map (interactionVector v)) =
      (edgeMeasure v).map Neg.neg ∗ cornerMeasure ws := by
  first
  | induction ws with
    | nil => simp [cornerMeasure]
    | cons w ws ih =>
        rw [List.map_cons, cornerMeasure, cornerMeasure,
          ih (fun z hz => hw z (List.mem_cons_of_mem w hz)),
          edgeMeasure_interaction hv (hw w List.mem_cons_self), Measure.conv_add]

/-- The constructed finite cap has exactly the convolution slope measure in
equation (4.11); this does not yet identify its mixed-volume functional. -/
theorem cornerMeasure_interaction {vs ws : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0)
    (hw : ∀ w ∈ ws, 0 ≤ w.1 ∧ w.2 ≤ 0) :
    cornerMeasure (interactionGenerators vs ws) =
      (cornerMeasure vs).map Neg.neg ∗ cornerMeasure ws := by
  first
  | induction vs with
    | nil => simp [interactionGenerators, cornerMeasure]
    | cons v vs ih =>
        change cornerMeasure (ws.map (interactionVector v) ++ interactionGenerators vs ws) =
          (cornerMeasure (v :: vs)).map Neg.neg ∗ cornerMeasure ws
        rw [cornerMeasure_append,
          cornerMeasure_map_interaction (hv v List.mem_cons_self) hw,
          ih (fun z hz => hv z (List.mem_cons_of_mem v hz)), cornerMeasure,
          Measure.map_add (cornerMeasure vs) (edgeMeasure v) (by fun_prop),
          Measure.add_conv]
        exact add_comm _ _

theorem charFun_reflect (μ : Measure ℝ) (ξ : ℝ) :
    charFun (μ.map Neg.neg) ξ = conj (charFun μ ξ) := by
  first
  | have h := charFun_map_mul (μ := μ) (-1) ξ
    simpa only [neg_one_mul, charFun_neg] using h

/-- Reflection on one input leaves the self-interaction energy unchanged.
This follows for every finite measure from the proved Fourier identity. -/
theorem reflected_self_convolution_energy (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ‖cornerMean (μ.map Neg.neg ∗ μ)‖ ^ 2 = ‖cornerMean (μ ∗ μ)‖ ^ 2 := by
  first
  | rw [← corner_spectral_energy, ← corner_spectral_energy]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by
      dsimp only
      rw [charFun_conv, charFun_conv, charFun_reflect]
      simp only [map_mul, Complex.normSq_conj]

theorem area_self_interaction_cap {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hsum : vs.sum = (1, -1)) :
    volume.real (cap (interactionGenerators vs vs)) =
      1 / 2 - ‖cornerMean (cornerMeasure vs ∗ cornerMeasure vs)‖ ^ 2 / 2 := by
  first
  | rw [area_unit_cap (interactionGenerators_unit hsum hsum),
      cornerEnergy_eq_mean_norm (interactionGenerators_signed hv hv),
      cornerMeasure_interaction hv hv, reflected_self_convolution_energy]

theorem self_convolution_energy_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hm : μ.real univ ≤ 1) :
    ‖cornerMean (μ ∗ μ)‖ ^ 2 ≤ ‖cornerMean μ‖ ^ 2 := by
  first
  | rw [← corner_spectral_energy, ← corner_spectral_energy]
    apply integral_mono (integrable_spectral_normSq (μ ∗ μ)) (integrable_spectral_normSq μ)
    intro ξ
    dsimp only
    rw [charFun_conv, map_mul]
    have hn := norm_charFun_le (μ := μ) ξ
    have hn1 : ‖charFun μ ξ‖ ≤ 1 := hn.trans hm
    have he : Complex.normSq (charFun μ ξ) ≤ 1 := by
      first
      | rw [← Complex.sq_norm]
        nlinarith [norm_nonneg (charFun μ ξ)]
    nlinarith [Complex.normSq_nonneg (charFun μ ξ)]

/-- For the literal finite cap family, the interaction area is at least the
input area, including degenerate generators. -/
theorem area_self_interaction_ge {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hsum : vs.sum = (1, -1)) :
    volume.real (cap vs) ≤ volume.real (cap (interactionGenerators vs vs)) := by
  first
  | have hmoment := unit_cornerMeasure_lintegral_moments hv hsum
    have hm : (cornerMeasure vs).real univ ≤ 1 := by
      first
      | apply slope_mass_le_one
        · simpa [slopeExponentialMoment, div_eq_mul_inv, mul_comm] using hmoment.1
        · simpa [slopeExponentialMoment, div_eq_mul_inv, mul_comm] using hmoment.2
    have henergy := self_convolution_energy_le (cornerMeasure vs) hm
    rw [area_self_interaction_cap hv hsum, area_unit_cap hsum,
      cornerEnergy_eq_mean_norm hv]
    linarith

end VolumePolynomials.HalfZonotope
end -- closes the original EOF section from source line 16
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FiniteCornerInteraction.lean -/

/- BEGIN SOURCE: VolumePolynomials/GeometricCornerFamily.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # An unbounded finite family with geometrically separated corner slopes -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

def stretchHorizontal (t : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun v := (t * v.1, v.2)
  map_add' := by intro x y; ext <;> simp <;> ring
  map_smul' := by intro a x; ext <;> simp <;> ring

@[simp] theorem stretchHorizontal_apply (t : ℝ) (v : Plane) :
    stretchHorizontal t v = (t * v.1, v.2) := rfl

theorem cornerInteraction_stretch {t : ℝ} (ht : 0 ≤ t) (v w : Plane) :
    cornerInteraction (stretchHorizontal t v) (stretchHorizontal t w) =
      t * cornerInteraction v w := by
  first
  | simp only [cornerInteraction, stretchHorizontal_apply, mul_assoc]
    exact (mul_min_of_nonneg _ _ ht).symm

theorem cornerEnergy_stretch {t : ℝ} (ht : 0 ≤ t) (vs : List Plane) :
    cornerEnergy (vs.map (stretchHorizontal t)) = t * cornerEnergy vs := by
  first
  | induction vs with
    | nil => simp [cornerEnergy]
    | cons v vs ih =>
        simp only [List.map_cons, cornerEnergy, ih, List.map_map, Function.comp_def]
        simp only [cornerInteraction_stretch ht]
        rw [List.sum_map_mul_left]
        simp only [stretchHorizontal_apply]
        ring

/-- The list consists of `(4^i,-4^(n-1-i))` for `0≤i<n`; the recursive
definition avoids truncated natural subtraction in subsequent proofs. -/
def rawGeometricGenerators : ℕ → List Plane
  | 0 => []
  | n + 1 => (1, -(4 : ℝ) ^ n) ::
      (rawGeometricGenerators n).map (stretchHorizontal 4)

@[simp] theorem rawGeometricGenerators_length (n : ℕ) :
    (rawGeometricGenerators n).length = n := by
  first
  | induction n with
    | zero => rfl
    | succ n ih => simp [rawGeometricGenerators, ih]

theorem rawGeometricGenerators_sum (n : ℕ) :
    (rawGeometricGenerators n).sum =
      (((4 : ℝ) ^ n - 1) / 3, -((4 : ℝ) ^ n - 1) / 3) := by
  first
  | induction n with
    | zero => ext <;> norm_num [rawGeometricGenerators]
    | succ n ih =>
        rw [rawGeometricGenerators, List.sum_cons, ← map_list_sum, ih]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, stretchHorizontal_apply, pow_succ] <;>
          ring

theorem rawGeometricGenerators_bounds (n : ℕ) :
    ∀ v ∈ rawGeometricGenerators n,
      1 ≤ v.1 ∧ 1 ≤ -v.2 ∧ v.1 ≤ (4 : ℝ) ^ n ∧ -v.2 ≤ (4 : ℝ) ^ n := by
  first
  | induction n with
    | zero => simp [rawGeometricGenerators]
    | succ n ih =>
        intro v hv
        have hp : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        simp only [rawGeometricGenerators, List.mem_cons, List.mem_map] at hv
        rcases hv with rfl | ⟨w, hw, rfl⟩
        · simp only [neg_neg, pow_succ]
          exact ⟨le_rfl, hp, by nlinarith, by nlinarith⟩
        · obtain ⟨h1, h2, h3, h4⟩ := ih w hw
          simp only [stretchHorizontal_apply, pow_succ]
          exact ⟨by linarith, h2, by linarith, by nlinarith⟩

theorem rawGeometricGenerators_signed (n : ℕ) :
    ∀ v ∈ rawGeometricGenerators n, 0 ≤ v.1 ∧ v.2 ≤ 0 := by
  first
  | intro v hv
    have h := rawGeometricGenerators_bounds n v hv
    exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

theorem sum_neg_snd (vs : List Plane) :
    (vs.map (fun v => -v.2)).sum = -vs.sum.2 := by
  first
  | induction vs with
    | nil => simp
    | cons v vs ih => simp [ih, add_comm]

theorem raw_corner_cross_sum (n : ℕ) :
    (((rawGeometricGenerators n).map (stretchHorizontal 4)).map
      (cornerInteraction (1, -(4 : ℝ) ^ n))).sum = ((4 : ℝ) ^ n - 1) / 3 := by
  first
  | have heq : ((rawGeometricGenerators n).map (stretchHorizontal 4)).map
        (cornerInteraction (1, -(4 : ℝ) ^ n)) =
          (rawGeometricGenerators n).map (fun v => -v.2) := by
      first
      | rw [List.map_map]
        apply List.map_congr_left
        intro v hv
        obtain ⟨h1, h2, h3, h4⟩ := rawGeometricGenerators_bounds n v hv
        have hp : (0 : ℝ) ≤ 4 ^ n := pow_nonneg (by norm_num) n
        have hprod := mul_nonneg (by linarith : 0 ≤ 4 * v.1 - 1) hp
        simp only [Function.comp_apply, cornerInteraction, stretchHorizontal_apply,
          one_mul, neg_neg]
        exact min_eq_left (by nlinarith)
    rw [heq, sum_neg_snd, rawGeometricGenerators_sum]
    ring

theorem raw_cornerEnergy_succ (n : ℕ) :
    cornerEnergy (rawGeometricGenerators (n + 1)) =
      4 * cornerEnergy (rawGeometricGenerators n) + (4 : ℝ) ^ n +
        2 * (((4 : ℝ) ^ n - 1) / 3) := by
  first
  | rw [rawGeometricGenerators, cornerEnergy, cornerEnergy_stretch (by norm_num),
      raw_corner_cross_sum]
    simp

/-- Bounds valid for every index, including zero. -/
theorem raw_cornerEnergy_bounds (n : ℕ) :
    (n : ℝ) * (4 : ℝ) ^ n ≤ 4 * cornerEnergy (rawGeometricGenerators n) ∧
      4 * cornerEnergy (rawGeometricGenerators n) ≤
        (5 / 3) * (n : ℝ) * (4 : ℝ) ^ n := by
  first
  | induction n with
    | zero => norm_num [rawGeometricGenerators, cornerEnergy]
    | succ n ih =>
        have hp : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        rw [raw_cornerEnergy_succ]
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        constructor <;> nlinarith [ih.1, ih.2]

def geometricNormalizer (n : ℕ) : ℝ := 3 / ((4 : ℝ) ^ n - 1)

def geometricGenerators (n : ℕ) : List Plane :=
  (rawGeometricGenerators n).map (fun v => geometricNormalizer n • v)

theorem geometricNormalizer_pos {n : ℕ} (hn : 0 < n) : 0 < geometricNormalizer n := by
  first
  | apply div_pos (by norm_num)
    exact sub_pos.mpr (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) hn.ne')

theorem geometricNormalizer_identity {n : ℕ} (hn : 0 < n) :
    geometricNormalizer n * ((4 : ℝ) ^ n - 1) = 3 := by
  first
  | unfold geometricNormalizer
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr
      (ne_of_gt (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) hn.ne')))

theorem geometricGenerators_sum {n : ℕ} (hn : 0 < n) :
    (geometricGenerators n).sum = (1, -1) := by
  first
  | rw [geometricGenerators, ← List.smul_sum, rawGeometricGenerators_sum]
    have h := geometricNormalizer_identity hn
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> nlinarith

theorem geometricGenerators_signed {n : ℕ} (hn : 0 < n) :
    ∀ v ∈ geometricGenerators n, 0 ≤ v.1 ∧ v.2 ≤ 0 := by
  first
  | intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have h := rawGeometricGenerators_signed n w hw
    exact ⟨mul_nonneg (geometricNormalizer_pos hn).le h.1,
      mul_nonpos_of_nonneg_of_nonpos (geometricNormalizer_pos hn).le h.2⟩

def geometricDeficit (n : ℕ) : ℝ := cornerEnergy (geometricGenerators n) / 2

theorem geometricDeficit_formula (n : ℕ) :
    geometricDeficit n = geometricNormalizer n ^ 2 *
      cornerEnergy (rawGeometricGenerators n) / 2 := by
  first
  | rw [geometricDeficit, geometricGenerators, cornerEnergy_smul]

theorem geometricDeficit_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ geometricDeficit n :=
  div_nonneg (cornerEnergy_nonneg (geometricGenerators_signed hn)) (by norm_num)

/-- The deficit is that of the actual unit-width compact convex cap. -/
theorem area_geometricCap {n : ℕ} (hn : 0 < n) :
    volume.real (cap (geometricGenerators n)) = 1 / 2 - geometricDeficit n := by
  first
  | exact area_unit_cap (geometricGenerators_sum hn)

theorem geometricDeficit_weighted_bounds (n : ℕ) :
    geometricNormalizer n ^ 2 * (n : ℝ) * (4 : ℝ) ^ n / 8 ≤ geometricDeficit n ∧
      geometricDeficit n ≤ 5 * geometricNormalizer n ^ 2 * (n : ℝ) * (4 : ℝ) ^ n / 24 := by
  first
  | have h := raw_cornerEnergy_bounds n
    have hlow := mul_le_mul_of_nonneg_left h.1 (sq_nonneg (geometricNormalizer n))
    have hupp := mul_le_mul_of_nonneg_left h.2 (sq_nonneg (geometricNormalizer n))
    rw [geometricDeficit_formula]
    constructor <;> nlinarith

theorem geometricNormalizer_scaled_bounds {n : ℕ} (hn : 0 < n) :
    3 ≤ geometricNormalizer n * (4 : ℝ) ^ n ∧
      geometricNormalizer n * (4 : ℝ) ^ n ≤ 4 := by
  first
  | have hk := geometricNormalizer_pos hn
    have hidentity := geometricNormalizer_identity hn
    have hpow : (4 : ℝ) ≤ 4 ^ n := by
      first
      | simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn
    have hk1 : geometricNormalizer n ≤ 1 := by
      first
      | unfold geometricNormalizer
        apply (div_le_one (by linarith : 0 < (4 : ℝ) ^ n - 1)).mpr
        linarith
    constructor <;> nlinarith

/-- Exponential lower control needed to turn the first crossing into a
logarithmic bound; no monotonicity of the deficit sequence is assumed. -/
theorem geometricDeficit_bounds {n : ℕ} (hn : 0 < n) :
    ((4 : ℝ) ^ n)⁻¹ ≤ geometricDeficit n ∧
      geometricDeficit n ≤ (10 / 3) * (n : ℝ) / (4 : ℝ) ^ n := by
  first
  | have hp : (0 : ℝ) < 4 ^ n := pow_pos (by norm_num) n
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hk := geometricNormalizer_scaled_bounds hn
    have hweight := geometricDeficit_weighted_bounds n
    have hsqlo : 9 ≤ (geometricNormalizer n * (4 : ℝ) ^ n) ^ 2 := by nlinarith
    have hsqup : (geometricNormalizer n * (4 : ℝ) ^ n) ^ 2 ≤ 16 := by nlinarith
    have hlo := mul_le_mul_of_nonneg_right hweight.1 hp.le
    have hup := mul_le_mul_of_nonneg_right hweight.2 hp.le
    have hnl := mul_le_mul_of_nonneg_left hsqlo hn0
    have hnu := mul_le_mul_of_nonneg_left hsqup hn0
    constructor
    · apply (inv_le_iff_one_le_mul₀ hp).mpr
      nlinarith
    · apply (le_div_iff₀ hp).mpr
      nlinarith

theorem geometricDeficit_tendsto_zero : Tendsto geometricDeficit atTop (𝓝 0) := by
  first
  | have hupper : Tendsto (fun n : ℕ => (10 / 3 : ℝ) * (n : ℝ) / (4 : ℝ) ^ n)
        atTop (𝓝 0) := by
      first
      | simpa [pow_one, mul_div_assoc] using
          (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)).const_mul
            (10 / 3 : ℝ)
    apply squeeze_zero' _ _ hupper
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact geometricDeficit_nonneg hn
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact (geometricDeficit_bounds hn).2

end VolumePolynomials.HalfZonotope
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/GeometricCornerFamily.lean -/

/- BEGIN SOURCE: VolumePolynomials/CompactKernelMass.lean -/
section


@[expose] public section

/-! # The exact compact-support mass test used by the lower witnesses -/

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace MeasureTheory

namespace VolumePolynomials

theorem inner_cornerMean_test_eq_mass {R : ℝ} (hR : 0 ≤ R)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hSupport : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) :
    ⟪cornerMean μ, cornerMean (cornerTestMeasure R)⟫_ℝ = μ.real univ := by
  first
  | rw [real_inner_comm]
    change ⟪cornerMean (cornerTestMeasure R), ∫ x, cornerFeature x ∂μ⟫_ℝ = _
    rw [← integral_inner (integrable_cornerFeature μ)]
    calc
      _ = ∫ _x, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hSupport] with x hx
        rw [real_inner_comm, inner_cornerFeature_mean, integral_cornerTestMeasure hR]
        exact cornerTestPotential_inside hx.1 hx.2
      _ = μ.real univ := by simp

/-- A measure supported on an interval has energy at least its squared mass
divided by the exact energy of the test measure. -/
theorem compact_mass_sq_le_energy {R : ℝ} (hR : 0 ≤ R)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hSupport : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) :
    (μ.real univ) ^ 2 ≤ (1 + R / 2) * ‖cornerMean μ‖ ^ 2 := by
  first
  | have hCS := abs_real_inner_le_norm (cornerMean μ) (cornerMean (cornerTestMeasure R))
    have hsq := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hCS
    rw [inner_cornerMean_test_eq_mass hR μ hSupport, sq_abs, mul_pow,
      norm_cornerMean_test_sq hR] at hsq
    simpa only [mul_comm] using hsq

theorem convolution_real_mass (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ ∗ ν).real univ = μ.real univ * ν.real univ := by
  first
  | have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    simp [Measure.conv, measureReal_def, Measure.map_apply hadd MeasurableSet.univ,
      ENNReal.toReal_mul]
    rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]

theorem convolution_interval_support {R S : ℝ} (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hν : ∀ᵐ y ∂ν, y ∈ Icc (-S) S) :
    ∀ᵐ z ∂(μ ∗ ν), z ∈ Icc (-(R + S)) (R + S) := by
  first
  | rw [Measure.conv]
    have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    apply (ae_map_iff (μ := μ.prod ν) (f := fun p : ℝ × ℝ => p.1 + p.2)
      (p := fun z : ℝ => z ∈ Icc (-(R + S)) (R + S))
      hadd.aemeasurable measurableSet_Icc).mpr
    apply (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := ν)
      (measurableSet_Icc.preimage hadd)).mpr
    filter_upwards [hμ] with x hx
    filter_upwards [hν] with y hy
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The convolution lower bound used in Proposition5.4, for every finite
positive measure supported in the stated interval. -/
theorem compact_convolution_mass_fourth_le_energy {R : ℝ} (hR : 0 ≤ R)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hSupport : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) :
    (μ.real univ) ^ 4 ≤ (1 + R) * ‖cornerMean (μ ∗ μ)‖ ^ 2 := by
  first
  | have h := compact_mass_sq_le_energy (add_nonneg hR hR) (μ ∗ μ)
      (convolution_interval_support μ μ hSupport hSupport)
    rw [convolution_real_mass] at h
    convert h using 1 <;> ring

end VolumePolynomials
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/CompactKernelMass.lean -/

/- BEGIN SOURCE: VolumePolynomials/GeometricCornerMeasure.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The actual measures of the geometrically separated finite caps -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal MeasureTheory

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

theorem rawGeometricGenerators_product (n : ℕ) :
    ∀ v ∈ rawGeometricGenerators n,
      4 * (v.1 * (-v.2)) = (4 : ℝ) ^ n := by
  first
  | induction n with
    | zero => simp [rawGeometricGenerators]
    | succ n ih =>
        intro v hv
        simp only [rawGeometricGenerators, List.mem_cons, List.mem_map] at hv
        rcases hv with rfl | ⟨w, hw, rfl⟩
        · simp [pow_succ, mul_comm]
        · have h := ih w hw
          simp only [stretchHorizontal_apply, pow_succ]
          nlinarith

def geometricWeight (n : ℕ) : ℝ :=
  geometricNormalizer n * Real.sqrt ((4 : ℝ) ^ n) / 2

theorem geometricWeight_nonneg {n : ℕ} (hn : 0 < n) :
    0 ≤ geometricWeight n := by
  first
  | exact div_nonneg (mul_nonneg (geometricNormalizer_pos hn).le (Real.sqrt_nonneg _))
      (by norm_num)

theorem geometricWeight_sq (n : ℕ) :
    geometricWeight n ^ 2 = geometricNormalizer n ^ 2 * (4 : ℝ) ^ n / 4 := by
  first
  | simp only [geometricWeight, div_pow, mul_pow,
      Real.sq_sqrt (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n)]
    norm_num

theorem edgeWeight_geometric {n : ℕ} (hn : 0 < n)
    {v : Plane} (hv : v ∈ geometricGenerators n) :
    (edgeWeight v : ℝ) = geometricWeight n := by
  first
  | obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have hs := rawGeometricGenerators_signed n w hw
    have hp := rawGeometricGenerators_product n w hw
    have hprod : 0 ≤ (geometricNormalizer n • w).1 *
        (-(geometricNormalizer n • w).2) := by
      first
      | simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        exact mul_nonneg (mul_nonneg (geometricNormalizer_pos hn).le hs.1)
          (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
            (geometricNormalizer_pos hn).le hs.2))
    have hsq : (edgeWeight (geometricNormalizer n • w) : ℝ) ^ 2 =
        geometricWeight n ^ 2 := by
      first
      | change (Real.sqrt ((geometricNormalizer n • w).1 *
          (-(geometricNormalizer n • w).2))) ^ 2 = _
        rw [Real.sq_sqrt hprod, geometricWeight_sq]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        nlinarith [congrArg (geometricNormalizer n ^ 2 * ·) hp]
    exact (sq_eq_sq₀ (edgeWeight _).coe_nonneg (geometricWeight_nonneg hn)).mp hsq

@[simp] theorem edgeMeasure_real_univ (v : Plane) :
    (edgeMeasure v).real univ = (edgeWeight v : ℝ) := by
  first
  | simp [edgeMeasure]

theorem cornerMeasure_real_univ (vs : List Plane) :
    (cornerMeasure vs).real univ = (vs.map (fun v => (edgeWeight v : ℝ))).sum := by
  first
  | induction vs with
    | nil => simp [cornerMeasure]
    | cons v vs ih => simp [cornerMeasure, measureReal_add_apply, ih, add_comm]

theorem geometric_cornerMeasure_mass {n : ℕ} (hn : 0 < n) :
    (cornerMeasure (geometricGenerators n)).real univ = (n : ℝ) * geometricWeight n := by
  first
  | rw [cornerMeasure_real_univ]
    have he : (geometricGenerators n).map (fun v => (edgeWeight v : ℝ)) =
        (geometricGenerators n).map (fun _ => geometricWeight n) := by
      first
      | apply List.map_congr_left
        intro v hv
        exact edgeWeight_geometric hn hv
    rw [he, List.map_const', List.sum_replicate]
    simp [geometricGenerators, nsmul_eq_mul]

theorem edgeSlope_pos_smul {t : ℝ} (ht : 0 < t) (v : Plane) :
    edgeSlope (t • v) = edgeSlope v := by
  first
  | unfold edgeSlope
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [neg_mul_eq_mul_neg, mul_div_mul_left _ _ ht.ne']

theorem rawGeometricGenerators_slope_bounds {n : ℕ}
    {v : Plane} (hv : v ∈ rawGeometricGenerators n) :
    edgeSlope v ∈ Icc (-(n : ℝ) * Real.log 4) ((n : ℝ) * Real.log 4) := by
  first
  | obtain ⟨ha, hb, hA, hB⟩ := rawGeometricGenerators_bounds n v hv
    have hpow : (0 : ℝ) < 4 ^ n := pow_pos (by norm_num) n
    have hapos : 0 < v.1 := by linarith
    have hbpos : 0 < -v.2 := by linarith
    have hpowone : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have hrlo : 1 / (4 : ℝ) ^ n ≤ (-v.2) / v.1 := by
      first
      | apply (div_le_div_iff₀ hpow hapos).mpr
        nlinarith
    have hrhi : (-v.2) / v.1 ≤ (4 : ℝ) ^ n := by
      first
      | apply (div_le_iff₀ hapos).mpr
        nlinarith
    have hlo := Real.log_le_log (div_pos (by norm_num) hpow) hrlo
    have hhi := Real.log_le_log (div_pos hbpos hapos) hrhi
    rw [Real.log_div one_ne_zero hpow.ne', Real.log_one, Real.log_pow] at hlo
    rw [Real.log_pow] at hhi
    exact ⟨by simpa [edgeSlope] using hlo, by simpa [edgeSlope] using hhi⟩

theorem geometricGenerators_slope_bounds {n : ℕ} (hn : 0 < n)
    {v : Plane} (hv : v ∈ geometricGenerators n) :
    edgeSlope v ∈ Icc (-(n : ℝ) * Real.log 4) ((n : ℝ) * Real.log 4) := by
  first
  | obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [edgeSlope_pos_smul (geometricNormalizer_pos hn)]
    exact rawGeometricGenerators_slope_bounds hw

theorem cornerMeasure_support {vs : List Plane} {s : Set ℝ}
    (hs : MeasurableSet s) (hvs : ∀ v ∈ vs, edgeSlope v ∈ s) :
    ∀ᵐ x ∂cornerMeasure vs, x ∈ s := by
  first
  | induction vs with
    | nil => simp [cornerMeasure]
    | cons v vs ih =>
        rw [cornerMeasure, ae_add_measure_iff]
        refine ⟨ih (fun w hw => hvs w (List.mem_cons_of_mem v hw)), ?_⟩
        apply Measure.ae_smul_measure _ (edgeWeight v)
        exact (ae_dirac_iff hs).mpr (hvs v List.mem_cons_self)

theorem geometric_cornerMeasure_support {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂cornerMeasure (geometricGenerators n),
      x ∈ Icc (-((n : ℝ) * Real.log 4)) ((n : ℝ) * Real.log 4) := by
  first
  | apply cornerMeasure_support measurableSet_Icc
    intro v hv
    simpa only [neg_mul] using geometricGenerators_slope_bounds hn hv

def geometricConvolutionDeficit (n : ℕ) : ℝ :=
  ‖cornerMean (cornerMeasure (geometricGenerators n) ∗
    cornerMeasure (geometricGenerators n))‖ ^ 2 / 2

theorem geometricConvolutionDeficit_nonneg (n : ℕ) :
    0 ≤ geometricConvolutionDeficit n := div_nonneg (sq_nonneg _) (by norm_num)

theorem geometricConvolution_mass_bound {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) * geometricWeight n) ^ 4 ≤
      2 * (1 + (n : ℝ) * Real.log 4) * geometricConvolutionDeficit n := by
  first
  | have hR : 0 ≤ (n : ℝ) * Real.log 4 :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num))
    have h := compact_convolution_mass_fourth_le_energy hR
      (cornerMeasure (geometricGenerators n)) (geometric_cornerMeasure_support hn)
    rw [geometric_cornerMeasure_mass hn] at h
    dsimp only [geometricConvolutionDeficit]
    nlinarith

theorem log_four_le_two : Real.log (4 : ℝ) ≤ 2 := by
  first
  | have h : Real.log (2 : ℝ) ≤ 1 := by
      first
      | have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      first
      | convert Real.log_pow (2 : ℝ) 2 using 1 <;> norm_num
    rw [he]
    linarith

theorem geometricDeficit_weight_bounds (n : ℕ) :
    (n : ℝ) * geometricWeight n ^ 2 / 2 ≤ geometricDeficit n ∧
      geometricDeficit n ≤ (5 / 6) * (n : ℝ) * geometricWeight n ^ 2 := by
  first
  | have h := geometricDeficit_weighted_bounds n
    rw [geometricWeight_sq]
    constructor <;> nlinarith

/-- A bound of logarithmic size on the full unbounded finite family. The
quantity on the left is the genuine exponential-kernel convolution energy. -/
theorem geometricConvolutionDeficit_lower {n : ℕ} (hn : 0 < n) :
    (6 / 25) * (n : ℝ) * geometricDeficit n ^ 2 ≤ geometricConvolutionDeficit n := by
  first
  | have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hδ := geometricDeficit_nonneg hn
    have hη := geometricConvolutionDeficit_nonneg n
    have hw := geometricWeight_nonneg hn
    have hupper := (geometricDeficit_weight_bounds n).2
    have hsq : geometricDeficit n ^ 2 ≤
        ((5 / 6) * (n : ℝ) * geometricWeight n ^ 2) ^ 2 := by
      first
      | exact (sq_le_sq₀ hδ (by positivity)).mpr hupper
    have hmass := geometricConvolution_mass_bound hn
    have hlog : 1 + (n : ℝ) * Real.log 4 ≤ 3 * n := by
      first
      | nlinarith [mul_le_mul_of_nonneg_left log_four_le_two hn0.le]
    have hηbound : ((n : ℝ) * geometricWeight n) ^ 4 ≤
        6 * n * geometricConvolutionDeficit n := by
      first
      | nlinarith [mul_le_mul_of_nonneg_right hlog hη]
    have hsquared := mul_le_mul_of_nonneg_left hsq (sq_nonneg (n : ℝ))
    have hfinal : (n : ℝ) * ((6 / 25) * n * geometricDeficit n ^ 2) ≤
        (n : ℝ) * geometricConvolutionDeficit n := by
      first
      | nlinarith
    exact Iff.mp (mul_le_mul_iff_right₀ hn0) hfinal

end VolumePolynomials.HalfZonotope
end -- closes the original EOF section from source line 12
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/GeometricCornerMeasure.lean -/

/- BEGIN SOURCE: VolumePolynomials/GeometricCornerInterpolation.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Every small deficit is attained by an explicit finite cap -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology MeasureTheory

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

@[simp] theorem geometricDeficit_one : geometricDeficit 1 = 1 / 2 := by
  first
  | norm_num [geometricDeficit, geometricGenerators, geometricNormalizer,
      rawGeometricGenerators, cornerEnergy]

/-- A first crossing, not an assumption of monotonicity, selects a finite
member for every positive deficit at most one half. -/
theorem exists_geometricDeficit_crossing {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ n : ℕ, 0 < n ∧ δ ≤ geometricDeficit n ∧ geometricDeficit (n + 1) < δ := by
  first
  | have hevent : ∀ᶠ n : ℕ in atTop, geometricDeficit n < δ :=
      (tendsto_order.mp geometricDeficit_tendsto_zero).2 δ hδ
    have hex : ∃ n : ℕ, 0 < n ∧ geometricDeficit n < δ := by
      first
      | obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop (1 : ℕ)).and hevent).exists
        exact ⟨n, hn, hlt⟩
    let N := Nat.find hex
    have hN : 0 < N ∧ geometricDeficit N < δ := Nat.find_spec hex
    have hN1 : N ≠ 1 := by
      first
      | intro heq
        have h := hN.2
        rw [heq, geometricDeficit_one] at h
        linarith
    have hN2 : 2 ≤ N := by omega
    refine ⟨N - 1, by omega, ?_, ?_⟩
    · by_contra h
      have hp : 0 < N - 1 ∧ geometricDeficit (N - 1) < δ :=
        ⟨by omega, lt_of_not_ge h⟩
      exact Nat.find_min hex (by omega : N - 1 < Nat.find hex) hp
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ N)] using hN.2

theorem logarithm_le_crossing_index {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hcross : geometricDeficit (n + 1) < δ) :
    Real.log (1 / δ) ≤ 4 * n := by
  first
  | have hA : (0 : ℝ) < 4 ^ (n + 1) := pow_pos (by norm_num) _
    have hlo : 1 / (4 : ℝ) ^ (n + 1) < δ := by
      first
      | simpa only [one_div] using
          lt_of_le_of_lt (geometricDeficit_bounds (Nat.succ_pos n)).1 hcross
    have hmul : 1 < δ * (4 : ℝ) ^ (n + 1) := (div_lt_iff₀ hA).mp hlo
    have hdiv : 1 / δ ≤ (4 : ℝ) ^ (n + 1) :=
      (div_le_iff₀ hδ).mpr (by nlinarith)
    have hlog := Real.log_le_log (div_pos (by norm_num) hδ) hdiv
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hbound := mul_le_mul_of_nonneg_left log_four_le_two
      (by positivity : (0 : ℝ) ≤ n + 1)
    nlinarith

/-- The square-root interpolation parameter is in the entire interval `[0,1]`
and attains the desired deficit exactly. -/
theorem geometric_interpolation_parameter {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 0 < n) (hδn : δ ≤ geometricDeficit n) :
    Real.sqrt (δ / geometricDeficit n) ∈ Icc (0 : ℝ) 1 ∧
      Real.sqrt (δ / geometricDeficit n) ^ 2 * geometricDeficit n = δ := by
  first
  | have hdn : 0 < geometricDeficit n := lt_of_lt_of_le hδ hδn
    have hq : 0 ≤ δ / geometricDeficit n := (div_pos hδ hdn).le
    have hq1 : δ / geometricDeficit n ≤ 1 := (div_le_one hdn).mpr hδn
    have hsquare := Real.sq_sqrt hq
    refine ⟨⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
    · nlinarith [Real.sqrt_nonneg (δ / geometricDeficit n)]
    · rw [hsquare]
      exact div_mul_cancel₀ δ hdn.ne'

/-- All positive sufficiently small deficits occur in actual finite compact
convex unit-width caps; this is not merely a sequence of finite examples. -/
theorem exists_cap_with_exact_deficit {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ (n : ℕ) (t : ℝ), 0 < n ∧ t ∈ Icc (0 : ℝ) 1 ∧
      volume.real (cap (interpolatedGenerators t (geometricGenerators n))) = 1 / 2 - δ ∧
      (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤
        t ^ 4 * geometricConvolutionDeficit n := by
  first
  | obtain ⟨n, hn, hδn, hcross⟩ := exists_geometricDeficit_crossing hδ hδhalf
    let t := Real.sqrt (δ / geometricDeficit n)
    obtain ⟨ht, hscale⟩ := geometric_interpolation_parameter hδ hn hδn
    have harea : volume.real (cap (interpolatedGenerators t (geometricGenerators n))) =
        1 / 2 - δ := by
      first
      | rw [area_interpolated_cap ht (geometricGenerators_signed hn) (geometricGenerators_sum hn),
          area_geometricCap hn]
        nlinarith
    refine ⟨n, t, hn, ht, harea, ?_⟩
    have hη := mul_le_mul_of_nonneg_left (geometricConvolutionDeficit_lower hn)
      (by positivity : 0 ≤ t ^ 4)
    have hsquare : t ^ 4 * geometricDeficit n ^ 2 = δ ^ 2 := by
      first
      | have hs := congrArg (fun x : ℝ => x ^ 2) hscale
        dsimp only [t] at *
        nlinarith
    have hlog := mul_le_mul_of_nonneg_left (logarithm_le_crossing_index hδ hn hcross)
      (sq_nonneg δ)
    nlinarith

end VolumePolynomials.HalfZonotope
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/GeometricCornerInterpolation.lean -/

/- BEGIN SOURCE: VolumePolynomials/FiniteCapLowerWitness.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # A continuous range of actual finite caps with a logarithmic interaction gap

All sets and areas in the theorem are literal convex sets and Lebesgue areas.
Identification of the interaction cap with the mixed-volume functional remains
the distinct geometric assertion of Proposition 4.3.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal MeasureTheory

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

theorem edgeWeight_smul (t : ℝ≥0) {v : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) :
    edgeWeight ((t : ℝ) • v) = t * edgeWeight v := by
  first
  | apply NNReal.eq
    change Real.sqrt ((t * v.1) * (-(t * v.2))) =
      (t : ℝ) * Real.sqrt (v.1 * (-v.2))
    rw [show (t * v.1) * (-(t * v.2)) =
      (t : ℝ) ^ 2 * (v.1 * (-v.2)) by ring,
      Real.sqrt_mul (sq_nonneg (t : ℝ)), Real.sqrt_sq t.coe_nonneg]

theorem edgeMeasure_pos_smul (t : ℝ≥0) (ht : t ≠ 0) {v : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) :
    edgeMeasure ((t : ℝ) • v) = t • edgeMeasure v := by
  first
  | have htpos : (0 : ℝ) < t := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
    rw [edgeMeasure, edgeWeight_smul t hv, edgeSlope_pos_smul htpos, mul_smul]
    rfl

theorem cornerMeasure_pos_smul (t : ℝ≥0) (ht : t ≠ 0) {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerMeasure (vs.map (fun v => (t : ℝ) • v)) = t • cornerMeasure vs := by
  first
  | induction vs with
    | nil => simp [cornerMeasure]
    | cons v vs ih =>
        rw [List.map_cons, cornerMeasure, cornerMeasure,
          ih (fun w hw => hv w (List.mem_cons_of_mem v hw)),
          edgeMeasure_pos_smul t ht (hv v List.mem_cons_self), smul_add]

theorem cornerMeasure_interpolated {t : ℝ} (ht : 0 < t) {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerMeasure (interpolatedGenerators t vs) =
      (NNReal.mk t ht.le) • cornerMeasure vs := by
  first
  | have htne : (NNReal.mk t ht.le) ≠ 0 := by
      first
      | intro h
        have he := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
        exact ht.ne' he
    simp only [interpolatedGenerators, cornerMeasure]
    have hhorizontal : edgeMeasure (1 - t, 0) = 0 := by simp [edgeMeasure, edgeWeight]
    have hvertical : edgeMeasure (0, -(1 - t)) = 0 := by simp [edgeMeasure, edgeWeight]
    rw [hhorizontal, hvertical, add_zero, add_zero]
    exact cornerMeasure_pos_smul (NNReal.mk t ht.le) htne hv

theorem cornerMean_nnreal_smul (t : ℝ≥0) (μ : Measure ℝ) :
    cornerMean (t • μ) = (t : ℝ) • cornerMean μ := by
  first
  | simp only [cornerMean, integral_smul_nnreal_measure, NNReal.smul_def]

theorem self_convolution_energy_nnreal_smul (t : ℝ≥0)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ‖cornerMean ((t • μ) ∗ (t • μ))‖ ^ 2 =
      (t : ℝ) ^ 4 * ‖cornerMean (μ ∗ μ)‖ ^ 2 := by
  first
  | rw [conv_nnreal_smul, cornerMean_nnreal_smul, norm_smul]
    simp only [NNReal.coe_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg t.coe_nonneg t.coe_nonneg)]
    ring

theorem area_interpolated_self_interaction {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    volume.real (cap (interactionGenerators
      (interpolatedGenerators t (geometricGenerators n))
      (interpolatedGenerators t (geometricGenerators n)))) =
        1 / 2 - t ^ 4 * geometricConvolutionDeficit n := by
  first
  | rw [area_self_interaction_cap
        (interpolatedGenerators_signed ⟨ht.1.le, ht.2⟩ (geometricGenerators_signed hn))
        (interpolatedGenerators_sum t (geometricGenerators_sum hn)),
      cornerMeasure_interpolated ht.1 (geometricGenerators_signed hn),
      self_convolution_energy_nnreal_smul]
    dsimp only [geometricConvolutionDeficit, NNReal.coe_mk]
    ring

/-- A full interval of target deficits, with a single positive absolute lower
constant. Both the input and interaction are explicit finite caps. -/
theorem finite_caps_logarithmic_lower_gap {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ vs : List Plane,
      (∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) ∧ vs.sum = (1, -1) ∧
      volume.real (cap vs) = 1 / 2 - δ ∧
      (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤
        1 / 2 - volume.real (cap (interactionGenerators vs vs)) := by
  first
  | obtain ⟨n, hn, hδn, hcross⟩ := exists_geometricDeficit_crossing hδ hδhalf
    let t := Real.sqrt (δ / geometricDeficit n)
    have hdn : 0 < geometricDeficit n := lt_of_lt_of_le hδ hδn
    have htpos : 0 < t := Real.sqrt_pos.mpr (div_pos hδ hdn)
    obtain ⟨ht, hscale⟩ := geometric_interpolation_parameter hδ hn hδn
    refine ⟨interpolatedGenerators t (geometricGenerators n),
      interpolatedGenerators_signed ht (geometricGenerators_signed hn),
      interpolatedGenerators_sum t (geometricGenerators_sum hn), ?_, ?_⟩
    · rw [area_interpolated_cap ht (geometricGenerators_signed hn) (geometricGenerators_sum hn),
        area_geometricCap hn]
      nlinarith
    · rw [area_interpolated_self_interaction hn ⟨htpos, ht.2⟩]
      have hη := mul_le_mul_of_nonneg_left (geometricConvolutionDeficit_lower hn)
        (by positivity : 0 ≤ t ^ 4)
      have hsquare : t ^ 4 * geometricDeficit n ^ 2 = δ ^ 2 := by
        first
        | have hs := congrArg (fun x : ℝ => x ^ 2) hscale
          dsimp only [t] at *
          nlinarith
      have hlog := mul_le_mul_of_nonneg_left (logarithm_le_crossing_index hδ hn hcross)
        (sq_nonneg δ)
      nlinarith

end VolumePolynomials.HalfZonotope
end -- closes the original EOF section from source line 16
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FiniteCapLowerWitness.lean -/

/- BEGIN SOURCE: VolumePolynomials/FiniteRepresentedPolygons.lean -/
section
/-
The active-constraint proof is generalized from
vendor/openai-math/ProjectionVolume/FiniteVertices.lean, commit
adc7f1241b42e322a6451854ab7e4b4c146bf78a, already vendored in this project.
Released under the Apache License 2.0; see vendor/openai-math/LICENSE.
The generalization removes unit-normal, distinctness and strict-interior
assumptions, retaining the same finite active-pattern argument.
-/


@[expose] public section
set_option autoImplicit false

/-! # Finite edge representations give actual polygons

An extreme point of a finite system of linear inequalities is determined by
its active constraints, even when the system has empty interior. This proves
that the compact Minkowski summands used in the edge construction are finite
convex hulls. No polygonality of an erosion is assumed.
-/

noncomputable section
open Set MeasureTheory Filter Metric Module
open scoped Topology Pointwise BigOperators RealInnerProductSpace

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def finiteInequalities {ι : Type*} (l : ι → E →L[ℝ] ℝ) (b : ι → ℝ) : Set E :=
  {x | ∀ i, l i x ≤ b i}

theorem finiteInequalities_extreme_unique {ι : Type*} [Fintype ι]
    (l : ι → E →L[ℝ] ℝ) (b : ι → ℝ) {x y : E}
    (hx : x ∈ (finiteInequalities l b).extremePoints ℝ)
    (ha : ∀ i, l i x = b i → l i y = b i) : y = x := by
  first
  | classical
    exact PolyhedralSupport.extreme_active_unique l b hx ha

theorem compact_finiteInequalities_isFiniteHull {ι : Type*} [Fintype ι]
    (l : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (hc : IsCompact (finiteInequalities l b)) :
    IsFiniteHull (finiteInequalities l b) := by
  first
  | classical
    let active (x : E) : Finset ι := Finset.univ.filter (fun i => l i x = b i)
    have hinj : Set.InjOn active ((finiteInequalities l b).extremePoints ℝ) := by
      first
      | intro x hx y _ hxy
        apply (finiteInequalities_extreme_unique l b hx ?_).symm
        intro i hix
        have hm : i ∈ active x := by simp [active, hix]
        rw [hxy] at hm
        exact (Finset.mem_filter.mp hm).2
    have hfinite : ((finiteInequalities l b).extremePoints ℝ).Finite :=
      (Set.toFinite (Set.univ : Set (Finset ι))).of_injOn (fun _ _ => Set.mem_univ _) hinj
    have hconv : Convex ℝ (finiteInequalities l b) := by
      first
      | simp only [finiteInequalities, Set.ofPred_forall]
        exact convex_iInter (fun i => (convex_Iic (b i)).linear_preimage (l i).toLinearMap)
    refine ⟨_, hfinite, ?_⟩
    have h := closure_convexHull_extremePoints hc hconv
    rw [hfinite.isClosed_convexHull ℝ |>.closure_eq] at h
    exact h.symm

/-- A compact convex summand of a full-dimensional polytope is a polytope.
The summand itself may have arbitrary affine dimension. -/
theorem finiteHull_of_fullDimensional_sum (Q R : ConvexBody E)
    (hpoly : IsFiniteHull ((Q + R : ConvexBody E) : Set E))
    (hint : (interior ((Q + R : ConvexBody E) : Set E)).Nonempty) : IsFiniteHull (Q : Set E) := by
  first
  | let T : E ≃L[ℝ] Euclidean (finrank ℝ E) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    have hmap := hpoly.linear_image T.toLinearMap
    have himage : (interior (T '' ((Q + R : ConvexBody E) : Set E))).Nonempty := by
      first
      | have hi : T '' interior ((Q + R : ConvexBody E) : Set E) =
            interior (T '' ((Q + R : ConvexBody E) : Set E)) := by
          simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using
            T.toHomeomorph.image_interior ((Q + R : ConvexBody E) : Set E)
        rw [← hi]
        exact hint.image T
    obtain ⟨m, P, hP⟩ := hmap.has_halfspaces himage
    let l : Fin m → E →L[ℝ] ℝ := fun i => (innerSL ℝ (P.normal i)).comp T.toContinuousLinearMap
    have hC (x : E) : x ∈ Q + R ↔ ∀ i, l i x ≤ P.offset i := by
      first
      | change x ∈ (Q + R : ConvexBody E) ↔ T x ∈ P.body
        rw [hP]
        constructor
        · exact fun hx => ⟨x, hx, rfl⟩
        · rintro ⟨y, hy, hxy⟩
          exact T.injective hxy ▸ hy
    have heq : (Q : Set E) = finiteInequalities l
        (fun i => P.offset i - SupportGeometry.support (R : Set E) (l i)) := by
      first
      | ext x
        constructor
        · intro hx i
          obtain ⟨r, hr, hmax⟩ := SupportGeometry.exists_support R.isCompact R.nonempty (l i)
          have h := (hC (x + r)).mp (Set.mem_add.mpr ⟨x, hx, r, hr, rfl⟩) i
          rw [map_add, hmax] at h
          linarith
        · intro hx
          apply Iff.mpr (BodySupport.mem_iff_le_support Q)
          intro f
          obtain ⟨r, hr, hmax⟩ := SupportGeometry.exists_support R.isCompact R.nonempty f
          have hxr : x + r ∈ Q + R := (hC (x + r)).mpr (fun i => by
            have hi := hx i
            have hs := SupportGeometry.le_support R.isCompact (l i) hr
            rw [map_add]
            linarith)
          have hs := SupportGeometry.le_support (Q + R).isCompact f hxr
          change f (x + r) ≤ SupportGeometry.support ((Q : Set E) + (R : Set E)) f at hs
          rw [map_add, hmax, SupportGeometry.support_add Q.isCompact Q.nonempty R.isCompact R.nonempty] at hs
          change f x ≤ SupportGeometry.support (Q : Set E) f
          linarith
    rw [heq]
    apply compact_finiteInequalities_isFiniteHull
    rw [← heq]
    exact Q.isCompact

end VolumePolynomials.PolytopeGeometry

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarInteraction PolytopeGeometry OAI.Paper092

theorem triangleSum_finiteHull {ι : Type*} [Fintype ι] (e : ι → Plane) :
    IsFiniteHull (triangleSum e : Set Plane) := by
  first
  | rw [triangleSum, coe_sum_body]
    exact IsFiniteHull.sum Finset.univ (fun i => (triangleFromEdge (e i) : Set Plane))
      (fun i _ => rightTriangle_finiteHull _ _)

theorem finiteHull_translateBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) (v : E) (hK : IsFiniteHull (K : Set E)) :
    IsFiniteHull (translateBody v K : Set E) := (IsFiniteHull.singleton v).add hK

theorem interior_nonempty_of_area_pos (K : ConvexBody Plane)
    (ha : 0 < volume.real (K : Set Plane)) : (interior (K : Set Plane)).Nonempty := by
  first
  | by_contra hn
    have hempty := Set.not_nonempty_iff_eq_empty.mp hn
    have hzero := K.convex.addHaar_frontier (volume : Measure Plane)
    rw [frontier, K.isClosed.closure_eq, hempty, Set.diff_empty] at hzero
    rw [measureReal_def, hzero, ENNReal.toReal_zero] at ha
    exact lt_irrefl 0 ha

/-- Every unit-width body with an actual finite mixed-area representation
is a finite convex hull, including degenerate cases. -/
theorem Represents.finiteHull_of_unit_widths {ι : Type*} [Fintype ι]
    {Q : ConvexBody Plane} {e : ι → Plane} (hQ : Represents Q e)
    (hw : width Q = 1) (hh : height Q = 1) : IsFiniteHull (Q : Set Plane) := by
  first
  | obtain ⟨v, hv⟩ := hQ.triangleSum_eq_translate
    have hrect : boundingRectangle Q = unitSquare := by
      first
      | simp only [boundingRectangle, hw, hh, one_smul, unitSquare]
    rw [hrect] at hv
    have hpoly := finiteHull_translateBody (triangleSum e) (-v) (triangleSum_finiteHull e)
    rw [hv, translateBody_translate, neg_add_cancel, translateBody_zero] at hpoly
    have harea : 0 < volume.real ((Q + unitSquare : ConvexBody Plane) : Set Plane) := by
      first
      | rw [area_add volume plane_finrank, unitSquare_area]
        have hQarea : 0 ≤ volume.real (Q : Set Plane) := measureReal_nonneg
        have hmix := mixedArea_nonnegative volume Q unitSquare
        linarith
    exact finiteHull_of_fullDimensional_sum Q unitSquare hpoly (interior_nonempty_of_area_pos _ harea)

end VolumePolynomials.PlanarEdges
end -- closes the original EOF section from source line 25
end -- closes the original EOF section from source line 14
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FiniteRepresentedPolygons.lean -/

/- BEGIN SOURCE: VolumePolynomials/LowerInteractionWitness.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Actual mixed-volume witnesses for the logarithmic lower gap

A finite decreasing chain is closed by its diagonal edge. The balanced-edge
construction produces an actual body with that finite mixed-area
representation. Its interaction body is therefore identified by Proposition
4.3, and its area is exactly the finite convolution energy used in Section 5.3.
-/

noncomputable section
open Set MeasureTheory Matrix
open scoped Topology Pointwise BigOperators ComplexConjugate NNReal

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092
open HalfZonotope

def closedChainEdges (vs : List Plane) : Sum (Fin vs.length) (Fin 1) → Plane :=
  Sum.elim vs.get (fun _ => (-1, 1))

theorem sum_get_map {α β : Type*} [AddCommMonoid β] (xs : List α) (f : α → β) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  first
  | rw [← List.sum_ofFn, List.ofFn_comp', List.ofFn_get]

theorem closedChainEdges_balanced {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hs : vs.sum = (1, -1)) :
    (∑ i, max (closedChainEdges vs i).1 0) = 1 ∧
    (∑ i, max (-(closedChainEdges vs i).1) 0) = 1 ∧
    (∑ i, max (closedChainEdges vs i).2 0) = 1 ∧
    (∑ i, max (-(closedChainEdges vs i).2) 0) = 1 := by
  first
  | have hx (i : Fin vs.length) : 0 ≤ (vs.get i).1 := (hv _ (List.get_mem _ _)).1
    have hy (i : Fin vs.length) : (vs.get i).2 ≤ 0 := (hv _ (List.get_mem _ _)).2
    have hsum : (∑ i : Fin vs.length, vs.get i) = vs.sum := by
      rw [← List.sum_ofFn, List.ofFn_get]
    have hsx : (∑ i : Fin vs.length, (vs.get i).1) = 1 := by
      rw [← Prod.fst_sum, hsum, hs]
    have hsy : (∑ i : Fin vs.length, (vs.get i).2) = -1 := by
      rw [← Prod.snd_sum, hsum, hs]
    simp only [closedChainEdges, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fin.sum_univ_one, max_eq_left (hx _), max_eq_right (neg_nonpos.mpr (hx _)),
      max_eq_right (hy _), max_eq_left (neg_nonneg.mpr (hy _)), Finset.sum_const_zero,
      Finset.sum_neg_distrib, hsx, hsy]
    norm_num

theorem slopeAtom_eq_edgeMeasure {v : Plane} (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) :
    slopeAtom v = edgeMeasure v := by
  first
  | simp only [slopeAtom, atomWeight, atomSlope, edgeMeasure, edgeWeight, edgeSlope,
      abs_of_nonneg hv.1, abs_of_nonpos hv.2]

theorem cornerAtom_decreasing {v : Plane} (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (i j : Fin 2) :
    cornerAtom v i j = if i = 0 ∧ j = 1 then edgeMeasure v else 0 := by
  first
  | by_cases hx : v.1 = 0
    · rw [cornerAtom_axis (Or.inl hx)]
      simp [edgeMeasure, edgeWeight, hx]
    by_cases hy : v.2 = 0
    · rw [cornerAtom_axis (Or.inr hy)]
      simp [edgeMeasure, edgeWeight, hy]
    have hyneg : v.2 < 0 := lt_of_le_of_ne hv.2 hy
    simp only [cornerAtom, signIndex, if_pos hv.1, if_neg (not_le_of_gt hyneg),
      slopeAtom_eq_edgeMeasure hv, eq_comm]

theorem cornerMeasure_eq_sum (vs : List Plane) :
    cornerMeasure vs = (vs.map edgeMeasure).sum := by
  first
  | induction vs with
    | nil => rfl
    | cons v vs ih => simp only [cornerMeasure, List.map_cons, List.sum_cons, ih, add_comm]

/-- A two-by-two matrix with zero diagonal and the specified off-diagonal entries. -/
def offDiagonalPair {α : Type*} [Zero α] (x y : α) : Matrix (Fin 2) (Fin 2) α :=
  fun i j => if i = j then 0 else if i = 0 then x else y

theorem closedChain_cornerMatrix {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerMatrix (closedChainEdges vs) =
      offDiagonalPair (cornerMeasure vs) (Measure.dirac 0) := by
  first
  | apply Matrix.ext
    intro i j
    simp only [cornerMatrix, closedChainEdges, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one]
    simp_rw [cornerAtom_decreasing (hv _ (List.get_mem _ _))]
    have hsum : (∑ k : Fin vs.length, edgeMeasure (vs.get k)) = cornerMeasure vs := by
      first
      | rw [sum_get_map, cornerMeasure_eq_sum]
    fin_cases i <;> fin_cases j <;>
      simp [cornerAtom, signIndex, slopeAtom, atomWeight, atomSlope, hsum, cornerMeasure_eq_sum,
        offDiagonalPair]

theorem closedChain_secondMoment {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    slopeSecondMoment (cornerMatrix (closedChainEdges vs)) =
      1 + ‖cornerMean (cornerMeasure vs)‖ ^ 2 := by
  first
  | letI : ∀ i j : Fin 2,
        IsFiniteMeasure (offDiagonalPair (cornerMeasure vs) (Measure.dirac 0) i j) := by
      intro i j
      unfold offDiagonalPair
      split_ifs <;> infer_instance
    rw [closedChain_cornerMatrix hv, slopeSecondMoment_eq_entry_energies]
    simp [offDiagonalPair, Fin.sum_univ_two, cornerMean, norm_cornerFeature] <;> ring

theorem matrixSecondTrace_offDiagonal_self (z : ℂ) :
    matrixSecondTrace ((offDiagonalPair z 1)ᴴ * offDiagonalPair z 1) =
      1 + Complex.normSq (z * z) := by
  first
  | simp [offDiagonalPair, matrixSecondTrace_eq_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem closedChain_interactionMoment {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    slopeInteractionMoment (cornerMatrix (closedChainEdges vs))
        (cornerMatrix (closedChainEdges vs)) =
      1 + ‖cornerMean (cornerMeasure vs ∗ cornerMeasure vs)‖ ^ 2 := by
  first
  | have hf (ξ : ℝ) : slopeFourierMatrix (cornerMatrix (closedChainEdges vs)) ξ =
        offDiagonalPair (charFun (cornerMeasure vs) ξ) 1 := by
      first
      | rw [closedChain_cornerMatrix hv]
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [slopeFourierMatrix, offDiagonalPair, charFun_apply_real]
    have htrace (ξ : ℝ) :
        matrixSecondTrace ((slopeFourierMatrix (cornerMatrix (closedChainEdges vs)) ξ)ᴴ *
          slopeFourierMatrix (cornerMatrix (closedChainEdges vs)) ξ) =
        1 + Complex.normSq (charFun (cornerMeasure vs ∗ cornerMeasure vs) ξ) := by
      first
      | rw [hf, matrixSecondTrace_offDiagonal_self, charFun_conv]
    simp only [slopeInteractionMoment, htrace]
    rw [integral_add (integrable_const 1)
      (integrable_spectral_normSq (cornerMeasure vs ∗ cornerMeasure vs)), corner_spectral_energy]
    simp

theorem closedChain_body_area {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hs : vs.sum = (1, -1))
    {B : ConvexBody Plane} (hB : Represents B (closedChainEdges vs))
    (hw : width B = 1) (hh : height B = 1) :
    volume.real (B : Set Plane) = volume.real (cap vs) := by
  first
  | have h := hB.unit_second_moment hw hh
    rw [closedChain_secondMoment hv] at h
    rw [area_unit_cap hs, cornerEnergy_eq_mean_norm hv]
    linarith

theorem closedChain_interaction_area {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hs : vs.sum = (1, -1))
    {Q : ConvexBody Plane}
    (hQ : Represents Q (completedEdges (productEdges (closedChainEdges vs) (closedChainEdges vs))))
    (hw : width Q = 1) (hh : height Q = 1) :
    volume.real (Q : Set Plane) = volume.real (cap (interactionGenerators vs vs)) := by
  first
  | have h := hQ.unit_second_moment hw hh
    rw [productEdge_secondMoment, closedChain_interactionMoment hv] at h
    rw [area_self_interaction_cap hv hs]
    linarith

/-- The lower bound in Corollary 5.3 is attained by actual inputs and their
actual three-dimensional mixed-volume interaction, for every real deficit
in the stated interval. It is not restricted to a sequence of deficits. -/
theorem logarithmic_lower_interaction_witness {δ : ℝ}
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ B Q : ConvexBody Plane, width B = 1 ∧ height B = 1 ∧
      volume.real (B : Set Plane) = 1 / 2 - δ ∧ IsInteraction B B Q ∧
      (1 / 2 - δ ≤ volume.real (Q : Set Plane)) ∧
      (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤ 1 / 2 - volume.real (Q : Set Plane) := by
  first
  | obtain ⟨vs, hv, hs, harea, hgap⟩ := finite_caps_logarithmic_lower_gap hδ hδhalf
    have hbal := closedChainEdges_balanced hv hs
    obtain ⟨B, hB, hBw, hBh⟩ := exists_body_of_balanced_edges (closedChainEdges vs)
      hbal.1 hbal.2.1 hbal.2.2.1 hbal.2.2.2
    obtain ⟨Q, hQw, hQh, hQV, hQa, hQrep⟩ := finite_interaction_body hB hB hBw hBh hBw hBh
    have hBa := (closedChain_body_area hv hs hB hBw hBh).trans harea
    have hQarea := closedChain_interaction_area hv hs hQrep hQw hQh
    refine ⟨B, Q, hBw, hBh, hBa, ⟨hQw, hQh, hQV⟩, ?_, ?_⟩
    · simpa only [max_self, hBa] using hQa
    · rw [hQarea]
      exact hgap

theorem logarithmic_lower_polygon_interaction_witness {δ : ℝ}
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ B Q : ConvexBody Plane,
      PolytopeGeometry.IsFiniteHull (B : Set Plane) ∧
      PolytopeGeometry.IsFiniteHull (Q : Set Plane) ∧
      width B = 1 ∧ height B = 1 ∧ volume.real (B : Set Plane) = 1 / 2 - δ ∧
      IsInteraction B B Q ∧ (1 / 2 - δ ≤ volume.real (Q : Set Plane)) ∧
      (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤ 1 / 2 - volume.real (Q : Set Plane) := by
  first
  | obtain ⟨vs, hv, hs, harea, hgap⟩ := finite_caps_logarithmic_lower_gap hδ hδhalf
    have hbal := closedChainEdges_balanced hv hs
    obtain ⟨B, hB, hBw, hBh⟩ := exists_body_of_balanced_edges (closedChainEdges vs)
      hbal.1 hbal.2.1 hbal.2.2.1 hbal.2.2.2
    obtain ⟨Q, hQw, hQh, hQV, hQa, hQrep⟩ := finite_interaction_body hB hB hBw hBh hBw hBh
    have hBa := (closedChain_body_area hv hs hB hBw hBh).trans harea
    have hQarea := closedChain_interaction_area hv hs hQrep hQw hQh
    refine ⟨B, Q, hB.finiteHull_of_unit_widths hBw hBh,
      hQrep.finiteHull_of_unit_widths hQw hQh, hBw, hBh, hBa,
      ⟨hQw, hQh, hQV⟩, ?_, ?_⟩
    · simpa only [max_self, hBa] using hQa
    · rw [hQarea]
      exact hgap

end VolumePolynomials.PlanarInteraction
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/LowerInteractionWitness.lean -/

/- BEGIN SOURCE: VolumePolynomials/ThresholdScalar.lean -/
section


@[expose] public section

/-!
# Exact scalar optimization in the logarithmic slice

These are identities and inequalities in real numbers used in equations (5.7)
and (5.8) of the supplied paper. Their assumptions are stated explicitly; no
geometric statement about mixed volumes is built into their definitions.
-/

namespace VolumePolynomials

/-- The larger root used in Section 5.4. -/
noncomputable def comparisonRoot (s : ℝ) : ℝ :=
  (1 + s + Real.sqrt (1 + s ^ 2)) / 2

/-- The comparison area deficit. -/
noncomputable def comparisonDeficit (s : ℝ) : ℝ :=
  s / (4 * comparisonRoot s ^ 2)

/-- The scalar lower bound after normalizing the three planar bodies. -/
noncomputable def sliceLowerBound (s δ η : ℝ) : ℝ :=
  (1 + s - Real.sqrt (4 * s * δ * (1 + 2 * η))) / (1 - 2 * δ)

theorem comparisonRoot_quadratic (s : ℝ) :
    comparisonRoot s ^ 2 - (1 + s) * comparisonRoot s + s / 2 = 0 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  dsimp [comparisonRoot]
  nlinarith

theorem comparisonRoot_ge_one {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ comparisonRoot s := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  have hnonneg := Real.sqrt_nonneg (1 + s ^ 2)
  have hge : 1 ≤ Real.sqrt (1 + s ^ 2) := by nlinarith [sq_nonneg s]
  dsimp [comparisonRoot]
  linarith

theorem comparisonRoot_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < comparisonRoot s := lt_of_lt_of_le zero_lt_one (comparisonRoot_ge_one hs)

theorem comparisonRoot_le_one_add {s : ℝ} (hs : 0 ≤ s) :
    comparisonRoot s ≤ 1 + s := by
  have hsqrt : Real.sqrt (1 + s ^ 2) ≤ 1 + s := by
    apply (Real.sqrt_le_left (by linarith)).mpr
    nlinarith
  dsimp [comparisonRoot]
  linarith

theorem comparisonDeficit_pos {s : ℝ} (hs : 0 < s) :
    0 < comparisonDeficit s := by
  dsimp [comparisonDeficit]
  exact div_pos hs (mul_pos (by norm_num) (sq_pos_of_pos (comparisonRoot_pos hs.le)))

theorem comparisonDeficit_le_quarter {s : ℝ} (hs : 0 ≤ s) :
    comparisonDeficit s ≤ s / 4 := by
  have hr := comparisonRoot_ge_one hs
  have hr2 : 1 ≤ comparisonRoot s ^ 2 := by nlinarith
  dsimp [comparisonDeficit]
  apply div_le_div_of_nonneg_left hs (by norm_num)
  nlinarith

theorem comparisonDeficit_ge_sixteenth {s : ℝ} (hs : 0 ≤ s) (hsle : s ≤ 1) :
    s / 16 ≤ comparisonDeficit s := by
  have hrpos := comparisonRoot_pos hs
  have hr := comparisonRoot_le_one_add hs
  have hr2 : comparisonRoot s ^ 2 ≤ 4 := by nlinarith
  dsimp [comparisonDeficit]
  apply div_le_div_of_nonneg_left hs (by positivity)
  nlinarith

/-- The completed square in (5.8). -/
theorem comparison_completed_square {s r δ : ℝ} (hr : r ≠ 0) :
    (s / (2 * r) + 2 * r * δ) ^ 2 - 4 * s * δ =
      4 * r ^ 2 * (δ - s / (4 * r ^ 2)) ^ 2 := by
  field_simp [hr]
  ring

/-- The exact gap expression, prior to any square-root estimate. -/
theorem root_sub_sliceLowerBound {s r δ η : ℝ}
    (hr : r ≠ 0) (hδ : 1 - 2 * δ ≠ 0)
    (hroot : r ^ 2 - (1 + s) * r + s / 2 = 0) :
    r - sliceLowerBound s δ η =
      (Real.sqrt (4 * s * δ * (1 + 2 * η)) -
        (s / (2 * r) + 2 * r * δ)) / (1 - 2 * δ) := by
  have hbase : s / (2 * r) = 1 + s - r := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) hr)).mpr
    nlinarith [hroot]
  dsimp [sliceLowerBound]
  apply (eq_div_iff hδ).mpr
  rw [sub_mul, div_mul_cancel₀ _ hδ, hbase]
  ring

/-- With zero interaction deficit, the comparison value is a lower bound. -/
theorem comparison_le_sliceLowerBound_zero {s r δ : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hδ : 0 ≤ δ) (hδlt : δ < 1 / 2)
    (hroot : r ^ 2 - (1 + s) * r + s / 2 = 0) :
    r ≤ sliceLowerBound s δ 0 := by
  have hden : 0 < 1 - 2 * δ := by linarith
  have hw : 0 ≤ s / (2 * r) + 2 * r * δ := by positivity
  have hcomplete := comparison_completed_square (s := s) (δ := δ) hr.ne'
  have hupper : Real.sqrt (4 * s * δ) ≤ s / (2 * r) + 2 * r * δ := by
    apply (Real.sqrt_le_left hw).mpr
    have hnonneg : 0 ≤ 4 * r ^ 2 * (δ - s / (4 * r ^ 2)) ^ 2 := by positivity
    linarith
  have heq := root_sub_sliceLowerBound (s := s) (r := r) (δ := δ) (η := 0)
    hr.ne' hden.ne' hroot
  simp only [mul_zero, add_zero, mul_one] at heq
  have : r - sliceLowerBound s δ 0 ≤ 0 := by
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hupper) hden.le
  linarith

/-- An improving candidate must have positive interaction deficit. -/
theorem positive_interaction_of_improvement {s r δ η : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hδ : 0 ≤ δ) (hδlt : δ < 1 / 2)
    (hroot : r ^ 2 - (1 + s) * r + s / 2 = 0)
    (himprove : sliceLowerBound s δ η < r) : 0 < η := by
  by_contra hn
  have hη : η ≤ 0 := le_of_not_gt hn
  have hden : 0 < 1 - 2 * δ := by linarith
  have hprod : 4 * s * δ * (1 + 2 * η) ≤ 4 * s * δ := by
    have hterm : s * δ * η ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs hδ) hη
    nlinarith
  have hmono := Real.sqrt_le_sqrt hprod
  have hbound : sliceLowerBound s δ 0 ≤ sliceLowerBound s δ η := by
    dsimp [sliceLowerBound]
    simp only [mul_zero, add_zero, mul_one]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  exact (not_lt_of_ge ((comparison_le_sliceLowerBound_zero hs hr hδ hδlt hroot).trans
    hbound)) himprove

/-- The exact localization inequality in the proof of Theorem 5.5. -/
theorem completed_square_lt_of_improvement {s r δ η : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hδ : 0 ≤ δ) (hδlt : δ < 1 / 2)
    (hroot : r ^ 2 - (1 + s) * r + s / 2 = 0)
    (himprove : sliceLowerBound s δ η < r) :
    (δ - s / (4 * r ^ 2)) ^ 2 < 8 * (s / (4 * r ^ 2)) * δ * η := by
  have hη := positive_interaction_of_improvement hs hr hδ hδlt hroot himprove
  have hden : 0 < 1 - 2 * δ := by linarith
  have heq := root_sub_sliceLowerBound hr.ne' hden.ne' hroot (η := η)
  have hgap : 0 < Real.sqrt (4 * s * δ * (1 + 2 * η)) -
      (s / (2 * r) + 2 * r * δ) := by
    exact (div_pos_iff_of_pos_right hden).mp (by rw [← heq]; linarith)
  have hw : 0 ≤ s / (2 * r) + 2 * r * δ := by positivity
  have hsqrt := Real.sq_sqrt
    (show 0 ≤ 4 * s * δ * (1 + 2 * η) by positivity)
  have hsquare : (s / (2 * r) + 2 * r * δ) ^ 2 <
      4 * s * δ * (1 + 2 * η) := by
    nlinarith [Real.sqrt_nonneg (4 * s * δ * (1 + 2 * η))]
  have hcomplete := comparison_completed_square (s := s) (δ := δ) hr.ne'
  have hscaled : 4 * r ^ 2 * (δ - s / (4 * r ^ 2)) ^ 2 < 8 * s * δ * η := by
    nlinarith [hsquare, hcomplete]
  apply (mul_lt_mul_iff_right₀ (show 0 < 4 * r ^ 2 by positivity)).mp
  calc
    (4 * r ^ 2) * (δ - s / (4 * r ^ 2)) ^ 2
        < 8 * s * δ * η := hscaled
    _ = (4 * r ^ 2) * (8 * (s / (4 * r ^ 2)) * δ * η) := by
      field_simp [hr.ne']

/-- A purely scalar form of the small-deficit localization. -/
theorem deficit_lt_twice_reference {δ η t : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) (htsmall : t < 1 / 32)
    (hη : η ≤ δ) (hsquare : (δ - t) ^ 2 < 8 * t * δ * η) :
    δ < 2 * t := by
  by_contra hn
  have hhalf : δ / 2 ≤ δ - t := by linarith
  have hnonneg : 0 ≤ δ - t := by linarith
  have hlower : δ ^ 2 / 4 ≤ (δ - t) ^ 2 := by nlinarith
  have hprod : δ * η ≤ δ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hη hδ.le]
  have hupper : 8 * t * δ * η ≤ (8 * t) * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 8 * t by positivity)
    nlinarith
  have hstrict : (8 * t) * δ ^ 2 < δ ^ 2 / 4 := by
    have := mul_lt_mul_of_pos_right (show 8 * t < 1 / 4 by linarith) (sq_pos_of_pos hδ)
    nlinarith
  linarith

/-- Every scalar candidate improving the reference curve lies in the small
deficit regime needed for the logarithmic energy estimate. -/
theorem improving_deficit_localization {s δ η : ℝ}
    (hs : 0 < s) (hssmall : s < 1 / 8)
    (hδ : 0 ≤ δ) (hδlt : δ < 1 / 2) (hηδ : η ≤ δ)
    (himprove : sliceLowerBound s δ η < comparisonRoot s) :
    0 < δ ∧ 0 < η ∧ δ < 2 * comparisonDeficit s ∧ δ ≤ s / 2 := by
  have hr := comparisonRoot_pos hs.le
  have hroot := comparisonRoot_quadratic s
  have hη := positive_interaction_of_improvement hs.le hr hδ hδlt hroot himprove
  have hsq := completed_square_lt_of_improvement hs.le hr hδ hδlt hroot himprove
  change (δ - comparisonDeficit s) ^ 2 < 8 * comparisonDeficit s * δ * η at hsq
  have hδpos : 0 < δ := lt_of_lt_of_le hη hηδ
  have htpos := comparisonDeficit_pos hs
  have htbound := comparisonDeficit_le_quarter hs.le
  have htsmall : comparisonDeficit s < 1 / 32 := by linarith
  have hlocal := deficit_lt_twice_reference hδpos htpos.le htsmall hηδ hsq
  exact ⟨hδpos, hη, hlocal, by linarith⟩

/-- The square root appearing at the exact comparison deficit. -/
theorem sqrt_at_comparisonDeficit {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (4 * s * comparisonDeficit s) = s / comparisonRoot s := by
  have hr := comparisonRoot_pos hs
  apply (Real.sqrt_eq_iff_eq_sq (by
    have hδ : 0 ≤ comparisonDeficit s := by
      dsimp [comparisonDeficit]
      positivity
    positivity) (by positivity)).mpr
  dsimp [comparisonDeficit]
  field_simp [hr.ne']

/-- The algebraic reference minimum is attained at exactly the stated deficit. -/
theorem sliceLowerBound_at_comparisonDeficit {s : ℝ}
    (hs : 0 ≤ s) (hslt : s < 1) :
    sliceLowerBound s (comparisonDeficit s) 0 = comparisonRoot s := by
  have hr := comparisonRoot_pos hs
  have hδ := comparisonDeficit_le_quarter hs
  have hden : 1 - 2 * comparisonDeficit s ≠ 0 := by linarith
  have heq := root_sub_sliceLowerBound (s := s) (r := comparisonRoot s)
    (δ := comparisonDeficit s) (η := 0) hr.ne' hden (comparisonRoot_quadratic s)
  simp only [mul_zero, add_zero, mul_one, sqrt_at_comparisonDeficit hs] at heq
  have hz : s / comparisonRoot s -
      (s / (2 * comparisonRoot s) + 2 * comparisonRoot s * comparisonDeficit s) = 0 := by
    dsimp [comparisonDeficit]
    field_simp [hr.ne']
    ring
  rw [hz, zero_div] at heq
  linarith

/-- The exact improvement at the algebraic comparison deficit. -/
theorem root_sub_sliceLowerBound_at_comparisonDeficit {s η : ℝ}
    (hs : 0 ≤ s) (hslt : s < 1) :
    comparisonRoot s - sliceLowerBound s (comparisonDeficit s) η =
      (s / comparisonRoot s) * (Real.sqrt (1 + 2 * η) - 1) /
        (1 - 2 * comparisonDeficit s) := by
  have hr := comparisonRoot_pos hs
  have hδnonneg : 0 ≤ comparisonDeficit s := by
    dsimp [comparisonDeficit]
    positivity
  have hδ := comparisonDeficit_le_quarter hs
  have hden : 1 - 2 * comparisonDeficit s ≠ 0 := by linarith
  rw [root_sub_sliceLowerBound hr.ne' hden (comparisonRoot_quadratic s),
    Real.sqrt_mul (by positivity), sqrt_at_comparisonDeficit hs]
  congr 1
  dsimp [comparisonDeficit]
  field_simp [hr.ne']
  ring

theorem sqrt_one_add_twice_sub_one_upper {η : ℝ} (hη : 0 ≤ η) :
    Real.sqrt (1 + 2 * η) - 1 ≤ η := by
  have hupper : Real.sqrt (1 + 2 * η) ≤ 1 + η := by
    apply (Real.sqrt_le_left (by linarith)).mpr
    nlinarith [sq_nonneg η]
  linarith

theorem sqrt_one_add_twice_sub_one_lower {η : ℝ} (hη : 0 ≤ η) (hηle : η ≤ 1) :
    η / 2 ≤ Real.sqrt (1 + 2 * η) - 1 := by
  have hlower : 1 + η / 2 ≤ Real.sqrt (1 + 2 * η) := by
    apply (Real.le_sqrt (by linarith) (by linarith)).mpr
    nlinarith [mul_nonneg hη (show 0 ≤ 1 - η by linarith)]
  linarith

/-- The improvement at the reference deficit is uniformly comparable to `s*η`.
Both constants are explicit. -/
theorem reference_improvement_bounds {s η : ℝ}
    (hs : 0 ≤ s) (hsle : s ≤ 1 / 2) (hη : 0 ≤ η) (hηle : η ≤ 1) :
    s * η / 4 ≤ comparisonRoot s - sliceLowerBound s (comparisonDeficit s) η ∧
    comparisonRoot s - sliceLowerBound s (comparisonDeficit s) η ≤ 2 * s * η := by
  have hrpos := comparisonRoot_pos hs
  have hrlo := comparisonRoot_ge_one hs
  have hrhi : comparisonRoot s ≤ 2 := by
    have := comparisonRoot_le_one_add hs
    linarith
  have hδnonneg : 0 ≤ comparisonDeficit s := by
    dsimp [comparisonDeficit]
    positivity
  have hδhi := comparisonDeficit_le_quarter hs
  have hdenlo : 1 / 2 ≤ 1 - 2 * comparisonDeficit s := by linarith
  have hdenhi : 1 - 2 * comparisonDeficit s ≤ 1 := by linarith
  have hdenpos : 0 < 1 - 2 * comparisonDeficit s := by linarith
  have hratio_lo : s / 2 ≤ s / comparisonRoot s :=
    div_le_div_of_nonneg_left hs hrpos hrhi
  have hratio_hi : s / comparisonRoot s ≤ s := by
    simpa using div_le_div_of_nonneg_left hs (show (0 : ℝ) < 1 by norm_num) hrlo
  have hglo := sqrt_one_add_twice_sub_one_lower hη hηle
  have hghi := sqrt_one_add_twice_sub_one_upper hη
  have hgpos : 0 ≤ Real.sqrt (1 + 2 * η) - 1 := by linarith
  rw [root_sub_sliceLowerBound_at_comparisonDeficit hs (by linarith)]
  constructor
  · apply (le_div_iff₀ hdenpos).mpr
    have hprod := mul_le_mul hratio_lo hglo (show 0 ≤ η / 2 by positivity)
      (show 0 ≤ s / comparisonRoot s by positivity)
    have hscale := mul_le_mul_of_nonneg_left hdenhi (show 0 ≤ s * η / 4 by positivity)
    nlinarith
  · apply (div_le_iff₀ hdenpos).mpr
    have hprod := mul_le_mul hratio_hi hghi hgpos hs
    have hscale := mul_le_mul_of_nonneg_left hdenlo (show 0 ≤ 2 * s * η by positivity)
    nlinarith

/-- After localization, every improvement is bounded above by `4*s*η`. -/
theorem improvement_le_four_mul {s δ η : ℝ}
    (hs : 0 < s) (hssmall : s < 1 / 8)
    (hδ : 0 ≤ δ) (hδlt : δ < 1 / 2) (hηδ : η ≤ δ)
    (himprove : sliceLowerBound s δ η < comparisonRoot s) :
    comparisonRoot s - sliceLowerBound s δ η ≤ 4 * s * η := by
  obtain ⟨hδpos, hηpos, hlocal, hδbound⟩ :=
    improving_deficit_localization hs hssmall hδ hδlt hηδ himprove
  have hr := comparisonRoot_pos hs.le
  have hden : 0 < 1 - 2 * δ := by linarith
  have hdenhalf : 1 / 2 ≤ 1 - 2 * δ := by linarith
  have hvpos : 0 ≤ 4 * s * δ := by positivity
  have hrootupper : Real.sqrt (4 * s * δ) ≤ 2 * s := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hδbound hs.le]
  have hw : 0 ≤ s / (2 * comparisonRoot s) + 2 * comparisonRoot s * δ := by positivity
  have hcomplete := comparison_completed_square (s := s) (δ := δ) hr.ne'
  have hrootle : Real.sqrt (4 * s * δ) ≤
      s / (2 * comparisonRoot s) + 2 * comparisonRoot s * δ := by
    apply (Real.sqrt_le_left hw).mpr
    have hnonneg : 0 ≤ 4 * comparisonRoot s ^ 2 *
        (δ - s / (4 * comparisonRoot s ^ 2)) ^ 2 := by positivity
    linarith
  rw [root_sub_sliceLowerBound hr.ne' hden.ne' (comparisonRoot_quadratic s),
    Real.sqrt_mul hvpos]
  apply (div_le_iff₀ hden).mpr
  have hnum : Real.sqrt (4 * s * δ) * Real.sqrt (1 + 2 * η) -
      (s / (2 * comparisonRoot s) + 2 * comparisonRoot s * δ) ≤ 2 * s * η := by
    calc
      _ ≤ Real.sqrt (4 * s * δ) * (Real.sqrt (1 + 2 * η) - 1) := by nlinarith
      _ ≤ Real.sqrt (4 * s * δ) * η :=
        mul_le_mul_of_nonneg_left (sqrt_one_add_twice_sub_one_upper hηpos.le)
          (Real.sqrt_nonneg _)
      _ ≤ 2 * s * η := mul_le_mul_of_nonneg_right hrootupper hηpos.le
  have hscale := mul_le_mul_of_nonneg_left hdenhalf (show 0 ≤ 4 * s * η by positivity)
  nlinarith

end VolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/ThresholdScalar.lean -/

/- BEGIN SOURCE: VolumePolynomials/GeometricThreshold.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The geometric estimates in Theorem 5.5

The upper estimate allows the averaged body in the higher-dimensional lift:
its area may exceed `2*s*T`. The lower estimate constructs actual planar
bodies and the exact attaining optimizer. All mixed areas and mixed volumes
are the coefficient functionals of their actual Lebesgue volume polynomials.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

theorem IsInteraction.area_ge_inputs {B C Q : ConvexBody Plane}
    (hQ : IsInteraction B C Q)
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1) :
    max (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) ≤ volume.real (Q : Set Plane) := by
  first
  | obtain ⟨R, hR, hRa⟩ := proposition_4_3 B C hBw hBh hCw hCh
    rwa [interaction_area_unique hR hQ] at hRa

theorem geometric_slice_lower_bound {A Q : ConvexBody Plane} {s T z : ℝ}
    (hs : 0 < s) (hT : 0 < T)
    (hAw : width A = 1) (hAh : height A = s)
    (hAa : 2 * s * T ≤ volume.real (A : Set Plane))
    (hQw : width Q = 1) (hQh : height Q = 1)
    (hz : 2 * T * z = 2 * mixedArea volume A Q) :
    T ≤ 1 / 2 ∧
      sliceLowerBound s (1 / 2 - T) (1 / 2 - volume.real (Q : Set Plane)) ≤ z := by
  first
  | have hAupper := area_le_width_mul_height A
    rw [hAw, hAh, one_mul] at hAupper
    have hThalf : T ≤ 1 / 2 := by nlinarith
    have hQupper := area_le_width_mul_height Q
    rw [hQw, hQh, one_mul] at hQupper
    have hcorner := mixedArea_corner_inequality A Q
    rw [hAw, hAh, hQw, hQh, one_mul, mul_one] at hcorner
    simp only [one_mul, mul_one] at hcorner
    have hproduct : (s - volume.real (A : Set Plane)) * (1 - volume.real (Q : Set Plane)) ≤
        (s - 2 * s * T) * (1 - volume.real (Q : Set Plane)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hroot := Real.sqrt_le_sqrt hproduct
    have hsqrt : Real.sqrt (4 * s * (1 / 2 - T) *
        (1 + 2 * (1 / 2 - volume.real (Q : Set Plane)))) =
        2 * Real.sqrt ((s - 2 * s * T) * (1 - volume.real (Q : Set Plane))) := by
      first
      | rw [show 4 * s * (1 / 2 - T) * (1 + 2 * (1 / 2 - volume.real (Q : Set Plane))) =
          4 * ((s - 2 * s * T) * (1 - volume.real (Q : Set Plane))) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨hThalf, ?_⟩
    unfold sliceLowerBound
    rw [hsqrt]
    apply (div_le_iff₀ (show 0 < 1 - 2 * (1 / 2 - T) by linarith)).mpr
    nlinarith

theorem deficit_log_square_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hδs : δ ≤ s) (hsExp : s ≤ Real.exp (-1)) :
    δ ^ 2 * Real.log (1 / δ) ≤ 2 * s ^ 2 * Real.log (1 / s) := by
  first
  | have hlogS : 1 ≤ Real.log (1 / s) := by
      first
      | have h := Real.log_le_log hs hsExp
        rw [Real.log_exp, Real.log_div one_ne_zero hs.ne', Real.log_one] at *
        linarith
    have hsplit : Real.log (1 / δ) = Real.log (1 / s) + Real.log (s / δ) := by
      first
      | rw [Real.log_div one_ne_zero hδ.ne', Real.log_div one_ne_zero hs.ne',
          Real.log_div hs.ne' hδ.ne', Real.log_one]
        ring
    have hratio : Real.log (s / δ) ≤ s / δ :=
      (Real.log_le_sub_one_of_pos (div_pos hs hδ)).trans (by linarith)
    have hratioMul := mul_le_mul_of_nonneg_left hratio (sq_nonneg δ)
    have hcancel : δ ^ 2 * (s / δ) = s * δ := by field_simp [hδ.ne']
    rw [hcancel] at hratioMul
    have hsquare : δ ^ 2 ≤ s ^ 2 := by nlinarith
    have hfirst := mul_le_mul_of_nonneg_right hsquare (by linarith : 0 ≤ Real.log (1 / s))
    have hsecond : s * δ ≤ s ^ 2 * Real.log (1 / s) := by
      first
      | have hds := mul_le_mul_of_nonneg_left hδs hs.le
        have hlog := mul_le_mul_of_nonneg_left hlogS (sq_nonneg s)
        nlinarith
    rw [hsplit, mul_add]
    linarith

/-- The universal upper gap, in the form that also applies to Proposition 6.2.
No equality assumption is imposed on the area of the averaged first body. -/
theorem geometric_threshold_upper {A B C Q : ConvexBody Plane} {s T z : ℝ}
    (hs : 0 < s) (hsmall : s < min (1 / 128) (Real.exp (-1))) (hT : 0 < T)
    (hAw : width A = 1) (hAh : height A = s)
    (hAa : 2 * s * T ≤ volume.real (A : Set Plane))
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1)
    (hBa : volume.real (B : Set Plane) = T) (hCa : volume.real (C : Set Plane) = T)
    (hQ : IsInteraction B C Q) (hz : 2 * T * z = 2 * mixedArea volume A Q) :
    comparisonRoot s - z ≤ 34816 * s ^ 3 * Real.log (1 / s) := by
  first
  | have hs128 : s < 1 / 128 := hsmall.trans_le (min_le_left _ _)
    have hsExp : s ≤ Real.exp (-1) := (hsmall.trans_le (min_le_right _ _)).le
    have hlog : 0 ≤ Real.log (1 / s) := by
      first
      | apply Real.log_nonneg
        apply (one_le_div hs).mpr
        linarith
    by_cases hzr : comparisonRoot s ≤ z
    · have hnonneg : 0 ≤ 34816 * s ^ 3 * Real.log (1 / s) := by positivity
      linarith
    have hzlt : z < comparisonRoot s := lt_of_not_ge hzr
    obtain ⟨hThalf, hf⟩ := geometric_slice_lower_bound hs hT hAw hAh hAa hQ.1 hQ.2.1 hz
    let δ : ℝ := 1 / 2 - T
    let η : ℝ := 1 / 2 - volume.real (Q : Set Plane)
    have hδ : 0 ≤ δ := by dsimp [δ]; linarith
    have hδhalf : δ < 1 / 2 := by dsimp [δ]; linarith
    have hηδ : η ≤ δ := by
      first
      | have h := hQ.area_ge_inputs hBw hBh hCw hCh
        rw [hBa, hCa, max_self] at h
        dsimp [η, δ]
        linarith
    have himprove : sliceLowerBound s δ η < comparisonRoot s := hf.trans_lt hzlt
    obtain ⟨hδpos, hηpos, _, hδbound⟩ := improving_deficit_localization hs
      (by linarith) hδ hδhalf hηδ himprove
    have hδsmall : 2 * δ < min (1 / 64) (Real.exp (-1)) := by
      first
      | apply lt_min
        · linarith
        · have hsexp := hsmall.trans_le (min_le_right _ _)
          linarith
    have henergy : η ≤ 4352 * δ ^ 2 * Real.log (1 / δ) := by
      first
      | have h := corollary_5_3 hBw hBh hCw hCh hQ hδpos hδsmall
          (show volume.real (B : Set Plane) = 1 / 2 - δ by rw [hBa]; dsimp [δ]; ring)
          (show volume.real (C : Set Plane) = 1 / 2 - δ by rw [hCa]; dsimp [δ]; ring)
        exact h
    have hlogCompare := deficit_log_square_le hδpos hs (by linarith) hsExp
    have hηbound : η ≤ 8704 * s ^ 2 * Real.log (1 / s) := by nlinarith
    have hscalar := improvement_le_four_mul hs (by linarith) hδ hδhalf hηδ himprove
    have hmult := mul_le_mul_of_nonneg_left hηbound (show 0 ≤ 4 * s by positivity)
    nlinarith

theorem reference_optimizer_fits {s η : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hη : 0 ≤ η) :
    Real.sqrt ((s - 2 * s * (1 / 2 - comparisonDeficit s)) /
      (1 - (1 / 2 - η))) ≤ min 1 s := by
  first
  | have hr := comparisonRoot_ge_one hs.le
    have hrpos := comparisonRoot_pos hs.le
    have hden : 0 < 1 - (1 / 2 - η) := by linarith
    have hratio : (s - 2 * s * (1 / 2 - comparisonDeficit s)) /
        (1 - (1 / 2 - η)) = s ^ 2 / (comparisonRoot s ^ 2 * (1 + 2 * η)) := by
      first
      | dsimp [comparisonDeficit]
        rw [show 1 - (1 / 2 - η) = (1 + 2 * η) / 2 by ring]
        have hp : 1 + 2 * η ≠ 0 := ne_of_gt (by linarith)
        field_simp [hrpos.ne', hp] <;> ring
    have hden' : 0 < comparisonRoot s ^ 2 * (1 + 2 * η) := by positivity
    have hden1 : 1 ≤ comparisonRoot s ^ 2 * (1 + 2 * η) := by
      first
      | have hr2 : 1 ≤ comparisonRoot s ^ 2 := by nlinarith
        have hp := mul_le_mul hr2 (show 1 ≤ 1 + 2 * η by linarith) (by norm_num) (by positivity)
        simpa only [one_mul] using hp
    have hsq : s ^ 2 / (comparisonRoot s ^ 2 * (1 + 2 * η)) ≤ s ^ 2 := by
      first
      | apply (div_le_iff₀ hden').mpr
        have h := mul_le_mul_of_nonneg_left hden1 (sq_nonneg s)
        simpa only [mul_one] using h
    rw [hratio]
    have hroot : Real.sqrt (s ^ 2 / (comparisonRoot s ^ 2 * (1 + 2 * η))) ≤ s :=
      (Real.sqrt_le_left hs.le).mpr hsq
    exact le_min (hroot.trans hs1) hroot

/-- The actual normalized lower witness for Theorem 5.5. The coefficient
normalization is supplied separately by Proposition 3.1 or its lifted converse. -/
theorem geometric_threshold_lower_polygons {s : ℝ} (hs : 0 < s) (hsSmall : s ≤ 1 / 2) :
    ∃ A B C : ConvexBody Plane, ∃ T z : ℝ, 0 < T ∧
      width A = 1 ∧ height A = s ∧ volume.real (A : Set Plane) = 2 * s * T ∧
      width B = 1 ∧ height B = 1 ∧ width C = 1 ∧ height C = 1 ∧
      volume.real (B : Set Plane) = T ∧ volume.real (C : Set Plane) = T ∧
      6 * triple A B C = 2 * T * z ∧
      (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤ comparisonRoot s - z ∧
      PolytopeGeometry.IsFiniteHull (A : Set Plane) ∧
      PolytopeGeometry.IsFiniteHull (B : Set Plane) ∧
      PolytopeGeometry.IsFiniteHull (C : Set Plane) := by
  first
  | let δ := comparisonDeficit s
    have hδpos : 0 < δ := comparisonDeficit_pos hs
    have hδupper : δ ≤ s / 4 := comparisonDeficit_le_quarter hs.le
    have hδlower : s / 16 ≤ δ := comparisonDeficit_ge_sixteenth hs.le (by linarith)
    obtain ⟨B, Q, hBpoly, hQpoly, hBw, hBh, hBa, hQ, hQa, hgap⟩ := logarithmic_lower_polygon_interaction_witness
      hδpos (by linarith)
    let T := 1 / 2 - δ
    let η := 1 / 2 - volume.real (Q : Set Plane)
    have hT : 0 < T := by dsimp [T]; linarith
    have hηδ : η ≤ δ := by dsimp [η]; linarith
    have hlogδ : 0 < Real.log (1 / δ) := by
      first
      | apply Real.log_pos
        apply (one_lt_div hδpos).mpr
        linarith
    have hηpos : 0 < η := by
      first
      | have hterm : 0 < (3 / 50 : ℝ) * δ ^ 2 * Real.log (1 / δ) := by positivity
        exact hterm.trans_le hgap
    have hq1 : volume.real (Q : Set Plane) < 1 := by dsimp [η] at hηpos; linarith
    have hfit := reference_optimizer_fits hs (by linarith : s ≤ 1) hηpos.le
    obtain ⟨A, hAw, hAh, hAa, hAQ, hApoly⟩ := optimizer_attains_finiteHull Q hQpoly hQ.1 hQ.2.1 hq1
      (show 2 * s * T ≤ s by dsimp [T]; nlinarith)
      (by simpa only [T, δ, η, sub_sub_cancel] using hfit)
    let z := sliceLowerBound s δ η
    have hsqrt : Real.sqrt (4 * s * δ * (1 + 2 * η)) =
        2 * Real.sqrt ((s - 2 * s * T) * (1 - volume.real (Q : Set Plane))) := by
      first
      | rw [show 4 * s * δ * (1 + 2 * η) =
          4 * ((s - 2 * s * T) * (1 - volume.real (Q : Set Plane))) by dsimp [η, T]; ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hz : 6 * triple A B B = 2 * T * z := by
      first
      | rw [hQ.2.2 A, hAQ]
        dsimp only [z, sliceLowerBound]
        rw [hsqrt, show 1 - 2 * δ = 2 * T by dsimp [T]; ring]
        field_simp [hT.ne']
    have himprove := (reference_improvement_bounds hs.le hsSmall hηpos.le
      (show η ≤ 1 by linarith)).1
    change s * η / 4 ≤ comparisonRoot s - z at himprove
    have hlog : Real.log (1 / s) ≤ Real.log (1 / δ) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hδpos (by linarith))
    have hlogs : 0 ≤ Real.log (1 / s) := Real.log_nonneg ((one_le_div hs).mpr (by linarith))
    have hsq : s ^ 2 / 256 ≤ δ ^ 2 := by nlinarith
    have hprod := mul_le_mul hsq hlog hlogs (sq_nonneg δ)
    change (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤ η at hgap
    have hηlower : (3 / 12800) * s ^ 2 * Real.log (1 / s) ≤ η := by nlinarith
    have hscale := mul_le_mul_of_nonneg_left hηlower (show 0 ≤ s / 4 by positivity)
    refine ⟨A, B, B, T, z, hT, hAw, hAh, hAa, hBw, hBh, hBw, hBh, hBa, hBa, hz,
      ?_, hApoly, hBpoly, hBpoly⟩
    nlinarith

theorem geometric_threshold_lower {s : ℝ} (hs : 0 < s) (hsSmall : s ≤ 1 / 2) :
    ∃ A B C : ConvexBody Plane, ∃ T z : ℝ, 0 < T ∧
      width A = 1 ∧ height A = s ∧ volume.real (A : Set Plane) = 2 * s * T ∧
      width B = 1 ∧ height B = 1 ∧ width C = 1 ∧ height C = 1 ∧
      volume.real (B : Set Plane) = T ∧ volume.real (C : Set Plane) = T ∧
      6 * triple A B C = 2 * T * z ∧
      (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤ comparisonRoot s - z := by
  first
  | obtain ⟨A, B, C, T, z, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh,
      hBa, hCa, hz, hgap, _, _, _⟩ := geometric_threshold_lower_polygons hs hsSmall
    exact ⟨A, B, C, T, z, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh, hBa, hCa, hz, hgap⟩

end VolumePolynomials.PlanarInteraction
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/GeometricThreshold.lean -/

/- BEGIN SOURCE: VolumePolynomials/BivariateCoordinates.lean -/
section


@[expose] public section

/-! # Faithful conversion between two polynomial representations -/

open Polynomial
open scoped Polynomial.Bivariate

namespace VolumePolynomials

/-- Coordinate zero becomes the outer variable; coordinate one the inner variable. -/
noncomputable def twoVariableEquiv :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] ℝ[X][Y] :=
  (Polynomial.Bivariate.equivMvPolynomial ℝ).symm.trans Polynomial.Bivariate.swap

theorem twoVariableEquiv_eval (p : MvPolynomial (Fin 2) ℝ) (s y : ℝ) :
    (twoVariableEquiv p).evalEval y s = MvPolynomial.eval ![s, y] p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [twoVariableEquiv, Polynomial.Bivariate.swap_C_C]
  | add p q hp hq =>
      simpa only [map_add, evalEval_add, MvPolynomial.eval_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
      rw [map_mul, evalEval_mul, MvPolynomial.eval_mul, hp]
      congr 1
      fin_cases i <;>
        simp [twoVariableEquiv,
          Polynomial.Bivariate.swap_X, Polynomial.Bivariate.swap_Y,
          evalEval_C]

/-- Swapping the two variables preserves their actual scalar evaluations. -/
theorem bivariate_eval_swap (p : ℝ[X][Y]) (s y : ℝ) :
    (Polynomial.Bivariate.swap p).evalEval s y = p.evalEval y s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, evalEval_add, hp, hq]
  | monomial n a =>
      rw [Polynomial.Bivariate.swap_monomial, evalEval_mul, evalEval_map_C,
        evalEval_C]
      simp only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C, eval_X]

/-- Substituting a polynomial into the outer variable commutes with scalar evaluation. -/
theorem bivariate_eval_polynomial (p : ℝ[X][Y]) (q : ℝ[X]) (y : ℝ) :
    (p.eval q).eval y = p.evalEval y (q.eval y) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [eval_add, evalEval_add, hp, hr]
  | monomial n a => simp only [eval_monomial, eval_mul, eval_pow, evalEval, eval_C]

end VolumePolynomials
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BivariateCoordinates.lean -/

/- BEGIN SOURCE: VolumePolynomials/LogObstruction.lean -/
section


@[expose] public section

/-!
# The analytic obstruction behind the logarithmic boundary gap

This file proves the nonalgebraicity mechanism used in Corollary 5.6 of
*Volume polynomials and the Heine–Shephard problem*. The results are about
ordinary real polynomials and their actual evaluations. No assertion about
mixed volumes or semialgebraic sets is assumed in their definitions.
-/

open Filter Polynomial Asymptotics
open scoped Topology Polynomial.Bivariate

namespace VolumePolynomials

/-- The elementary two-sided logarithmic estimates imply the two asymptotic
properties needed below. The upper constant need not be optimal. -/
theorem growth_of_two_sided_log_bounds {g : ℝ → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hbound : ∀ᶠ x in atTop, c * Real.log x ≤ g x ∧ g x ≤ C * Real.log x) :
    Tendsto g atTop atTop ∧ g =O[atTop] Real.log := by
  constructor
  · exact tendsto_atTop_mono' atTop (hbound.mono fun _ h => h.1)
      (Tendsto.const_mul_atTop hc Real.tendsto_log_atTop)
  · apply IsBigO.of_bound C
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x hx hxone
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hxone
    have hg : 0 ≤ g x := (mul_nonneg hc.le hlog).trans hx.1
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg, abs_of_nonneg hlog] using hx.2

/-- Every polynomial of a logarithmically bounded function is negligible
compared with the independent variable. -/
theorem polynomial_comp_logBound_div_tendsto_zero
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hlog : g =O[atTop] Real.log) (p : ℝ[X]) :
    Tendsto (fun x => p.eval (g x) / x) atTop (𝓝 0) := by
  have hp : p.eval =O[atTop] fun y => y ^ p.natDegree := by
    simpa using p.isBigO_atTop_of_degree_le (X ^ p.natDegree)
      (by simp)
  have hpow : (fun x => g x ^ p.natDegree) =O[atTop]
      fun x => Real.log x ^ p.natDegree := hlog.pow _
  exact (((hp.comp_tendsto hg).trans hpow).trans_isLittleO
    Real.isLittleO_pow_log_id_atTop).tendsto_div_nhds_zero

/-- Allowing polynomial dependence on `1 / x` preserves the preceding bound. -/
theorem bivariate_comp_logBound_div_tendsto_zero
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hlog : g =O[atTop] Real.log) (p : ℝ[X][Y]) :
    Tendsto (fun x => p.evalEval (g x) x⁻¹ / x) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [evalEval_add, add_div, zero_add] using hp.add hq
  | monomial n a =>
      have h := (polynomial_comp_logBound_div_tendsto_zero hg hlog a).mul
        (tendsto_inv_atTop_zero.pow n)
      simpa only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C,
        zero_mul, mul_div_right_comm] using h

/-- A nonzero polynomial evaluated along a function tending to infinity cannot
tend to zero. This also covers constant nonzero polynomials. -/
theorem polynomial_comp_not_tendsto_zero
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    {p : ℝ[X]} (hp : p ≠ 0) :
    ¬ Tendsto (fun x => p.eval (g x)) atTop (𝓝 0) := by
  intro h
  by_cases hn : p.natDegree = 0
  · have hpc : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hval : p.coeff 0 = 0 := by
      rw [hpc] at h
      simpa only [eval_C, tendsto_const_nhds_iff] using h
    exact hp (by rw [hpc, hval, C_0])
  · have habs : Tendsto (fun x => |p.eval (g x)|) atTop atTop :=
      (p.abs_tendsto_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp
        (Nat.pos_of_ne_zero hn))).comp hg
    have hzero : Tendsto (fun x => |p.eval (g x)|) atTop (𝓝 0) := by
      simpa using h.abs
    exact (not_tendsto_nhds_of_tendsto_atTop habs 0) hzero

/-- A function tending to infinity with logarithmic growth satisfies no
nonzero polynomial relation with the reciprocal independent variable.
This is the contradiction used after the lowest power of `s` is divided out
in Corollary 5.6, with `x = 1 / s`. -/
theorem no_bivariate_relation_of_logBound
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hlog : g =O[atTop] Real.log) {p : ℝ[X][Y]} (hp : p ≠ 0) :
    ¬ (∀ᶠ x in atTop, p.evalEval (g x) x⁻¹ = 0) := by
  intro hrel
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero] at hpq hq
  have hq0 : q.coeff 0 ≠ 0 := by
    simpa only [X_dvd_iff] using hq
  have hqrel : ∀ᶠ x in atTop, q.evalEval (g x) x⁻¹ = 0 := by
    filter_upwards [hrel, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    rw [hpq, evalEval_mul, evalEval_pow, evalEval_X] at hx
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (inv_ne_zero hxpos.ne'))
  have ht := bivariate_comp_logBound_div_tendsto_zero hg hlog q.divX
  have heq : (fun x => (q.coeff 0).eval (g x)) =ᶠ[atTop]
      (fun x => -(q.divX.evalEval (g x) x⁻¹ / x)) := by
    filter_upwards [hqrel] with x hx
    have hsplit := congrArg (fun p : ℝ[X][Y] => p.evalEval (g x) x⁻¹)
      q.X_mul_divX_add
    simp only [evalEval_add, evalEval_mul, evalEval_X, evalEval_C, hx] at hsplit
    rw [div_eq_mul_inv]
    nlinarith [hsplit]
  have hneg : Tendsto (fun x => -(q.divX.evalEval (g x) x⁻¹ / x)) atTop (𝓝 0) := by
    simpa using ht.neg
  exact polynomial_comp_not_tendsto_zero hg hq0 (hneg.congr' heq.symm)

end VolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/LogObstruction.lean -/

/- BEGIN SOURCE: VolumePolynomials/AlgebraicGerms.lean -/
section


@[expose] public section

/-!
# Algebraic closure of eventual polynomial relations

The coefficients are polynomials in an actual real-valued base function.
Germs are used only to transport Mathlib's proved closure of algebraic elements
under addition and multiplication. Every conclusion is then converted back to
an explicit nonzero real bivariate polynomial and an eventual evaluation identity.

This gives the elimination step in the logarithmic boundary argument without
assuming quantifier elimination, a Puiseux expansion, or a resultant identity.
-/

open Filter Polynomial Asymptotics
open scoped Topology Polynomial.Bivariate

namespace VolumePolynomials

/-- An actual nonzero bivariate real polynomial vanishes eventually. -/
def HasPolynomialRelation {α : Type*} (l : Filter α) (s g : α → ℝ) : Prop :=
  ∃ p : ℝ[X][Y], p ≠ 0 ∧ ∀ᶠ x in l, p.evalEval (s x) (g x) = 0

/-- Evaluation of a univariate polynomial in the base function, modulo eventual equality. -/
noncomputable def germPolynomialEvaluation {α : Type*} (l : Filter α) (s : α → ℝ) :
    ℝ[X] →+* Germ l ℝ :=
  (Germ.coeRingHom l).comp (RingHom.pi fun x => Polynomial.evalRingHom (s x))

theorem germPolynomialEvaluation_apply {α : Type*} (l : Filter α) (s : α → ℝ)
    (p : ℝ[X]) :
    germPolynomialEvaluation l s p = Germ.ofFun (fun x => p.eval (s x)) := rfl

theorem aeval_germ {α : Type*} (l : Filter α) (s g : α → ℝ) (p : ℝ[X][Y]) :
    let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
    Polynomial.aeval (Germ.ofFun g : Germ l ℝ) p =
      Germ.ofFun (fun x => p.evalEval (s x) (g x)) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  change Polynomial.aeval (Germ.ofFun g : Germ l ℝ) p =
    Germ.ofFun (fun x => p.evalEval (s x) (g x))
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, hp, hq]
      change Germ.ofFun (fun x => p.evalEval (s x) (g x) + q.evalEval (s x) (g x)) = _
      congr 1
      funext x
      simp only [evalEval_add]
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      change Germ.ofFun (fun x => a.eval (s x) * g x ^ n) =
        Germ.ofFun (fun x => (monomial n a).evalEval (s x) (g x))
      congr 1
      funext x
      simp only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C]

theorem hasPolynomialRelation_iff_isAlgebraic {α : Type*} (l : Filter α)
    (s g : α → ℝ) :
    let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
    HasPolynomialRelation l s g ↔ IsAlgebraic ℝ[X] (Germ.ofFun g : Germ l ℝ) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  constructor
  · rintro ⟨p, hp, hrel⟩
    refine ⟨p, hp, ?_⟩
    rw [aeval_germ]
    exact Germ.coe_eq.mpr hrel
  · rintro ⟨p, hp, hrel⟩
    refine ⟨p, hp, ?_⟩
    rw [aeval_germ] at hrel
    exact Germ.coe_eq.mp hrel

namespace HasPolynomialRelation

variable {α : Type*} {l : Filter α} {s f g : α → ℝ}

theorem congr (hf : HasPolynomialRelation l s f) (hfg : f =ᶠ[l] g) :
    HasPolynomialRelation l s g := by
  obtain ⟨p, hp, hrel⟩ := hf
  refine ⟨p, hp, ?_⟩
  filter_upwards [hrel, hfg] with x hx hfgx
  simpa only [← hfgx] using hx

theorem sub (hf : HasPolynomialRelation l s f) (hg : HasPolynomialRelation l s g) :
    HasPolynomialRelation l s (fun x => f x - g x) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  apply (hasPolynomialRelation_iff_isAlgebraic l s _).mpr
  exact ((hasPolynomialRelation_iff_isAlgebraic l s f).mp hf).sub
    ((hasPolynomialRelation_iff_isAlgebraic l s g).mp hg)

theorem mul (hf : HasPolynomialRelation l s f) (hg : HasPolynomialRelation l s g) :
    HasPolynomialRelation l s (fun x => f x * g x) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  apply (hasPolynomialRelation_iff_isAlgebraic l s _).mpr
  exact ((hasPolynomialRelation_iff_isAlgebraic l s f).mp hf).mul
    ((hasPolynomialRelation_iff_isAlgebraic l s g).mp hg)

theorem pow (hf : HasPolynomialRelation l s f) (n : ℕ) :
    HasPolynomialRelation l s (fun x => f x ^ n) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  apply (hasPolynomialRelation_iff_isAlgebraic l s _).mpr
  exact ((hasPolynomialRelation_iff_isAlgebraic l s f).mp hf).pow n

end HasPolynomialRelation

/-- The reciprocal of the base coordinate is algebraic wherever it is eventually nonzero. -/
theorem hasPolynomialRelation_inv {α : Type*} {l : Filter α} {s : α → ℝ}
    (hs : ∀ᶠ x in l, s x ≠ 0) :
    HasPolynomialRelation l s (fun x => (s x)⁻¹) := by
  refine ⟨C X * Y - 1, ?_, ?_⟩
  · intro hzero
    have hcoeff := congrArg (fun p : ℝ[X][Y] => p.coeff 1) hzero
    simp [Polynomial.coeff_one] at hcoeff
  · filter_upwards [hs] with x hx
    simp [evalEval_C, hx]

/-- Scaling the difference of two algebraic functions by an inverse coordinate
power produces an explicit eventual polynomial relation. -/
theorem hasPolynomialRelation_scaled_gap {α : Type*} {l : Filter α}
    {s r b : α → ℝ} (hr : HasPolynomialRelation l s r)
    (hb : HasPolynomialRelation l s b) (hs : ∀ᶠ x in l, s x ≠ 0) (n : ℕ) :
    HasPolynomialRelation l s (fun x => (r x - b x) / s x ^ n) := by
  apply ((hr.sub hb).mul ((hasPolynomialRelation_inv hs).pow n)).congr
  exact Filter.Eventually.of_forall fun x => by simp only [div_eq_mul_inv, inv_pow]

/-- A divergent function with logarithmic upper growth is transcendental over
the polynomial ring in the reciprocal independent variable. -/
theorem no_polynomialRelation_of_logBound {g : ℝ → ℝ}
    (hg : Tendsto g atTop atTop) (hlog : g =O[atTop] Real.log) :
    ¬ HasPolynomialRelation atTop (fun x : ℝ => x⁻¹) g := by
  rintro ⟨p, hp, hrel⟩
  apply no_bivariate_relation_of_logBound hg hlog
    (p := Polynomial.Bivariate.swap p)
    (fun h => hp (Polynomial.Bivariate.swap.injective (by simpa using h)))
  simpa only [bivariate_eval_swap] using hrel

end VolumePolynomials
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/AlgebraicGerms.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/AlgebraicDependence.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Polynomial relations on semialgebraic sets with empty interior

A real semialgebraic set with empty interior is contained in the zero set of a single nonzero
polynomial. No boundedness, closedness or regularity assumption is needed. This is the algebraic
step that turns semialgebraic graphs into algebraic relations.

In a finite sign presentation, a point where none of the nonzero defining polynomials vanishes
is an interior point: all the signs are locally constant there. Consequently the product of
the nonzero defining polynomials vanishes on the set. Identically zero polynomials must be
omitted from this product. The empty set is included, with the empty product equal to one.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  Section 2.8 (dimension) and Section 8.1 (Nash functions).
-/

public section

open Filter MvPolynomial Set Topology

namespace TauCeti

/-- A real semialgebraic set with empty interior satisfies a nonzero polynomial equation.
The index type need not be finite: a semialgebraic presentation uses only finitely many
polynomials, each involving only finitely many coordinates. -/
theorem IsSemialgebraic.exists_ne_zero_polynomial_of_interior_eq_empty {σ : Type*}
    {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) (hint : interior s = ∅) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ s, eval x p = 0 := by
  classical
  obtain ⟨m, p, Φ, hpres⟩ := hs.exists_eq_setOf_sign_eval
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ p i ≠ 0
  refine ⟨∏ i ∈ I, p i, Finset.prod_ne_zero_iff.mpr (fun i hi ↦ (Finset.mem_filter.mp hi).2), ?_⟩
  intro x hx
  have hzero : ∃ i ∈ I, eval x (p i) = 0 := by
    by_contra h
    have hne (i : Fin m) (hi : p i ≠ 0) : eval x (p i) ≠ 0 :=
      fun hxi ↦ h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hxi⟩
    have hsign (i : Fin m) :
        ∀ᶠ y in 𝓝 x, SignType.sign (eval y (p i)) = SignType.sign (eval x (p i)) := by
      by_cases hi : p i = 0
      · simp [hi]
      · exact ((continuousAt_sign_of_ne_zero (hne i hi)).comp
          (f := fun y : σ → ℝ ↦ eval y (p i)) (p i).continuous_eval.continuousAt).preimage_mem_nhds
            ((isOpen_discrete _).mem_nhds (mem_singleton _))
    have hmem : s ∈ 𝓝 x := by
      filter_upwards [eventually_all.mpr hsign] with y hy
      rw [hpres] at hx ⊢
      simpa only [mem_ofPred_eq, funext hy] using hx
    have := mem_interior_iff_mem_nhds.mpr hmem
    simp [hint] at this
  obtain ⟨i, hi, hxi⟩ := hzero
  rw [map_prod]
  exact Finset.prod_eq_zero hi hxi

end TauCeti
end -- closes the original EOF section from source line 32
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/AlgebraicDependence.lean -/

/- BEGIN SOURCE: VolumePolynomials/SemialgebraicBoundary.lean -/
section


@[expose] public section

/-!
# Polynomial equations on semialgebraic frontiers

This elementary boundary version of the finite-sign argument avoids a
quantifier-elimination dependency. The proof extends the argument in TauCeti's
`Semialgebraic.AlgebraicDependence`, whose Apache-2.0 source is vendored.
-/

open Filter MvPolynomial Set Topology

namespace VolumePolynomials

/-- Every frontier of a semialgebraic set is contained in a nonzero polynomial
zero set, obtained from the finite defining sign conditions. -/
theorem frontier_polynomial_relation {σ : Type*} {s : Set (σ → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ frontier s, eval x p = 0 := by
  classical
  obtain ⟨m, p, Φ, hpres⟩ := hs.exists_eq_setOf_sign_eval
  let I : Finset (Fin m) := Finset.univ.filter fun i => p i ≠ 0
  refine ⟨∏ i ∈ I, p i,
    Finset.prod_ne_zero_iff.mpr (fun i hi => (Finset.mem_filter.mp hi).2), ?_⟩
  intro x hx
  have hzero : ∃ i ∈ I, eval x (p i) = 0 := by
    by_contra h
    have hne (i : Fin m) (hi : p i ≠ 0) : eval x (p i) ≠ 0 :=
      fun hxi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hxi⟩
    have hsign (i : Fin m) :
        ∀ᶠ y in 𝓝 x, SignType.sign (eval y (p i)) = SignType.sign (eval x (p i)) := by
      by_cases hi : p i = 0
      · simp [hi]
      · exact ((continuousAt_sign_of_ne_zero (hne i hi)).comp
          (f := fun y : σ → ℝ => eval y (p i))
          (p i).continuous_eval.continuousAt).preimage_mem_nhds
            ((isOpen_discrete _).mem_nhds (mem_singleton _))
    have hlocal : ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s) := by
      filter_upwards [eventually_all.mpr hsign] with y hy
      simp only [hpres, mem_ofPred_eq, funext hy]
    rw [frontier_eq_inter_compl_interior] at hx
    change x ∉ interior s ∧ x ∉ interior sᶜ at hx
    by_cases hxs : x ∈ s
    · apply hx.1
      apply mem_interior_iff_mem_nhds.mpr
      exact hlocal.mono fun _ hy => hy.mpr hxs
    · apply hx.2
      apply mem_interior_iff_mem_nhds.mpr
      exact hlocal.mono fun _ hy => by simpa only [mem_compl_iff, hy] using hxs
  obtain ⟨i, hi, hxi⟩ := hzero
  rw [map_prod]
  exact Finset.prod_eq_zero hi hxi

/-- An attained lower endpoint of a vertical fiber is a frontier point. -/
theorem fiber_minimum_mem_frontier {s : Set (Fin 2 → ℝ)} {x b : ℝ}
    (hmem : ![x, b] ∈ s)
    (hminimal : ∀ y : ℝ, ![x, y] ∈ s → b ≤ y) :
    ![x, b] ∈ frontier s := by
  apply (mem_frontier_iff_notMem_interior hmem).mpr
  intro hint
  have hcont : Continuous (fun y : ℝ => ![x, y]) := by
    fun_prop
  have hpre : b ∈ interior ((fun y : ℝ => ![x, y]) ⁻¹' s) :=
    preimage_interior_subset_interior_preimage hcont hint
  have hsub : (fun y : ℝ => ![x, y]) ⁻¹' s ⊆ Ici b := by
    intro y hy
    exact hminimal y hy
  have hbad := interior_mono hsub hpre
  simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at hbad

end VolumePolynomials
end -- closes the original EOF section from source line 11
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/SemialgebraicBoundary.lean -/

/- BEGIN SOURCE: VolumePolynomials/ThresholdFrontier.lean -/
section


@[expose] public section

/-!
# Logarithmic boundary gaps exclude semialgebraicity

This proves the final implication in Corollary 5.6 directly from the finite-sign
definition of a semialgebraic set. An attained fiber minimum lies on the frontier;
a frontier satisfies a nonzero polynomial relation. The explicit comparison root
is algebraic. Algebraic closure in the ring of function germs eliminates the root,
and the logarithmic growth theorem gives a contradiction.

The actual geometric fiber minima and the two-sided gap estimate remain explicit
hypotheses. They must be supplied by the volume-polynomial normalization and
Theorem 5.5 before this can imply the paper's main Theorem 1.1.
-/

open Filter Polynomial Asymptotics Set
open scoped Topology Polynomial.Bivariate

namespace VolumePolynomials

theorem hasPolynomialRelation_comparisonRoot {α : Type*} (l : Filter α) (s : α → ℝ) :
    HasPolynomialRelation l s (fun x => comparisonRoot (s x)) := by
  refine ⟨Y ^ 2 - C (1 + X) * Y + C (C (1 / 2) * X), ?_, ?_⟩
  · intro hzero
    have hcoeff := congrArg (fun p : ℝ[X][Y] => p.coeff 2) hzero
    norm_num [Polynomial.coeff_one] at hcoeff
  · apply Filter.Eventually.of_forall
    intro x
    have hquad := comparisonRoot_quadratic (s x)
    simp only [evalEval_add, evalEval_sub, evalEval_pow, evalEval_mul, evalEval_X,
      evalEval_C, eval_add, eval_one, eval_X, eval_mul, eval_C]
    nlinarith [hquad]

/-- A semialgebraic set's attained lower fiber endpoints satisfy an actual
nonzero polynomial equation on every sufficiently small positive interval. -/
theorem polynomialRelation_of_semialgebraic_minima
    {S : Set (Fin 2 → ℝ)} {b : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hS : TauCeti.IsSemialgebraic S)
    (hattain : ∀ x ∈ Ioo 0 a, ![x, b x] ∈ S)
    (hminimum : ∀ x ∈ Ioo 0 a, ∀ y : ℝ, ![x, y] ∈ S → b x ≤ y) :
    HasPolynomialRelation atTop (fun x : ℝ => x⁻¹) (fun x => b x⁻¹) := by
  obtain ⟨p, hp, hfront⟩ := frontier_polynomial_relation hS
  let q : ℝ[X][Y] := Polynomial.Bivariate.swap (twoVariableEquiv p)
  have hq : q ≠ 0 := by
    intro hqzero
    apply hp
    apply twoVariableEquiv.injective
    apply Polynomial.Bivariate.swap.injective
    simpa only [map_zero] using hqzero
  refine ⟨q, hq, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_inv_atTop_zero.eventually (Iio_mem_nhds ha)] with x hx hxsmall
  have hxin : x⁻¹ ∈ Ioo 0 a := ⟨inv_pos.mpr hx, hxsmall⟩
  change (Polynomial.Bivariate.swap (twoVariableEquiv p)).evalEval x⁻¹ (b x⁻¹) = 0
  rw [bivariate_eval_swap, twoVariableEquiv_eval]
  exact hfront _ (fiber_minimum_mem_frontier (hattain _ hxin) (hminimum _ hxin))

/-- The exact logarithmic minimum-gap implication, with no quantifier-elimination
assumption and no semialgebraicity hypothesis about the minimum function itself. -/
theorem not_semialgebraic_of_logarithmic_minimum_gap_frontier
    {S : Set (Fin 2 → ℝ)} {b : ℝ → ℝ} {a c C : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hattain : ∀ x ∈ Ioo 0 a, ![x, b x] ∈ S)
    (hminimum : ∀ x ∈ Ioo 0 a, ∀ y : ℝ, ![x, y] ∈ S → b x ≤ y)
    (hgap : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      c * x ^ 3 * Real.log x⁻¹ ≤ comparisonRoot x - b x ∧
      comparisonRoot x - b x ≤ C * x ^ 3 * Real.log x⁻¹) :
    ¬ TauCeti.IsSemialgebraic S := by
  intro hS
  have hb := polynomialRelation_of_semialgebraic_minima ha hS hattain hminimum
  have hr := hasPolynomialRelation_comparisonRoot atTop (fun x : ℝ => x⁻¹)
  have hnz : ∀ᶠ x in atTop, (x : ℝ)⁻¹ ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact inv_ne_zero hx.ne'
  have hrelation := hasPolynomialRelation_scaled_gap hr hb hnz 3
  have hbound : ∀ᶠ x in atTop,
      c * Real.log x ≤ (comparisonRoot x⁻¹ - b x⁻¹) / (x⁻¹) ^ 3 ∧
      (comparisonRoot x⁻¹ - b x⁻¹) / (x⁻¹) ^ 3 ≤ C * Real.log x := by
    filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually hgap,
      eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    have hpow : 0 < (x⁻¹) ^ 3 := pow_pos (inv_pos.mpr hxpos) 3
    simp only [inv_inv] at hx
    constructor
    · apply (le_div_iff₀ hpow).mpr
      nlinarith [hx.1]
    · apply (div_le_iff₀ hpow).mpr
      nlinarith [hx.2]
  obtain ⟨hinf, hlog⟩ := growth_of_two_sided_log_bounds hc hbound
  exact no_polynomialRelation_of_logBound hinf hlog hrelation

end VolumePolynomials
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/ThresholdFrontier.lean -/

/- BEGIN SOURCE: VolumePolynomials/NormalizedThreshold.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Attained minima of the actual normalized cubic geometry

The fiber is defined by literal bodies and the equalities in (3.2), with
`α = 2*s`. Compactness and a positive lower bound on `T` prove attainment;
the threshold is not supplied as an assumed minimum function. Proposition
3.1 is the separate equivalence with the original coefficient slice.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

structure NormalizedData (s z : ℝ) where
  A : ConvexBody Plane
  B : ConvexBody Plane
  C : ConvexBody Plane
  T : ℝ
  T_pos : 0 < T
  A_width : width A = 1
  A_height : height A = s
  A_area : volume.real (A : Set Plane) = 2 * s * T
  B_width : width B = 1
  B_height : height B = 1
  C_width : width C = 1
  C_height : height C = 1
  B_area : volume.real (B : Set Plane) = T
  C_area : volume.real (C : Set Plane) = T
  triple_value : 6 * triple A B C = 2 * T * z

def NormalizedRealizable (s z : ℝ) : Prop := Nonempty (NormalizedData s z)
def normalizedThreshold (s : ℝ) : ℝ := sInf {z : ℝ | NormalizedRealizable s z}
def normalizedSlice : Set (Fin 2 → ℝ) := {p | NormalizedRealizable (p 0) (p 1)}

theorem triple_translate (A B C : ConvexBody Plane) (a b c : Plane) :
    triple (translateBody a A) (translateBody b B) (translateBody c C) = triple A B C := by
  first
  | have h := mixed3_translate (mapBody embedXY A) (mapBody embedYZ B) (mapBody embedXZ C)
      (embedXY a) (embedYZ b) (embedXZ c)
    simpa only [triple, mapBody_translate] using h

def NormalizedData.translate {s z : ℝ} (D : NormalizedData s z) (a b c : Plane) :
    NormalizedData s z where
  A := translateBody a D.A
  B := translateBody b D.B
  C := translateBody c D.C
  T := D.T
  T_pos := D.T_pos
  A_width := (width_translate _ _).trans D.A_width
  A_height := (height_translate _ _).trans D.A_height
  A_area := (area_translate _ _).trans D.A_area
  B_width := (width_translate _ _).trans D.B_width
  B_height := (height_translate _ _).trans D.B_height
  C_width := (width_translate _ _).trans D.C_width
  C_height := (height_translate _ _).trans D.C_height
  B_area := (area_translate _ _).trans D.B_area
  C_area := (area_translate _ _).trans D.C_area
  triple_value := by rw [triple_translate]; exact D.triple_value

theorem normalized_nonempty {s : ℝ} (hs : 0 < s) (hsSmall : s ≤ 1 / 2) :
    ∃ z : ℝ, NormalizedRealizable s z ∧ z ≤ 2 := by
  first
  | obtain ⟨A, B, C, T, z, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh,
      hBa, hCa, hz, hgap⟩ := geometric_threshold_lower hs hsSmall
    have hlog : 0 ≤ Real.log (1 / s) :=
      Real.log_nonneg ((one_le_div hs).mpr (by linarith))
    have hterm : 0 ≤ (3 / 51200 : ℝ) * s ^ 3 * Real.log (1 / s) := by positivity
    have hr := comparisonRoot_le_one_add hs.le
    exact ⟨z, ⟨⟨A, B, C, T, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh, hBa, hCa, hz⟩⟩,
      by linarith⟩

def separationConstant (s : ℝ) : ℝ := 1 + s - 2 * Real.sqrt s

theorem separationConstant_pos {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    0 < separationConstant s := by
  first
  | have hr := Real.sqrt_nonneg s
    have hsq := Real.sq_sqrt hs
    have hr1 : Real.sqrt s < 1 := by nlinarith
    have hdiff : 0 < (1 - Real.sqrt s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
    dsimp [separationConstant]
    nlinarith

theorem NormalizedData.separation {s z : ℝ} (D : NormalizedData s z) (hs : 0 < s) :
    separationConstant s ≤ 2 * D.T * z := by
  first
  | obtain ⟨Q, hQ, _⟩ := proposition_4_3 D.B D.C D.B_width D.B_height D.C_width D.C_height
    have hcorner := mixedArea_corner_inequality D.A Q
    rw [D.A_width, D.A_height, hQ.1, hQ.2.1, one_mul, mul_one] at hcorner
    simp only [one_mul, mul_one] at hcorner
    have hAu := area_le_width_mul_height D.A
    rw [D.A_width, D.A_height, one_mul] at hAu
    have hQu := area_le_width_mul_height Q
    rw [hQ.1, hQ.2.1, one_mul] at hQu
    have hA0 : 0 ≤ volume.real (D.A : Set Plane) := measureReal_nonneg
    have hQ0 : 0 ≤ volume.real (Q : Set Plane) := measureReal_nonneg
    have hprod : (s - volume.real (D.A : Set Plane)) * (1 - volume.real (Q : Set Plane)) ≤ s := by
      first
      | have h := mul_le_mul_of_nonneg_left (show 1 - volume.real (Q : Set Plane) ≤ 1 by linarith)
          (show 0 ≤ s - volume.real (D.A : Set Plane) by linarith)
        nlinarith
    have hroot := Real.sqrt_le_sqrt hprod
    have heq := hQ.2.2 D.A
    rw [D.triple_value] at heq
    dsimp [separationConstant]
    linarith

theorem NormalizedData.T_lower {s z : ℝ} (D : NormalizedData s z)
    (hs : 0 < s) (hz : z ≤ 2) : separationConstant s / 4 ≤ D.T := by
  first
  | have hc := D.separation hs
    have h := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * D.T from mul_nonneg (by norm_num) D.T_pos.le)
    linarith

theorem body_subset_box_of_widths (K : ConvexBody Plane) (h0 : (0 : Plane) ∈ K)
    (hw : width K ≤ 1) (hh : height K ≤ 1) :
    (K : Set Plane) ⊆ Icc (-1, -1) (1, 1) := by
  first
  | intro p hp
    have hpos (i : Fin 4) : 0 ≤ SupportGeometry.support (K : Set Plane) (axisNormals i) := by
      first
      | simpa only [map_zero] using SupportGeometry.le_support K.isCompact (axisNormals i) h0
    have hx := support_axisX_sum K
    have hy := support_axisY_sum K
    have hpx := SupportGeometry.le_support K.isCompact (axisNormals 0) hp
    have hnx := SupportGeometry.le_support K.isCompact (axisNormals 1) hp
    have hpy := SupportGeometry.le_support K.isCompact (axisNormals 3) hp
    have hny := SupportGeometry.le_support K.isCompact (axisNormals 2) hp
    have h0' := hpos 0
    have h1' := hpos 1
    have h2' := hpos 2
    have h3' := hpos 3
    simp only [axisNormals, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      normal_apply, one_mul, zero_mul, neg_one_mul, sub_zero, zero_sub] at hpx hnx hpy hny h0' h1' h2' h3'
    change (-1 ≤ p.1 ∧ -1 ≤ p.2) ∧ (p.1 ≤ 1 ∧ p.2 ≤ 1)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

def centeredBoxBodies : Set (ConvexBody Plane) :=
  {Q | (0 : Plane) ∈ Q ∧ (Q : Set Plane) ⊆ Icc (-1, -1) (1, 1)}

def normalizedTupleConstraints (s t : ℝ) : Set (Fin 3 → ConvexBody Plane) :=
  {K | (∀ i, width (K i) = 1) ∧
    (∀ i, height (K i) = (![s, 1, 1] : Fin 3 → ℝ) i) ∧
    volume.real (K 0 : Set Plane) = 2 * s * volume.real (K 1 : Set Plane) ∧
    volume.real (K 2 : Set Plane) = volume.real (K 1 : Set Plane) ∧
    t ≤ volume.real (K 1 : Set Plane)}

def normalizedCompactTuples (s t : ℝ) : Set (Fin 3 → ConvexBody Plane) :=
  (Set.pi Set.univ (fun _ : Fin 3 => centeredBoxBodies)) ∩ normalizedTupleConstraints s t

theorem isClosed_normalizedTupleConstraints (s t : ℝ) :
    IsClosed (normalizedTupleConstraints s t) := by
  first
  | have hw : IsClosed {K : Fin 3 → ConvexBody Plane | ∀ i, width (K i) = 1} := by
      first
      | simp only [ofPred_forall]
        exact isClosed_iInter (fun i => isClosed_eq (continuous_width.comp (continuous_apply i)) continuous_const)
    have hh : IsClosed {K : Fin 3 → ConvexBody Plane |
        ∀ i, height (K i) = (![s, 1, 1] : Fin 3 → ℝ) i} := by
      first
      | simp only [ofPred_forall]
        exact isClosed_iInter (fun i => isClosed_eq (continuous_height.comp (continuous_apply i)) continuous_const)
    have ha (i : Fin 3) : Continuous (fun K : Fin 3 → ConvexBody Plane => volume.real (K i : Set Plane)) :=
      (continuous_convexBody_realMeasure volume).comp (continuous_apply i)
    exact hw.inter (hh.inter ((isClosed_eq (ha 0) (continuous_const.mul (ha 1))).inter
      ((isClosed_eq (ha 2) (ha 1)).inter (isClosed_le continuous_const (ha 1)))))

theorem isCompact_normalizedCompactTuples (s t : ℝ) :
    IsCompact (normalizedCompactTuples s t) := by
  first
  | exact (isCompact_univ_pi (fun _ : Fin 3 =>
      isCompact_bodies_in_compact (E := Plane) (isCompact_Icc : IsCompact (Icc ((-1, -1) : Plane) (1, 1))))).inter_right
        (isClosed_normalizedTupleConstraints s t)

def normalizedTupleValue (K : Fin 3 → ConvexBody Plane) : ℝ :=
  (6 * triple (K 0) (K 1) (K 2)) / (2 * volume.real (K 1 : Set Plane))

theorem continuous_triple_tuple :
    Continuous (fun K : Fin 3 → ConvexBody Plane => triple (K 0) (K 1) (K 2)) := by
  first
  | apply (continuous_mixedVolume volume 3).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_mapBody embedXY).comp (continuous_apply 0)
    · exact (continuous_mapBody embedYZ).comp (continuous_apply 1)
    · exact (continuous_mapBody embedXZ).comp (continuous_apply 2)

theorem continuousOn_normalizedTupleValue (s t : ℝ) (ht : 0 < t) :
    ContinuousOn normalizedTupleValue (normalizedCompactTuples s t) := by
  first
  | apply (continuous_const.mul continuous_triple_tuple).continuousOn.div
      (continuous_const.mul ((continuous_convexBody_realMeasure volume).comp (continuous_apply 1))).continuousOn
    intro K hK
    have hT : 0 < volume.real (K 1 : Set Plane) := ht.trans_le hK.2.2.2.2.2
    change (2 * volume.real (K 1 : Set Plane) : ℝ) ≠ 0
    exact mul_ne_zero (by norm_num) hT.ne' 

def dataOfNormalizedTuple {s t : ℝ} (ht : 0 < t)
    (K : Fin 3 → ConvexBody Plane) (hK : K ∈ normalizedCompactTuples s t) :
    NormalizedData s (normalizedTupleValue K) where
  A := K 0
  B := K 1
  C := K 2
  T := volume.real (K 1 : Set Plane)
  T_pos := ht.trans_le hK.2.2.2.2.2
  A_width := hK.2.1 0
  A_height := hK.2.2.1 0
  A_area := hK.2.2.2.1
  B_width := hK.2.1 1
  B_height := hK.2.2.1 1
  C_width := hK.2.1 2
  C_height := hK.2.2.1 2
  B_area := rfl
  C_area := hK.2.2.2.2.1
  triple_value := by
    first
    | dsimp [normalizedTupleValue]
      have hp : 0 < volume.real (K 1 : Set Plane) := ht.trans_le hK.2.2.2.2.2
      field_simp [hp.ne']

theorem NormalizedData.exists_centered_tuple {s z t : ℝ} (D : NormalizedData s z)
    (hs1 : s ≤ 1) (ht : t ≤ D.T) :
    ∃ K ∈ normalizedCompactTuples s t, normalizedTupleValue K = z := by
  first
  | obtain ⟨a, ha⟩ := D.A.nonempty
    obtain ⟨b, hb⟩ := D.B.nonempty
    obtain ⟨c, hc⟩ := D.C.nonempty
    let E := D.translate (-a) (-b) (-c)
    let K : Fin 3 → ConvexBody Plane := ![E.A, E.B, E.C]
    have h0 (i : Fin 3) : (0 : Plane) ∈ K i := by
      first
      | fin_cases i
        · exact zero_mem_translateBody_neg ha
        · exact zero_mem_translateBody_neg hb
        · exact zero_mem_translateBody_neg hc
    have hw (i : Fin 3) : width (K i) = 1 := by
      first
      | fin_cases i
        · exact E.A_width
        · exact E.B_width
        · exact E.C_width
    have hh (i : Fin 3) : height (K i) = (![s, 1, 1] : Fin 3 → ℝ) i := by
      first
      | fin_cases i
        · exact E.A_height
        · exact E.B_height
        · exact E.C_height
    have hKh (i : Fin 3) : height (K i) ≤ 1 := by
      first
      | rw [hh]
        fin_cases i
        · exact hs1
        · norm_num
        · norm_num
    refine ⟨K, ⟨?_, hw, hh, ?_, ?_, ?_⟩, ?_⟩
    · intro i _
      exact ⟨h0 i, body_subset_box_of_widths (K i) (h0 i) (hw i).le (hKh i)⟩
    · change volume.real (E.A : Set Plane) = 2 * s * volume.real (E.B : Set Plane)
      rw [E.A_area, E.B_area]
    · change volume.real (E.C : Set Plane) = volume.real (E.B : Set Plane)
      rw [E.C_area, E.B_area]
    · change t ≤ volume.real (E.B : Set Plane)
      rw [E.B_area]
      exact ht
    · change 6 * triple E.A E.B E.C / (2 * volume.real (E.B : Set Plane)) = z
      rw [E.B_area, E.triple_value]
      field_simp [E.T_pos.ne']

theorem normalized_threshold_attained {s : ℝ} (hs : 0 < s) (hsSmall : s ≤ 1 / 2) :
    NormalizedRealizable s (normalizedThreshold s) ∧
      ∀ z : ℝ, NormalizedRealizable s z → normalizedThreshold s ≤ z := by
  first
  | let t : ℝ := separationConstant s / 4
    have ht : 0 < t := div_pos (separationConstant_pos hs.le (by linarith)) (by norm_num)
    obtain ⟨z0, ⟨D0⟩, hz0⟩ := normalized_nonempty hs hsSmall
    obtain ⟨K0, hK0, hvalue0⟩ := D0.exists_centered_tuple (by linarith) (D0.T_lower hs hz0)
    obtain ⟨Kmin, hKmin, hmin⟩ := (isCompact_normalizedCompactTuples s t).exists_isMinOn
      ⟨K0, hK0⟩ (continuousOn_normalizedTupleValue s t ht)
    have hdata : NormalizedRealizable s (normalizedTupleValue Kmin) :=
      ⟨dataOfNormalizedTuple ht Kmin hKmin⟩
    have hbound (z : ℝ) (hz : NormalizedRealizable s z) : normalizedTupleValue Kmin ≤ z := by
      first
      | rcases hz with ⟨D⟩
        by_cases hz2 : z ≤ 2
        · obtain ⟨K, hK, hvalue⟩ := D.exists_centered_tuple (by linarith) (D.T_lower hs hz2)
          rw [← hvalue]
          exact hmin hK
        · have h := hmin hK0
          change normalizedTupleValue Kmin ≤ normalizedTupleValue K0 at h
          rw [hvalue0] at h
          linarith
    have hleast : IsLeast {z : ℝ | NormalizedRealizable s z} (normalizedTupleValue Kmin) :=
      ⟨hdata, hbound⟩
    have heq : normalizedThreshold s = normalizedTupleValue Kmin := hleast.csInf_eq
    rw [heq]
    exact ⟨hdata, hbound⟩

/-- The full two-sided logarithmic gap for the actual normalized geometry.
The constants are explicit; the fiber minimum is proved to be attained. -/
theorem normalized_threshold_gap {s : ℝ} (hs : 0 < s)
    (hsmall : s < min (1 / 128) (Real.exp (-1))) :
    (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤ comparisonRoot s - normalizedThreshold s ∧
      comparisonRoot s - normalizedThreshold s ≤ 34816 * s ^ 3 * Real.log (1 / s) := by
  first
  | have hsSmall : s ≤ 1 / 2 := by
      first
      | have h := hsmall.trans_le (min_le_left _ _)
        linarith
    obtain ⟨⟨D⟩, hmin⟩ := normalized_threshold_attained hs hsSmall
    constructor
    · obtain ⟨A, B, C, T, z, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh,
        hBa, hCa, hz, hgap⟩ := geometric_threshold_lower hs hsSmall
      have hle := hmin z ⟨⟨A, B, C, T, hT, hAw, hAh, hAa, hBw, hBh,
        hCw, hCh, hBa, hCa, hz⟩⟩
      linarith
    · obtain ⟨Q, hQ, _⟩ := proposition_4_3 D.B D.C D.B_width D.B_height D.C_width D.C_height
      apply geometric_threshold_upper hs hsmall D.T_pos D.A_width D.A_height D.A_area.ge
        D.B_width D.B_height D.C_width D.C_height D.B_area D.C_area hQ
      rw [← D.triple_value]
      exact hQ.2.2 D.A

theorem normalizedSlice_not_semialgebraic : ¬ TauCeti.IsSemialgebraic normalizedSlice := by
  first
  | let a : ℝ := min (1 / 128) (Real.exp (-1))
    have ha : 0 < a := lt_min (by norm_num) (Real.exp_pos _)
    apply not_semialgebraic_of_logarithmic_minimum_gap_frontier
      (S := normalizedSlice) (b := normalizedThreshold) (a := a)
      (c := 3 / 51200) (C := 34816) ha (by norm_num)
    · intro s hs
      have hssmall : s ≤ 1 / 2 := by
        first
        | have h := hs.2.trans_le (min_le_left (1 / 128 : ℝ) (Real.exp (-1)))
          linarith
      exact (normalized_threshold_attained hs.1 hssmall).1
    · intro s hs z hz
      have hssmall : s ≤ 1 / 2 := by
        first
        | have h := hs.2.trans_le (min_le_left (1 / 128 : ℝ) (Real.exp (-1)))
          linarith
      exact (normalized_threshold_attained hs.1 hssmall).2 z hz
    · filter_upwards [self_mem_nhdsWithin,
        (show ∀ᶠ s in 𝓝[>] (0 : ℝ), s < a from
          Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (show ∀ᶠ s : ℝ in 𝓝 0, s < a from Iio_mem_nhds ha))] with s hs hsa
      simpa only [one_div] using normalized_threshold_gap hs hsa

end VolumePolynomials.PlanarInteraction
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/NormalizedThreshold.lean -/

/- BEGIN SOURCE: VolumePolynomials/LiftedThresholdReduction.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# From the geometric lifting proposition to the boundary obstruction

The affine slice and its minimum are defined in the original coefficient
locus. Closedness proves attainment. Polygonal cubic witnesses lift to all
dimensions. The remaining forward-normalization premise in the final
transfer lemma is discharged by the geometric lifting theorem, not treated
as an axiom or a definition of realizability.
-/

open Set MeasureTheory Filter
open scoped Topology Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner

def NormalizedData.toPlanarData {s z : ℝ} (D : NormalizedData s z) :
    NormalizedPlanarData (2 * s) s z where
  A := D.A
  B := D.B
  C := D.C
  T := D.T
  T_pos := D.T_pos
  A_width := D.A_width
  A_height := D.A_height
  A_area := D.A_area.ge
  B_width := D.B_width
  B_height := D.B_height
  C_width := D.C_width
  C_height := D.C_height
  B_area := D.B_area
  C_area := D.C_area
  triple_value := D.triple_value

theorem NormalizedData.mem_cubic_locus {s z : ℝ} (D : NormalizedData s z) :
    CubicSlice.coefficients (2 * s) s z ∈ VolumeLocus 3 3 :=
  normalized_mem_volumeLocus D.toPlanarData D.A_area

theorem NormalizedData.mem_lifted_slice {s z : ℝ} (D : NormalizedData s z) (k : ℕ) :
    z ∈ HigherLift.fiberValues k s :=
  HigherLift.mem_volumeLocus_of_cubic_all k D.mem_cubic_locus

theorem NormalizedPlanarData.threshold_upper {s z : ℝ}
    (D : NormalizedPlanarData (2 * s) s z) (hs : 0 < s)
    (hsmall : s < min (1 / 128) (Real.exp (-1))) :
    comparisonRoot s - z ≤ 34816 * s ^ 3 * Real.log (1 / s) := by
  first
  | obtain ⟨Q, hQ, hQa⟩ := proposition_4_3 D.B D.C D.B_width D.B_height D.C_width D.C_height
    apply geometric_threshold_upper hs hsmall D.T_pos D.A_width D.A_height D.A_area
      D.B_width D.B_height D.C_width D.C_height D.B_area D.C_area hQ
    exact D.triple_value.symm.trans (hQ.2.2 D.A)

end PlanarInteraction

namespace HigherLift

open PlanarInteraction

theorem fiberValues_nonempty (k : ℕ) {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 2) :
    (fiberValues k s).Nonempty := by
  first
  | obtain ⟨z, ⟨D⟩, hz⟩ := normalized_nonempty hs hsmall
    exact ⟨z, D.mem_lifted_slice k⟩

theorem boundaryValue_attained (k : ℕ) {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 2) :
    boundaryValue k s ∈ fiberValues k s ∧
      ∀ z ∈ fiberValues k s, boundaryValue k s ≤ z :=
  boundaryValue_attained_of_nonempty k s (fiberValues_nonempty k hs hsmall)

theorem lifted_lower_gap_witness (k : ℕ) {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 2) :
    ∃ z ∈ fiberValues k s,
      (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤ comparisonRoot s - z := by
  first
  | obtain ⟨A, B, C, T, z, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh,
      hBa, hCa, hz, hgap⟩ := geometric_threshold_lower hs hsmall
    let D : NormalizedData s z :=
      ⟨A, B, C, T, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh, hBa, hCa, hz⟩
    exact ⟨z, D.mem_lifted_slice k, hgap⟩

theorem boundaryValue_gap_lower (k : ℕ) {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 2) :
    (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤ comparisonRoot s - boundaryValue k s := by
  first
  | obtain ⟨z, hz, hgap⟩ := lifted_lower_gap_witness k hs hsmall
    have hmin := (boundaryValue_attained k hs hsmall).2 z hz
    linarith

/-- This transfer lemma isolates the exact geometric statement still to be
supplied: every original realization must yield actual normalized bodies.
It does not introduce a weaker realization relation. -/
theorem coefficientSlice_not_semialgebraic_of_normalization (k : ℕ)
    (hforward : ∀ s z : ℝ, 0 < s → s < 1 → z ∈ fiberValues k s →
      Nonempty (NormalizedPlanarData (2 * s) s z)) :
    ¬ TauCeti.IsSemialgebraic (coefficientSlice k) := by
  first
  | let a : ℝ := min (1 / 128) (Real.exp (-1))
    have ha : 0 < a := lt_min (by norm_num) (Real.exp_pos _)
    apply not_semialgebraic_of_logarithmic_minimum_gap_frontier
      (S := coefficientSlice k) (b := boundaryValue k) (a := a)
      (c := 3 / 51200) (C := 34816) ha (by norm_num)
    · intro s hs
      have hssmall : s ≤ 1 / 2 := by
        first
        | have h := hs.2.trans_le (min_le_left (1 / 128 : ℝ) (Real.exp (-1)))
          linarith
      exact (boundaryValue_attained k hs.1 hssmall).1
    · intro s hs z hz
      have hssmall : s ≤ 1 / 2 := by
        first
        | have h := hs.2.trans_le (min_le_left (1 / 128 : ℝ) (Real.exp (-1)))
          linarith
      exact (boundaryValue_attained k hs.1 hssmall).2 z hz
    · filter_upwards [self_mem_nhdsWithin,
        (show ∀ᶠ s in 𝓝[>] (0 : ℝ), s < a from
          Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (show ∀ᶠ s : ℝ in 𝓝 0, s < a from Iio_mem_nhds ha))] with s hs hsa
      have hssmall : s ≤ 1 / 2 := by
        first
        | have h := hsa.trans_le (min_le_left (1 / 128 : ℝ) (Real.exp (-1)))
          linarith
      obtain ⟨D⟩ := hforward s (boundaryValue k s) hs (by linarith)
        (boundaryValue_attained k hs hssmall).1
      exact ⟨by simpa only [one_div] using boundaryValue_gap_lower k hs hssmall,
        by simpa only [one_div] using D.threshold_upper hs hsa⟩

theorem volumeLocus_not_semialgebraic_of_normalization (k : ℕ)
    (hforward : ∀ s z : ℝ, 0 < s → s < 1 → z ∈ fiberValues k s →
      Nonempty (NormalizedPlanarData (2 * s) s z)) :
    ¬ TauCeti.IsSemialgebraic (VolumeLocus 3 (3 + k)) := by
  first
  | intro h
    exact coefficientSlice_not_semialgebraic_of_normalization k hforward
      (isSemialgebraic_coefficientSlice k h)

end HigherLift
end VolumePolynomials
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/LiftedThresholdReduction.lean -/

/- BEGIN SOURCE: VolumePolynomials/HigherLiftForward.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Normalization of every realization of the lifted slice

The input below is the original realization relation for all ordinary
coefficients. The fiber frame, independence of its three planes, Fubini
identity, mean body, and scale factors are all constructed from that input.
No geometric normalization is an additional premise of the final result.

The zero-dimensional base recovers the equality in Proposition 3.1;
positive base dimension gives the area inequality in Proposition 6.2.
-/

open Set MeasureTheory

namespace VolumePolynomials.HigherLift

open PlanarExtrusion PlanarInteraction

theorem normalizedPlanarData_of_realizes {k : ℕ} {α s z : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hs1 : s < 1)
    {K : Fin 3 → Body (3 + k)} (hK : Realizes K (coefficients k α s z)) :
    ∃ D : NormalizedPlanarData α s z,
      k = 0 → volume.real (D.A : Set Plane) = α * D.T := by
  first
  | obtain ⟨F⟩ := exists_fiberFrameData hα hs hK
    obtain ⟨C⟩ := F.exists_coordinateFiberData (F.transverse hα hs hs1)
    exact ⟨C.normalize hα, C.normalize_area_zero hα⟩

theorem normalizedPlanarData_of_mem {k : ℕ} {α s z : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hs1 : s < 1)
    (h : coefficients k α s z ∈ VolumeLocus 3 (3 + k)) :
    Nonempty (NormalizedPlanarData α s z) := by
  first
  | obtain ⟨K, hK⟩ := h
    obtain ⟨D, _⟩ := normalizedPlanarData_of_realizes hα hs hs1 hK
    exact ⟨D⟩

/-- The complete geometric conclusion of the forward direction of
Proposition 6.2, including its corner inequality. This also holds for `k = 0`.
The original cubic equality is stated separately below. -/
theorem proposition_6_2_forward {k : ℕ} {α s z : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hs1 : s < 1)
    {K : Fin 3 → Body (3 + k)} (hK : Realizes K (coefficients k α s z)) :
    ∃ (D : NormalizedPlanarData α s z) (Q : ConvexBody Plane),
      IsInteraction D.B D.C Q ∧
      D.T ≤ volume.real (Q : Set Plane) ∧
      2 * D.T * z = 2 * PlanarMixedForm.mixedArea volume D.A Q ∧
      1 + s - 2 * Real.sqrt ((s - α * D.T) *
        (1 - volume.real (Q : Set Plane))) ≤ 2 * D.T * z ∧
      α * D.T ≤ s := by
  first
  | obtain ⟨D, _⟩ := normalizedPlanarData_of_realizes hα hs hs1 hK
    obtain ⟨Q, hQ, hQa⟩ := proposition_4_3 D.B D.C
      D.B_width D.B_height D.C_width D.C_height
    have hTq : D.T ≤ volume.real (Q : Set Plane) := by
      first
      | simpa only [D.B_area, D.C_area, max_self] using hQa
    have hz : 2 * D.T * z = 2 * PlanarMixedForm.mixedArea volume D.A Q :=
      D.triple_value.symm.trans (hQ.2.2 D.A)
    have hAa := area_le_width_mul_height D.A
    rw [D.A_width, D.A_height, one_mul] at hAa
    have hQa' := area_le_width_mul_height Q
    rw [hQ.1, hQ.2.1, one_mul] at hQa'
    have hprod : (s - volume.real (D.A : Set Plane)) *
        (1 - volume.real (Q : Set Plane)) ≤
        (s - α * D.T) * (1 - volume.real (Q : Set Plane)) :=
      mul_le_mul_of_nonneg_right (by linarith [D.A_area]) (by linarith)
    have hsqrt := Real.sqrt_le_sqrt hprod
    have hcorner := PlanarCorner.mixedArea_corner_inequality D.A Q
    rw [D.A_width, D.A_height, hQ.1, hQ.2.1, one_mul, mul_one] at hcorner
    simp only [one_mul, mul_one] at hcorner
    refine ⟨D, Q, hQ, hTq, hz, ?_, D.A_area.trans hAa⟩
    linarith

/-- The geometric premise used by the boundary theorem is now a theorem
of the original coefficient locus, for every base dimension. -/
theorem fiberValues_normalized (k : ℕ) (s z : ℝ)
    (hs : 0 < s) (hs1 : s < 1) (hz : z ∈ fiberValues k s) :
    Nonempty (NormalizedPlanarData (2 * s) s z) :=
  normalizedPlanarData_of_mem (by linarith) hs hs1 hz

/-- Theorem 5.5 for the actual cubic boundary (`k = 0`), together with
the same two-sided estimate on every lifted coefficient slice. -/
theorem boundaryValue_logarithmic_gap (k : ℕ) {s : ℝ} (hs : 0 < s)
    (hsmall : s < min (1 / 128) (Real.exp (-1))) :
    (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤
        comparisonRoot s - boundaryValue k s ∧
      comparisonRoot s - boundaryValue k s ≤
        34816 * s ^ 3 * Real.log (1 / s) := by
  first
  | have hs128 : s < 1 / 128 := hsmall.trans_le (min_le_left _ _)
    have hshalf : s ≤ 1 / 2 := by linarith
    obtain ⟨D⟩ := fiberValues_normalized k s (boundaryValue k s) hs (by linarith)
      (boundaryValue_attained k hs hshalf).1
    exact ⟨boundaryValue_gap_lower k hs hshalf, D.threshold_upper hs hsmall⟩

theorem coefficientSlice_not_semialgebraic (k : ℕ) :
    ¬ TauCeti.IsSemialgebraic (coefficientSlice k) :=
  coefficientSlice_not_semialgebraic_of_normalization k (fiberValues_normalized k)

theorem volumeLocus_not_semialgebraic (k : ℕ) :
    ¬ TauCeti.IsSemialgebraic (VolumeLocus 3 (3 + k)) :=
  volumeLocus_not_semialgebraic_of_normalization k (fiberValues_normalized k)

end HigherLift

namespace PlanarInteraction

open PlanarExtrusion HigherLift

/-- Proposition 3.1 with every width, area and mixed-volume equality
retained in `NormalizedPlanarData` and the explicit area equality below. -/
theorem proposition_3_1 {α s z : ℝ} (hα : 0 < α) (hs : 0 < s) (hs1 : s < 1) :
    CubicSlice.coefficients α s z ∈ VolumeLocus 3 3 ↔
      ∃ D : NormalizedPlanarData α s z,
        volume.real (D.A : Set Plane) = α * D.T := by
  first
  | constructor
    · intro h
      have hzero : HigherLift.coefficients 0 α s z ∈ VolumeLocus 3 (3 + 0) := by
        first
        | simpa only [HigherLift.coefficients_zero] using h
      obtain ⟨K, hK⟩ := hzero
      obtain ⟨D, hD⟩ := HigherLift.normalizedPlanarData_of_realizes hα hs hs1 hK
      exact ⟨D, hD rfl⟩
    · rintro ⟨D, hD⟩
      exact normalized_mem_volumeLocus D hD

end PlanarInteraction
end VolumePolynomials
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/HigherLiftForward.lean -/

/- BEGIN SOURCE: VolumePolynomials/BinaryPolynomial.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! The literal binomially normalized binary polynomial and its unique
coefficient sequence. Only the entries from zero through the degree occur. -/

open Set MeasureTheory Polynomial
open scoped Pointwise BigOperators

namespace VolumePolynomials.BinarySimplex

def value (d : ℕ) (a : ℕ → ℝ) (t s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * a i * t ^ (d - i) * s ^ i

def Realizes (d : ℕ) (a : ℕ → ℝ) (K L : Body d) : Prop :=
  ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → bodyVolume (t • K + s • L) = value d a t s

def univariate (d : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i ((d.choose i : ℝ) * a i)

theorem eval_univariate (d : ℕ) (a : ℕ → ℝ) (s : ℝ) :
    (univariate d a).eval s = value d a 1 s := by
  first
  | simp only [univariate, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      value, one_pow, mul_one]

theorem coeff_univariate {d i : ℕ} (a : ℕ → ℝ) (hi : i ≤ d) :
    (univariate d a).coeff i = (d.choose i : ℝ) * a i := by
  first
  | simp [univariate, Polynomial.coeff_monomial, Finset.mem_range.mpr (show i < d + 1 by omega)]

theorem sequence_eq_of_value_eq {d : ℕ} {a b : ℕ → ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → value d a 1 s = value d b 1 s) :
    ∀ i ≤ d, a i = b i := by
  first
  | have hp : univariate d a = univariate d b := by
      first
      | apply Polynomial.eq_of_infinite_eval_eq
        apply (Set.Ici_infinite (0 : ℝ)).mono
        intro s hs
        simpa only [Set.mem_setOf_eq, eval_univariate] using h s hs
    intro i hi
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff i) hp
    rw [coeff_univariate a hi, coeff_univariate b hi] at hc
    have hchoose : (d.choose i : ℝ) ≠ 0 := by
      first
      | exact_mod_cast (Nat.choose_pos hi).ne'
    exact mul_left_cancel₀ hchoose hc

theorem Realizes.unique {d : ℕ} {a b : ℕ → ℝ} {K L : Body d}
    (ha : Realizes d a K L) (hb : Realizes d b K L) : ∀ i ≤ d, a i = b i :=
  sequence_eq_of_value_eq (fun s hs => (ha 1 s zero_le_one hs).symm.trans (hb 1 s zero_le_one hs))

end VolumePolynomials.BinarySimplex
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BinaryPolynomial.lean -/

/- BEGIN SOURCE: VolumePolynomials/BinarySequences.lean -/
section


@[expose] public section

set_option autoImplicit false

/-!
# The coefficient inequalities in the binary realization theorem

The inequalities are exactly (A.1), including all separated-index
inequalities. They are equivalent to nonnegative adjacent log-concavity
with no internal zeros. In particular, no positivity assumption is silently
added in the passage to decreasing ratios.
-/

namespace VolumePolynomials.BinarySequences

def Criterion (d : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ i ≤ d, 0 ≤ a i) ∧
    ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < d → a (i - 1) * a (j + 1) ≤ a i * a j

def NoInternalZeros (d : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ d → 0 < a i → 0 < a k → 0 < a j

theorem Criterion.adjacent {d : ℕ} {a : ℕ → ℝ} (h : Criterion d a)
    {i : ℕ} (hi : 1 ≤ i) (hid : i < d) :
    a (i - 1) * a (i + 1) ≤ a i ^ 2 := by
  first
  | simpa only [pow_two] using h.2 i i hi le_rfl hid

/-- A zero to the left of a positive coefficient forces every earlier
coefficient to vanish. This uses the separated-index inequalities. -/
theorem Criterion.zero_propagates_left {d : ℕ} {a : ℕ → ℝ}
    (h : Criterion d a) {r : ℕ} (hrd : r ≤ d) (hr : 0 < a r) :
    ∀ i : ℕ, i < r → a i = 0 → ∀ l ≤ i, a l = 0 := by
  first
  | intro i
    induction i with
    | zero =>
        intro _ hi l hl
        have hl0 : l = 0 := by omega
        simpa only [hl0] using hi
    | succ i ih =>
        intro hir hi l hl
        by_cases heq : l = i + 1
        · simpa only [heq] using hi
        · have hpred : a i = 0 := by
            first
            | have hineq := h.2 (i + 1) (r - 1) (by omega) (by omega) (by omega)
              have hrid : r - 1 + 1 = r := by omega
              simp only [Nat.add_sub_cancel, hrid, hi, zero_mul] at hineq
              have hnonneg := h.1 i (by omega)
              have hle : a i ≤ 0 := nonpos_of_mul_nonpos_left hineq hr
              exact le_antisymm hle hnonneg
          exact ih (by omega) hpred l (by omega)

theorem Criterion.noInternalZeros {d : ℕ} {a : ℕ → ℝ} (h : Criterion d a) :
    NoInternalZeros d a := by
  first
  | intro i j k hij hjk hkd hi hk
    by_contra hj
    have hj0 : a j = 0 := le_antisymm (le_of_not_gt hj) (h.1 j (hjk.trans hkd))
    have hjlt : j < k := by
      first
      | apply lt_of_le_of_ne hjk
        intro heq
        subst j
        exact hk.ne' hj0
    have hi0 := h.zero_propagates_left hkd hk j hjlt hj0 i hij
    exact hi.ne' hi0

theorem adjacent_ratio_le {a : ℕ → ℝ} {i : ℕ}
    (ha : 0 < a i) (hb : 0 < a (i + 1))
    (hlog : a i * a (i + 2) ≤ a (i + 1) ^ 2) :
    a (i + 2) / a (i + 1) ≤ a (i + 1) / a i := by
  first
  | apply (div_le_div_iff₀ hb ha).mpr
    simpa only [pow_two, mul_comm] using hlog

/-- Adjacent log-concavity orders every pair of successive ratios inside a
positive interval. -/
theorem ratios_antitone_on_interval {a : ℕ → ℝ} {l r : ℕ}
    (hpos : ∀ i : ℕ, l ≤ i → i ≤ r → 0 < a i)
    (hlog : ∀ i : ℕ, l < i → i < r → a (i - 1) * a (i + 1) ≤ a i ^ 2) :
    ∀ i j : ℕ, l ≤ i → i ≤ j → j < r →
      a (j + 1) / a j ≤ a (i + 1) / a i := by
  first
  | intro i j hli hij hjr
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
        have hstep : a (j + 2) / a (j + 1) ≤ a (j + 1) / a j := by
          first
          | apply adjacent_ratio_le (hpos j (hli.trans hij) (by omega))
              (hpos (j + 1) (by omega) (by omega))
            simpa only [Nat.add_sub_cancel] using hlog (j + 1) (by omega) (by omega)
        exact hstep.trans (ih (by omega))

theorem criterion_iff {d : ℕ} {a : ℕ → ℝ} :
    Criterion d a ↔
      (∀ i ≤ d, 0 ≤ a i) ∧
      (∀ i : ℕ, 1 ≤ i → i < d → a (i - 1) * a (i + 1) ≤ a i ^ 2) ∧
      NoInternalZeros d a := by
  first
  | constructor
    · intro h
      exact ⟨h.1, fun _ hi hid => h.adjacent hi hid, h.noInternalZeros⟩
    · rintro ⟨hn, hlog, hnozero⟩
      refine ⟨hn, ?_⟩
      intro i j hi hij hjd
      by_cases hleft : a (i - 1) = 0
      · rw [hleft, zero_mul]
        exact mul_nonneg (hn i (by omega)) (hn j (by omega))
      by_cases hright : a (j + 1) = 0
      · rw [hright, mul_zero]
        exact mul_nonneg (hn i (by omega)) (hn j (by omega))
      have hleftpos : 0 < a (i - 1) :=
        lt_of_le_of_ne (hn (i - 1) (by omega)) (Ne.symm hleft)
      have hrightpos : 0 < a (j + 1) :=
        lt_of_le_of_ne (hn (j + 1) (by omega)) (Ne.symm hright)
      have hpos : ∀ k : ℕ, i - 1 ≤ k → k ≤ j + 1 → 0 < a k :=
        fun k hik hkj => hnozero (i - 1) k (j + 1) hik hkj (by omega) hleftpos hrightpos
      have hrat := ratios_antitone_on_interval hpos
        (fun k hik hkj => hlog k (by omega) (by omega))
        (i - 1) j le_rfl (by omega) (by omega)
      have hip : i - 1 + 1 = i := by omega
      rw [hip] at hrat
      have hx := (div_le_div_iff₀ (hpos j (by omega) (by omega)) hleftpos).mp hrat
      simpa only [mul_comm] using hx

end VolumePolynomials.BinarySequences
end -- closes the original EOF section from source line 11
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BinarySequences.lean -/

/- BEGIN SOURCE: VolumePolynomials/BinaryCoordinates.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! Exact equivalence between the full homogeneous coefficient vector and
the binomial normalization in Appendix A. Every degree-`d` monomial occurs
once; no coordinate is discarded. -/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials

def binaryIndex (d : ℕ) (i : Fin (d + 1)) : MultiIndex 2 d :=
  ⟨![⟨d - i.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, i], by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)⟩

def binaryIndexEquiv (d : ℕ) : Fin (d + 1) ≃ MultiIndex 2 d where
  toFun := binaryIndex d
  invFun a := a.1 1
  left_inv i := rfl
  right_inv a := by
    first
    | apply Subtype.ext
      funext j
      fin_cases j
      · apply Fin.ext
        have h := a.2
        simp only [Fin.sum_univ_two] at h
        change d - (a.1 1).val = (a.1 0).val
        omega
      · rfl

def binaryNormalizedSequence {d : ℕ} (c : Coefficients 2 d) (i : ℕ) : ℝ :=
  if hi : i ≤ d then c (binaryIndex d ⟨i, Nat.lt_succ_of_le hi⟩) / (d.choose i : ℝ) else 0

theorem binaryNormalizedSequence_apply {d : ℕ} (c : Coefficients 2 d) (i : Fin (d + 1)) :
    binaryNormalizedSequence c i.val = c (binaryIndex d i) / (d.choose i.val : ℝ) := by
  first
  | simp only [binaryNormalizedSequence, dif_pos (Nat.le_of_lt_succ i.isLt)]

theorem choose_mul_binaryNormalizedSequence {d : ℕ} (c : Coefficients 2 d)
    (i : Fin (d + 1)) :
    (d.choose i.val : ℝ) * binaryNormalizedSequence c i.val = c (binaryIndex d i) := by
  first
  | rw [binaryNormalizedSequence_apply]
    apply mul_div_cancel₀
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'

theorem evaluate_binary {d : ℕ} (c : Coefficients 2 d) (t : Fin 2 → ℝ) :
    evaluate c t = BinarySimplex.value d (binaryNormalizedSequence c) (t 0) (t 1) := by
  first
  | unfold evaluate BinarySimplex.value
    have heq := Fintype.sum_equiv (binaryIndexEquiv d)
      (fun i => c (binaryIndex d i) * ∏ j : Fin 2, t j ^ ((binaryIndex d i).1 j : ℕ))
      (fun a => c a * ∏ j : Fin 2, t j ^ (a.1 j : ℕ)) (fun _ => rfl)
    rw [← heq, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [← choose_mul_binaryNormalizedSequence c i]
    simp only [binaryIndex, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

theorem realizes_binary_iff {d : ℕ} (c : Coefficients 2 d) (K : Fin 2 → Body d) :
    Realizes K c ↔ BinarySimplex.Realizes d (binaryNormalizedSequence c) (K 0) (K 1) := by
  first
  | constructor
    · intro h t s ht hs
      have hw : ∀ i : Fin 2, 0 ≤ (![t, s] : Fin 2 → ℝ) i := by
        first
        | intro i
          fin_cases i <;> assumption
      have he := h ![t, s] hw
      rw [evaluate_binary] at he
      simpa only [volumeFunction, weightedSum, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] using he.symm
    · intro h t ht
      rw [evaluate_binary]
      simpa only [volumeFunction, weightedSum, Fin.sum_univ_two] using
        (h (t 0) (t 1) (ht 0) (ht 1)).symm

theorem binary_volumeLocus_iff {d : ℕ} (c : Coefficients 2 d) :
    c ∈ VolumeLocus 2 d ↔
      ∃ A B : Body d, BinarySimplex.Realizes d (binaryNormalizedSequence c) A B := by
  first
  | constructor
    · rintro ⟨K, hK⟩
      exact ⟨K 0, K 1, (realizes_binary_iff c K).mp hK⟩
    · rintro ⟨A, B, h⟩
      exact ⟨![A, B], (realizes_binary_iff c ![A, B]).mpr h⟩

end VolumePolynomials
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BinaryCoordinates.lean -/

/- BEGIN SOURCE: VolumePolynomials/BinaryMixedCoefficients.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Binomial coefficients and actual repeated mixed volumes

Minkowski multilinearity over the nonnegative reals expands the diagonal
volume into a sum over subsets. Permutation symmetry makes each summand
depend only on the subset cardinality, and counting the subsets supplies
the exact binomial coefficient. No normalization is postulated.
-/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.BinaryMixed

def firstPattern (d i : ℕ) (j : Fin d) : Bool := decide (j.val < i)

def patternSet {d : ℕ} (p : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter (fun j => p j = true)

def patternCount {d : ℕ} (p : Fin d → Bool) : ℕ := (patternSet p).card

def patternBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (A B : ConvexBody E) (p : Fin d → Bool) (j : Fin d) : ConvexBody E :=
  if p j = true then B else A

theorem patternCount_le {d : ℕ} (p : Fin d → Bool) : patternCount p ≤ d := by
  first
  | simpa only [patternCount, patternSet, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.filter_subset (fun j => p j = true) Finset.univ)

theorem patternCount_cons {d : ℕ} (b : Bool) (p : Fin d → Bool) :
    patternCount (Fin.cons b p) = (if b = true then 1 else 0) + patternCount p := by
  first
  | simp only [patternCount, patternSet, Finset.card_eq_sum_ones, Finset.sum_filter,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem patternCount_first {d i : ℕ} (hi : i ≤ d) : patternCount (firstPattern d i) = i := by
  first
  | have hset : patternSet (firstPattern d i) = Finset.univ.filter (fun j : Fin d => j.val < i) := by
      first
      | ext j
        simp [patternSet, firstPattern]
    unfold patternCount
    rw [hset]
    rcases lt_or_eq_of_le hi with hid | heq
    · have he : Finset.univ.filter (fun j : Fin d => j.val < i) = Finset.Iio (⟨i, hid⟩ : Fin d) := by
        first
        | ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
          rfl
      rw [he, Fin.card_Iio]
    · subst i
      have he : Finset.univ.filter (fun j : Fin d => j.val < d) = Finset.univ := by
        first
        | ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact j.isLt
      simp only [he, Finset.card_univ, Fintype.card_fin]

section Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

def coefficient (d : ℕ) (A B : ConvexBody E) (i : ℕ) : ℝ :=
  mixedVolume μ (patternBody A B (firstPattern d i))

theorem mixedVolume_pattern {d : ℕ} (A B : ConvexBody E) (p : Fin d → Bool) :
    mixedVolume μ (patternBody A B p) = coefficient μ d A B (patternCount p) := by
  first
  | classical
    let S := patternSet p
    let T := patternSet (firstPattern d (patternCount p))
    have hcard : S.card = T.card := (patternCount_first (patternCount_le p)).symm
    obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq S T hcard
    have hmem (j : Fin d) : e j ∈ T ↔ j ∈ S := by
      first
      | rw [← he]
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨k, hk, hkj⟩
          exact e.injective hkj ▸ hk
        · intro hj
          exact ⟨j, hj, rfl⟩
    have htuple : patternBody A B p =
        fun j => patternBody A B (firstPattern d (patternCount p)) (e j) := by
      first
      | funext j
        have hiff := hmem j
        simp only [S, T, patternSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
        simp only [patternBody, hiff]
    rw [htuple, mixedVolume_reindex]
    rfl

theorem mixedVolume_piecewise {d : ℕ} (A B : ConvexBody E) (S : Finset (Fin d)) :
    mixedVolume μ (S.piecewise (fun _ => B) (fun _ => A)) = coefficient μ d A B S.card := by
  first
  | let p : Fin d → Bool := fun j => decide (j ∈ S)
    have hc : patternCount p = S.card := by
      first
      | change (patternSet p).card = S.card
        apply congrArg Finset.card
        ext j
        simp [p, patternSet]
    have ht : S.piecewise (fun _ => B) (fun _ => A) = patternBody A B p := by
      first
      | funext j
        simp [Finset.piecewise, patternBody, p]
    rw [ht, mixedVolume_pattern, hc]

theorem mixedVolume_scaled_piecewise {d : ℕ} (A B : ConvexBody E)
    (S : Finset (Fin d)) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    mixedVolume μ (S.piecewise (fun _ => s • B) (fun _ => t • A)) =
      t ^ (d - S.card) * s ^ S.card * coefficient μ d A B S.card := by
  first
  | let r : Fin d → ℝ := fun j => if j ∈ S then s else t
    have hr : ∀ j, 0 ≤ r j := by intro j; dsimp [r]; split_ifs <;> assumption
    have htuple : S.piecewise (fun _ => s • B) (fun _ => t • A) =
        fun j => r j • S.piecewise (fun _ => B) (fun _ => A) j := by
      first
      | funext j
        by_cases hj : j ∈ S <;> simp [r, Finset.piecewise, hj]
    have hprod : ∏ j, r j = s ^ S.card * t ^ (d - S.card) := by
      first
      | dsimp only [r]
        rw [Finset.prod_ite]
        have hyes : Finset.univ.filter (fun j : Fin d => j ∈ S) = S := by ext j; simp
        have hno : Finset.univ.filter (fun j : Fin d => j ∉ S) = Sᶜ := by ext j; simp
        rw [hyes, hno, Finset.prod_const, Finset.prod_const, Finset.card_compl]
        simp only [Fintype.card_fin]
    rw [htuple, mixedVolume_independent_smul μ _ r hr, hprod, mixedVolume_piecewise]
    ring

theorem binary_volume_formula {d : ℕ} (hdim : finrank ℝ E = d)
    (A B : ConvexBody E) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    μ.real ((t • A + s • B : ConvexBody E) : Set E) =
      BinarySimplex.value d (coefficient μ d A B) t s := by
  first
  | rw [← mixedVolume_diagonal μ hdim]
    have hsum : (fun _ : Fin d => t • A + s • B) =
        (fun i => (fun _ : Fin d => s • B) i + (fun _ : Fin d => t • A) i) := by
      first
      | funext i
        exact add_comm _ _
    rw [hsum, mixedVolume_add_all]
    simp_rw [mixedVolume_scaled_piecewise μ A B _ ht hs]
    rw [← Finset.powerset_univ, Finset.sum_powerset]
    have hcardSum (i : ℕ) :
        (∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin d)),
          t ^ (d - S.card) * s ^ S.card * coefficient μ d A B S.card) =
        (d.choose i : ℝ) * (t ^ (d - i) * s ^ i * coefficient μ d A B i) := by
      simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (Finset.sum_powersetCard i (Finset.univ : Finset (Fin d))
          (fun j => t ^ (d - j) * s ^ j * coefficient μ d A B j))
    simp_rw [hcardSum]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold BinarySimplex.value
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem coefficient_nonnegative (d : ℕ) (A B : ConvexBody E) (i : ℕ) :
    0 ≤ coefficient μ d A B i := mixedVolume_nonnegative μ _

theorem continuous_coefficient (d i : ℕ) :
    Continuous (fun p : ConvexBody E × ConvexBody E => coefficient μ d p.1 p.2 i) := by
  first
  | apply (continuous_mixedVolume μ d).comp
    apply continuous_pi
    intro j
    dsimp only [patternBody]
    split_ifs <;> first | exact continuous_fst | exact continuous_snd

end Measure

theorem realizes_mixedCoefficients (d : ℕ) (A B : Body d) :
    BinarySimplex.Realizes d (coefficient volume d A B) A B := by
  first
  | intro t s ht hs
    exact binary_volume_formula volume (by simp [Space]) A B ht hs

theorem realizing_sequence_eq {d : ℕ} {a : ℕ → ℝ} {A B : Body d}
    (h : BinarySimplex.Realizes d a A B) :
    ∀ i ≤ d, a i = coefficient volume d A B i :=
  h.unique (realizes_mixedCoefficients d A B)

end VolumePolynomials.BinaryMixed
end -- closes the original EOF section from source line 13
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BinaryMixedCoefficients.lean -/

/- BEGIN SOURCE: VolumePolynomials/MixedVolumeOrder.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! Coordinatewise monotonicity and strict positivity from a common
contained body. All inequalities concern the previously defined, actual
dimension-matched mixed volume. -/

open Set MeasureTheory Module
open scoped BigOperators Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem mixedVolume_mono_update {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (i : Fin (n + 1))
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Function.update K i A) ≤ mixedVolume μ (Function.update K i B) := by
  first
  | letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim
    let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    let L : Fin n → ConvexBody E := fun j => K (e j.succ)
    have htuple (C : ConvexBody E) :
        (fun j => (Function.update K i C) (e j)) = Fin.cons C L := by
      first
      | funext j
        cases j using Fin.cases with
        | zero => simp [e]
        | succ j =>
            have hne : e j.succ ≠ i := by
              first
              | intro heq
                have he0 : e 0 = i := by simp [e]
                have hzero := e.injective (heq.trans he0.symm)
                exact Fin.succ_ne_zero j hzero
            simp only [Function.update_of_ne hne, Fin.cons_succ, L]
    rw [← mixedVolume_reindex μ (Function.update K i A) e,
      ← mixedVolume_reindex μ (Function.update K i B) e, htuple A, htuple B]
    exact mixedVolume_mono_first_all μ L hdim A B hAB

theorem mixedVolume_mono_all {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K L : Fin (n + 1) → ConvexBody E) (hKL : ∀ i, K i ≤ L i) :
    mixedVolume μ K ≤ mixedVolume μ L := by
  first
  | classical
    have haux (s : Finset (Fin (n + 1))) :
        mixedVolume μ K ≤ mixedVolume μ (s.piecewise L K) := by
      first
      | induction s using Finset.induction_on with
        | empty => simp only [Finset.piecewise_empty, le_refl]
        | @insert i s hi ih =>
            have hold : Function.update (s.piecewise L K) i (K i) = s.piecewise L K := by
              first
              | ext j
                by_cases hji : j = i
                · subst j
                  simp [Finset.piecewise, hi]
                · simp [hji]
            have hnew : Function.update (s.piecewise L K) i (L i) =
                (insert i s).piecewise L K := by
              first
              | ext j
                by_cases hji : j = i
                · subst j
                  simp [Finset.piecewise]
                · simp [Finset.piecewise, hji]
            have hm := mixedVolume_mono_update μ hdim (s.piecewise L K) i (K i) (L i) (hKL i)
            rw [hold, hnew] at hm
            exact ih.trans hm
    simpa only [Finset.piecewise_univ] using haux Finset.univ

theorem mixedVolume_ge_common_body {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (S : ConvexBody E)
    (p : Fin (n + 1) → E) (hcontain : ∀ i, translateBody (p i) S ≤ K i) :
    μ.real (S : Set E) ≤ mixedVolume μ K := by
  first
  | have h := mixedVolume_mono_all μ hdim (fun i => translateBody (p i) S) K hcontain
    rwa [mixedVolume_translate, mixedVolume_diagonal μ hdim] at h

theorem mixedVolume_pos_of_common_body {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (S : ConvexBody E)
    (hS : 0 < μ.real (S : Set E))
    (p : Fin (n + 1) → E) (hcontain : ∀ i, translateBody (p i) S ≤ K i) :
    0 < mixedVolume μ K :=
  hS.trans_le (mixedVolume_ge_common_body μ hdim K S p hcontain)

end VolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/MixedVolumeOrder.lean -/

/- BEGIN SOURCE: VolumePolynomials/PolyhedralBasis.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Choosing independent active constraints

At every extreme point of a finite halfspace system, including a nonsimple
one, some active constraints form an ambient coordinate system. This permits
all extreme points to be indexed by a fixed finite set of normal bases.
-/

noncomputable section
open Set Module
open scoped BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem basisIndex_card (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) :
    b.val.card = finrank ℝ E := by
  first
  | have he := (coordinates l b).toLinearEquiv.finrank_eq
    simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe] using he.symm

theorem exists_basisIndex_subset (l : ι → E →L[ℝ] ℝ) (s : Finset ι)
    (hs : Function.Injective (evaluation l s)) :
    ∃ b : BasisIndex l, b.val ⊆ s := by
  first
  | classical
    let v : s → Module.Dual ℝ E := fun i => (l i).toLinearMap
    have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
      apply Submodule.span_eq_top_of_ne_zero
      intro z hz
      by_contra! h
      apply hz
      apply hs
      funext i
      simpa only [v, evaluation_apply, map_zero, ContinuousLinearMap.coe_coe] using
        h (v i) ⟨i, rfl⟩
    obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ v
    letI : Finite κ := Finite.of_injective a ha
    letI : Fintype κ := Fintype.ofFinite κ
    let f : κ → ι := fun k => (a k).val
    have hf : Function.Injective f := Subtype.val_injective.comp ha
    let t : Finset ι := Finset.univ.image f
    have ht : t ⊆ s := by
      intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact (a k).property
    have hcard : t.card = finrank ℝ E := by
      let B : Basis κ ℝ (Module.Dual ℝ E) := Basis.mk hli (by rw [hsp, hspan])
      rw [show t.card = Fintype.card κ by
        simp only [t, Finset.card_image_of_injective _ hf, Finset.card_univ]]
      simpa only [Subspace.dual_finrank_eq] using (Module.finrank_eq_card_basis B).symm
    have hinj : Function.Injective (evaluation l t) := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℝ (x - y)).mp
      intro φ
      have hφ : φ ∈ Submodule.span ℝ (Set.range (v ∘ a)) := by
        rw [hsp, hspan]
        trivial
      induction hφ using Submodule.span_induction with
      | mem φ hφ =>
        obtain ⟨k, rfl⟩ := hφ
        have hk : f k ∈ t := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
        have he := congrFun hxy ⟨f k, hk⟩
        change l (f k) x = l (f k) y at he
        change l (f k) (x - y) = 0
        rw [map_sub, he, sub_self]
      | zero => rfl
      | add φ ψ _ _ hφ hψ => simp only [LinearMap.add_apply, hφ, hψ, add_zero]
      | smul r φ _ hφ => simp only [LinearMap.smul_apply, hφ, smul_zero]
    have hdim : finrank ℝ E = finrank ℝ (t → ℝ) := by
      simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe] using hcard.symm
    exact ⟨⟨t, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩,
      ht⟩

theorem extreme_eq_vertexMap_without_generic (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    {x : E} (hx : x ∈ (body l h).extremePoints ℝ) :
    ∃ b : BasisIndex l, vertexMap l b h = x := by
  first
  | obtain ⟨b, hb⟩ := exists_basisIndex_subset l (active l h x)
      (active_evaluation_injective l h hx)
    exact ⟨b, vertexMap_unique l b h (fun i hi => (mem_active l h x i).mp (hb hi))⟩

def feasibleBases (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) : Set (BasisIndex l) :=
  {b | vertexMap l b h ∈ body l h}

theorem extremePoints_eq_vertices (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    (body l h).extremePoints ℝ =
      (fun b : BasisIndex l => vertexMap l b h) '' feasibleBases l h := by
  first
  | ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := extreme_eq_vertexMap_without_generic l h hx
      refine ⟨b, ?_, hb⟩
      change vertexMap l b h ∈ body l h
      rw [hb]
      exact hx.1
    · rintro ⟨b, hb, rfl⟩
      exact vertexMap_mem_extremePoints l b h hb

theorem body_eq_convexHull_vertices (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hc : IsCompact (body l h)) :
    body l h = convexHull ℝ
      ((fun b : BasisIndex l => vertexMap l b h) '' feasibleBases l h) := by
  first
  | rw [body_eq_convexHull_extremePoints l h hc, extremePoints_eq_vertices]

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/PolyhedralBasis.lean -/

/- BEGIN SOURCE: VolumePolynomials/SimpleSupportChamber.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Open cones of simple support vectors

A chamber fixes the strict sign of every inactive constraint at every
coordinate vertex. Consequently its feasible vertices have the same active
bases. The resulting bodies add exactly by adding their height vectors, and
every vector of real heights is a positive multiple of a difference of two
support vectors in the chamber.
-/

noncomputable section
open Set Filter Module
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def slack (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ((LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) -
    (l i).toLinearMap.comp (vertexMap l b).toLinearMap).toContinuousLinearMap

@[simp] theorem slack_apply (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (i : ι) (h : ι → ℝ) : slack l b i h = h i - l i (vertexMap l b h) := rfl

theorem slack_eq_zero_of_mem (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    {i : ι} (hi : i ∈ b.val) (h : ι → ℝ) : slack l b i h = 0 := by
  first
  | rw [slack_apply, vertexMap_active l b h ⟨i, hi⟩, sub_self]

theorem slack_ne_zero_of_generic (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) (b : BasisIndex l) {i : ι} (hi : i ∉ b.val) :
    slack l b i h ≠ 0 := by
  first
  | intro hz
    rw [slack_apply] at hz
    have hvi : l i (vertexMap l b h) = h i := (sub_eq_zero.mp hz).symm
    have hs : Function.Surjective (evaluation l (insert i b.val)) := by
      first
      | apply hg
        apply Iff.mpr (mem_compatibleHeights l _ h)
        refine ⟨vertexMap l b h, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hvi
        · exact vertexMap_active l b h ⟨j, hj⟩
    obtain ⟨x, hx⟩ := hs (fun j => if j.val = i then 1 else 0)
    have hbx : coordinates l b x = 0 := by
      first
      | funext j
        have hj : j.val ≠ i := by rintro rfl; exact hi j.property
        have he := congrFun hx ⟨j, Finset.mem_insert_of_mem j.property⟩
        simpa only [evaluation_apply, coordinates_apply, if_neg hj, Pi.zero_apply] using he
    have hx0 : x = 0 := (coordinates l b).injective (by simpa using hbx)
    have he := congrFun hx ⟨i, Finset.mem_insert_self _ _⟩
    simp only [evaluation_apply, hx0, map_zero, if_pos rfl, ite_true, zero_ne_one] at he

def chamber (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ) : Set (ι → ℝ) :=
  {h | (∀ i, 0 < h i) ∧
    ∀ b : BasisIndex l, ∀ i ∉ b.val, 0 < slack l b i h₀ * slack l b i h}

theorem isOpen_chamber (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ) :
    IsOpen (chamber l h₀) := by
  first
  | change IsOpen ({h | ∀ i, 0 < h i} ∩
      {h | ∀ b : BasisIndex l, ∀ i, i ∉ b.val →
        0 < slack l b i h₀ * slack l b i h})
    apply IsOpen.inter
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    · simp only [Set.ofPred_forall]
      apply isOpen_iInter_of_finite
      intro b
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro hi
      have hc : Continuous (fun h : ι → ℝ => slack l b i h₀ * slack l b i h) := by
        first
        | fun_prop
      exact isOpen_lt continuous_const hc

theorem mem_chamber_self (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) (hpos : ∀ i, 0 < h i) : h ∈ chamber l h := by
  first
  | refine ⟨hpos, fun b i hi => ?_⟩
    exact mul_self_pos.mpr (slack_ne_zero_of_generic l h hg b hi)

theorem chamber_add (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    {h k : ι → ℝ} (hh : h ∈ chamber l h₀) (hk : k ∈ chamber l h₀) :
    h + k ∈ chamber l h₀ := by
  first
  | refine ⟨fun i => add_pos (hh.1 i) (hk.1 i), fun b i hi => ?_⟩
    rw [map_add, mul_add]
    exact add_pos (hh.2 b i hi) (hk.2 b i hi)

theorem chamber_smul (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    {h : ι → ℝ} (hh : h ∈ chamber l h₀) {r : ℝ} (hr : 0 < r) :
    r • h ∈ chamber l h₀ := by
  first
  | refine ⟨fun i => mul_pos hr (hh.1 i), fun b i hi => ?_⟩
    rw [map_smul, smul_eq_mul, mul_left_comm]
    exact mul_pos hr (hh.2 b i hi)

theorem feasibleBases_eq_of_mem_chamber (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) (hg : Generic l h₀) {h : ι → ℝ} (hh : h ∈ chamber l h₀) :
    feasibleBases l h = feasibleBases l h₀ := by
  first
  | ext b
    constructor
    · intro hb i
      by_cases hi : i ∈ b.val
      · exact (vertexMap_active l b h₀ ⟨i, hi⟩).le
      · have hp := hh.2 b i hi
        have hb' : 0 ≤ slack l b i h := by
          first
          | simpa only [slack_apply] using sub_nonneg.mpr (hb i)
        have hs : 0 ≤ slack l b i h₀ := (pos_of_mul_pos_left hp hb').le
        exact sub_nonneg.mp (by simpa only [slack_apply] using hs)
    · intro hb i
      by_cases hi : i ∈ b.val
      · exact (vertexMap_active l b h ⟨i, hi⟩).le
      · have hp := hh.2 b i hi
        have hb' : 0 ≤ slack l b i h₀ := by
          first
          | simpa only [slack_apply] using sub_nonneg.mpr (hb i)
        have hs : 0 ≤ slack l b i h := (pos_of_mul_pos_right hp hb').le
        exact sub_nonneg.mp (by simpa only [slack_apply] using hs)

theorem active_eq_basis_of_mem_chamber (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) {h : ι → ℝ} (hh : h ∈ chamber l h₀)
    (b : BasisIndex l) : active l h (vertexMap l b h) = b.val := by
  first
  | ext i
    rw [mem_active]
    constructor
    · intro he
      by_contra hi
      have hp := hh.2 b i hi
      simp only [slack_apply, he, sub_self, mul_zero, lt_self_iff_false] at hp
    · intro hi
      exact vertexMap_active l b h ⟨i, hi⟩

theorem simple_of_mem_chamber (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) {h : ι → ℝ} (hh : h ∈ chamber l h₀)
    {x : E} (hx : x ∈ (body l h).extremePoints ℝ) :
    Function.Bijective (evaluation l (active l h x)) := by
  first
  | obtain ⟨b, rfl⟩ := extreme_eq_vertexMap_without_generic l h hx
    rw [active_eq_basis_of_mem_chamber l h₀ hh b]
    exact b.property

theorem isCompact_body_of_positive_reference (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) (hpos : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : ι → ℝ) : IsCompact (body l h) := by
  first
  | let r : ℝ := 1 + ∑ i, |h i / h₀ i|
    have hr : 0 < r := by
      first
      | have hs : 0 ≤ ∑ i, |h i / h₀ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp [r]
        linarith
    have hbound : ∀ i, h i ≤ r * h₀ i := by
      first
      | intro i
        have hi : |h i / h₀ i| ≤ ∑ j, |h j / h₀ j| :=
          Finset.single_le_sum (s := Finset.univ) (f := fun j : ι => |h j / h₀ j|)
            (fun j _ => abs_nonneg (h j / h₀ j)) (Finset.mem_univ i)
        have hd : h i / h₀ i ≤ r := by
          have ha := le_abs_self (h i / h₀ i)
          dsimp [r]
          linarith
        exact (div_le_iff₀ (hpos i)).mp hd
    have hsub : body l h ⊆ (fun x : E => r • x) '' body l h₀ := by
      first
      | intro x hx
        refine ⟨r⁻¹ • x, ?_, by simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
        intro i
        rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]
        exact (div_le_iff₀ hr).mpr ((hx i).trans (hbound i) |>.trans_eq (mul_comm r (h₀ i)))
    exact (hc.image (continuous_const.smul continuous_id)).of_isClosed_subset
      (body_isClosed l h) hsub

theorem zero_mem_interior_body (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) : (0 : E) ∈ interior (body l h) := by
  first
  | let U : Set E := {x | ∀ i, l i x < h i}
    have hU : IsOpen U := by
      first
      | simp only [U, Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (l i).continuous continuous_const
    have h0 : (0 : E) ∈ U := by intro i; simpa only [map_zero] using hpos i
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hU.mem_nhds h0) (fun x hx i => (hx i).le))

theorem body_add_of_mem_chamber (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) (hg : Generic l h₀) (hpos : ∀ i, 0 < h₀ i)
    (hc : IsCompact (body l h₀)) {h k : ι → ℝ}
    (hh : h ∈ chamber l h₀) (hk : k ∈ chamber l h₀) :
    body l (h + k) = body l h + body l k := by
  first
  | apply Subset.antisymm
    · rw [body_eq_convexHull_vertices l (h + k)
        (isCompact_body_of_positive_reference l h₀ hpos hc _)]
      apply convexHull_min _ ((body_convex l h).add (body_convex l k))
      rintro x ⟨b, hb, rfl⟩
      have hb₀ : b ∈ feasibleBases l h₀ := by
        first
        | rwa [feasibleBases_eq_of_mem_chamber l h₀ hg (chamber_add l h₀ hh hk)] at hb
      have hbh : b ∈ feasibleBases l h := by
        first
        | rwa [feasibleBases_eq_of_mem_chamber l h₀ hg hh]
      have hbk : b ∈ feasibleBases l k := by
        first
        | rwa [feasibleBases_eq_of_mem_chamber l h₀ hg hk]
      change vertexMap l b (h + k) ∈ body l h + body l k
      rw [map_add]
      exact Set.add_mem_add hbh hbk
    · rintro x ⟨y, hy, z, hz, rfl⟩ i
      simpa only [map_add, Pi.add_apply] using add_le_add (hy i) (hz i)

theorem body_smul (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    body l (r • h) = r • body l h := by
  first
  | ext x
    constructor
    · intro hx
      refine ⟨r⁻¹ • x, ?_, by simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      intro i
      rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]
      exact (div_le_iff₀ hr).mpr (by simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using hx i)
    · rintro ⟨y, hy, rfl⟩ i
      simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using
        mul_le_mul_of_nonneg_left (hy i) hr.le

/-- Every real support direction is represented by two actual bodies in one
simple chamber. This is the precise unrestricted extension used in the
finite-dimensional Alexandrov--Fenchel operator. -/
theorem exists_chamber_difference (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    {h : ι → ℝ} (hh : h ∈ chamber l h₀) (x : ι → ℝ) :
    ∃ (a : ℝ) (k : ι → ℝ), 0 < a ∧ k ∈ chamber l h₀ ∧ x = a • (k - h) := by
  first
  | have ht : Tendsto (fun t : ℝ => h + t • x) (𝓝 0) (𝓝 h) := by
      first
      | have hc : Continuous (fun t : ℝ => h + t • x) := by fun_prop
        simpa only [zero_smul, add_zero] using
          hc.tendsto (0 : ℝ)
    have he := ht.eventually ((isOpen_chamber l h₀).mem_nhds hh)
    obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp he
    have heps : dist (ε / 2) 0 < ε := by
      first
      | rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        linarith
    refine ⟨(ε / 2)⁻¹, h + (ε / 2) • x, inv_pos.mpr (half_pos hε), hsmall heps, ?_⟩
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul]

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 21
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/SimpleSupportChamber.lean -/

/- BEGIN SOURCE: VolumePolynomials/PolyhedralRefinement.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Simple refinements of a fixed bounded halfspace system

The neighborhood used to choose a generic perturbation excludes every basis
that was infeasible in the original system. At a simple vertex, maximizing
linear functionals have nonnegative coefficients in the active normal basis.
This is proved by actual short feasible segments, without invoking an
unformalized normal-cone or linear-programming theorem.
-/

noncomputable section
open Set Filter Module Metric
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def toBody (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hpos : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : ι → ℝ) (hh : ∀ i, 0 < h i) : ConvexBody E where
  carrier := body l h
  convex' := body_convex l h
  isCompact' := isCompact_body_of_positive_reference l h₀ hpos hc h
  nonempty' := ⟨0, fun i => by simpa only [map_zero] using (hh i).le⟩

theorem toBody_isFiniteHull (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hpos : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : ι → ℝ) (hh : ∀ i, 0 < h i) :
    PolytopeGeometry.IsFiniteHull (toBody l h₀ hpos hc h hh : Set E) := by
  first
  | exact ⟨(body l h).extremePoints ℝ, finite_extremePoints l h,
      body_eq_convexHull_extremePoints l h
        (isCompact_body_of_positive_reference l h₀ hpos hc h)⟩

def refinementRegion (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ) : Set (ι → ℝ) :=
  {h | feasibleBases l h ⊆ feasibleBases l h₀}

theorem isClosed_feasibleBasis (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) :
    IsClosed {h | b ∈ feasibleBases l h} := by
  first
  | change IsClosed {h | ∀ i, l i (vertexMap l b h) ≤ h i}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_le ((l i).continuous.comp (vertexMap l b).continuous) (continuous_apply i)

theorem isOpen_refinementRegion (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ) :
    IsOpen (refinementRegion l h₀) := by
  first
  | classical
    have he : refinementRegion l h₀ = ⋂ b : BasisIndex l,
        if b ∈ feasibleBases l h₀ then Set.univ else {h | b ∈ feasibleBases l h}ᶜ := by
      ext h
      simp only [refinementRegion, mem_setOf_eq, Set.subset_def, mem_iInter]
      apply forall_congr'
      intro b
      by_cases hb : b ∈ feasibleBases l h₀ <;> simp [hb]
    rw [he]
    apply isOpen_iInter_of_finite
    intro b
    split_ifs
    · exact isOpen_univ
    · exact (isClosed_feasibleBasis l b).isOpen_compl

theorem isOpen_positiveHeights : IsOpen {h : ι → ℝ | ∀ i, 0 < h i} := by
  first
  | simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- A bounded system with positive heights has a generic positive refinement
whose every feasible normal basis was already feasible in the original body. -/
theorem exists_generic_refinement (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hpos : ∀ i, 0 < h₀ i) :
    ∃ h : ι → ℝ, Generic l h ∧ (∀ i, 0 < h i) ∧
      feasibleBases l h ⊆ feasibleBases l h₀ := by
  first
  | have ho : IsOpen ({h : ι → ℝ | ∀ i, 0 < h i} ∩ refinementRegion l h₀) :=
      isOpen_positiveHeights.inter (isOpen_refinementRegion l h₀)
    obtain ⟨h, hg, hh⟩ := (dense_generic l).exists_mem_open ho ⟨h₀, hpos, Set.Subset.rfl⟩
    exact ⟨h, hg, hh.1, hh.2⟩

def StrictFacets (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) : Prop :=
  ∀ i, ∃ x : E, l i x = h i ∧ ∀ j, j ≠ i → l j x < h j

theorem eventually_strictFacets (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hn : ∀ i, l i ≠ 0) (hs : StrictFacets l h₀) :
    ∀ᶠ h : ι → ℝ in 𝓝 h₀, StrictFacets l h := by
  first
  | choose v hv using fun i => LinearFrame.exists_unit_value (l i) (hn i)
    choose x hxi hxj using hs
    have he : ∀ᶠ h : ι → ℝ in 𝓝 h₀, ∀ i j, j ≠ i →
        l j (x i + (h i - h₀ i) • v i) < h j := by
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      by_cases hji : j = i
      · exact Filter.Eventually.of_forall fun _ hn => (hn hji).elim
      · have ht : ∀ᶠ h : ι → ℝ in 𝓝 h₀,
            l j (x i + (h i - h₀ i) • v i) < h j :=
          (isOpen_lt (by fun_prop) (continuous_apply j)).mem_nhds (by
            change l j (x i + (h₀ i - h₀ i) • v i) < h₀ j
            simpa only [sub_self, zero_smul, add_zero] using hxj i j hji)
        filter_upwards [ht] with h hh
        exact fun _ => hh
    filter_upwards [he] with h hh
    intro i
    refine ⟨x i + (h i - h₀ i) • v i, ?_, hh i⟩
    rw [map_add, map_smul, smul_eq_mul, hxi i, hv i, mul_one]
    ring

/-- Generic perturbation preserving every genuine facet, not merely the
bounded body. This supplies strictly positive facet measures in the operator. -/
theorem exists_generic_refinement_strictFacets (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) (hn : ∀ i, l i ≠ 0) (hpos : ∀ i, 0 < h₀ i)
    (hs : StrictFacets l h₀) :
    ∃ h : ι → ℝ, Generic l h ∧ (∀ i, 0 < h i) ∧
      feasibleBases l h ⊆ feasibleBases l h₀ ∧ StrictFacets l h := by
  first
  | have he : ∀ᶠ h : ι → ℝ in 𝓝 h₀,
        (∀ i, 0 < h i) ∧ feasibleBases l h ⊆ feasibleBases l h₀ ∧ StrictFacets l h := by
      filter_upwards [isOpen_positiveHeights.mem_nhds hpos,
        (isOpen_refinementRegion l h₀).mem_nhds (show h₀ ∈ refinementRegion l h₀ from Set.Subset.rfl),
        eventually_strictFacets l h₀ hn hs] with h hp hr hf
      exact ⟨hp, hr, hf⟩
    obtain ⟨U, hUsub, hUopen, hUmem⟩ := _root_.mem_nhds_iff.mp he
    obtain ⟨h, hg, hh⟩ := (dense_generic l).exists_mem_open hUopen ⟨h₀, hUmem⟩
    exact ⟨h, hg, hUsub hh⟩

def basisDirection (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) (j : b.val) : E :=
  (coordinates l b).symm (Pi.single j 1)

@[simp] theorem normal_basisDirection (l : ι → E →L[ℝ] ℝ)
    (b : BasisIndex l) (i j : b.val) :
    l i (basisDirection l b j) = if i = j then 1 else 0 := by
  first
  | change (coordinates l b ((coordinates l b).symm (Pi.single j 1))) i = _
    simp only [ContinuousLinearEquiv.apply_symm_apply, Pi.single_apply]

theorem sum_basisDirection (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) (x : E) :
    (∑ j : b.val, l j x • basisDirection l b j) = x := by
  first
  | apply (coordinates l b).injective
    ext i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, coordinates_apply,
      normal_basisDirection, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp

theorem functional_expansion (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (f : E →L[ℝ] ℝ) (x : E) :
    f x = ∑ j : b.val, f (basisDirection l b j) * l j x := by
  first
  | conv_lhs => rw [← sum_basisDirection l b x]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

theorem strict_inactive_of_generic (l : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (hg : Generic l h) (b : BasisIndex l)
    (hb : b ∈ feasibleBases l h) (i : ι) (hi : i ∉ b.val) :
    l i (vertexMap l b h) < h i := by
  first
  | have hz := slack_ne_zero_of_generic l h hg b hi
    rw [slack_apply] at hz
    have hs : 0 ≤ h i - l i (vertexMap l b h) := sub_nonneg.mpr (hb i)
    exact sub_pos.mp (lt_of_le_of_ne hs (Ne.symm hz))

theorem exists_negative_basis_step (l : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (b : BasisIndex l) (hb : b ∈ feasibleBases l h)
    (hstrict : ∀ i ∉ b.val, l i (vertexMap l b h) < h i) (j : b.val) :
    ∃ t : ℝ, 0 < t ∧ vertexMap l b h - t • basisDirection l b j ∈ body l h := by
  first
  | have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∉ b.val,
        l i (vertexMap l b h - t • basisDirection l b j) < h i := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases hi : i ∈ b.val
      · exact Filter.Eventually.of_forall fun _ hn => (hn hi).elim
      · have he : ∀ᶠ t : ℝ in 𝓝 0,
            l i (vertexMap l b h - t • basisDirection l b j) < h i :=
          (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
            change l i (vertexMap l b h - (0 : ℝ) • basisDirection l b j) < h i
            simpa only [zero_smul, sub_zero] using hstrict i hi)
        filter_upwards [he] with t ht
        exact fun _ => ht
    obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff.mp hnear
    have ht : dist (ε / 2) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    refine ⟨ε / 2, half_pos hε, fun i => ?_⟩
    by_cases hi : i ∈ b.val
    · rw [map_sub, map_smul, smul_eq_mul, vertexMap_active l b h ⟨i, hi⟩,
        normal_basisDirection l b ⟨i, hi⟩ j]
      split_ifs <;> nlinarith
    · exact (hs ht i hi).le

/-- The usual normal-cone statement at a simple vertex, with explicit
coefficients in the actual active normal basis. -/
theorem maximizing_coefficients_nonnegative (l : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (b : BasisIndex l) (hb : b ∈ feasibleBases l h)
    (hstrict : ∀ i ∉ b.val, l i (vertexMap l b h) < h i)
    (f : E →L[ℝ] ℝ) (hf : ∀ x ∈ body l h, f x ≤ f (vertexMap l b h)) :
    ∀ j : b.val, 0 ≤ f (basisDirection l b j) := by
  first
  | intro j
    obtain ⟨t, ht, hstep⟩ := exists_negative_basis_step l h b hb hstrict j
    have he := hf _ hstep
    rw [map_sub, map_smul, smul_eq_mul] at he
    nlinarith

theorem functional_le_vertex_of_normal_bounds (l : ι → E →L[ℝ] ℝ)
    (b : BasisIndex l) (f : E →L[ℝ] ℝ)
    (hf : ∀ j : b.val, 0 ≤ f (basisDirection l b j))
    (h : ι → ℝ) {x : E} (hx : ∀ j : b.val, l j x ≤ h j) :
    f x ≤ f (vertexMap l b h) := by
  first
  | rw [functional_expansion l b f x, functional_expansion l b f (vertexMap l b h)]
    apply Finset.sum_le_sum
    intro j _
    rw [vertexMap_active]
    exact mul_le_mul_of_nonneg_left (hx j) (hf j)

theorem exists_maximizing_basis (l : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (hc : IsCompact (body l h)) (hne : (body l h).Nonempty)
    (f : E →L[ℝ] ℝ) :
    ∃ b : BasisIndex l, b ∈ feasibleBases l h ∧
      ∀ x ∈ body l h, f x ≤ f (vertexMap l b h) := by
  first
  | have he : IsExposed ℝ (body l h) (f.toExposed (body l h)) :=
      ContinuousLinearMap.toExposed.isExposed
    have hface : (f.toExposed (body l h)).Nonempty :=
      PolytopeFaces.exposed_nonempty f hc hne
    obtain ⟨x, hx⟩ := (he.isCompact hc).extremePoints_nonempty hface
    have hxbody := he.isExtreme.extremePoints_subset_extremePoints hx
    obtain ⟨b, hb⟩ := extreme_eq_vertexMap_without_generic l h hxbody
    refine ⟨b, ?_, ?_⟩
    · change vertexMap l b h ∈ body l h
      rw [hb]
      exact hxbody.1
    · intro y hy
      rw [hb]
      exact hx.1.2 y hy

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 21
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/PolyhedralRefinement.lean -/

/- BEGIN SOURCE: VolumePolynomials/SimpleMinkowskiRefinement.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Minkowski sums with a common simple refinement

Every vertex of the perturbed total sum determines compatible supporting
vertices in each summand. Adding any positive multiple of the refinement to
each summand therefore produces exactly the same finite vertex/facet
incidence structure. This proves the common-refinement step directly from
support inequalities and finite convex hulls.
-/

noncomputable section
open Set Module
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem minkowski_eq_halfspaces_of_refinement
    (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hsimple : ∀ b ∈ feasibleBases l h, ∀ i ∉ b.val, l i (vertexMap l b h) < h i)
    (R Q : ConvexBody E) (hR : (R : Set E) = body l h) (g : ι → ℝ)
    (hbound : ∀ x ∈ Q, ∀ i, l i x ≤ g i)
    (hvertex : ∀ b ∈ feasibleBases l h, vertexMap l b g ∈ Q)
    {r : ℝ} (hr : 0 < r) :
    (↑(Q + r • R) : Set E) = body l (g + r • h) := by
  first
  | ext x
    constructor
    · change x ∈ (Q : Set E) + r • (R : Set E) → _
      rintro ⟨q, hq, y, ⟨p, hp, rfl⟩, rfl⟩ i
      rw [hR] at hp
      simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        add_le_add (hbound q hq i) (mul_le_mul_of_nonneg_left (hp i) hr.le)
    · intro hx
      apply (BodySupport.mem_iff_le_support (Q + r • R)).mpr
      intro f
      obtain ⟨b, hb, hbmax⟩ := exists_maximizing_basis l h
        (hR ▸ R.isCompact) (hR ▸ R.nonempty) f
      have hcoeff := maximizing_coefficients_nonnegative l h b hb
        (hsimple b hb) f hbmax
      have hle := functional_le_vertex_of_normal_bounds l b f hcoeff
        (g + r • h) (fun j => hx j)
      have hp : vertexMap l b g + r • vertexMap l b h ∈ Q + r • R := by
        exact Set.add_mem_add (hvertex b hb)
          (Set.smul_mem_smul_set (by rwa [hR]))
      have hmap : vertexMap l b (g + r • h) =
          vertexMap l b g + r • vertexMap l b h := by rw [map_add, map_smul]
      rw [hmap] at hle
      exact hle.trans (BodySupport.le_support (Q + r • R) f hp)

theorem minkowski_eq_convexHull_refinement_vertices
    (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hsimple : ∀ b ∈ feasibleBases l h, ∀ i ∉ b.val, l i (vertexMap l b h) < h i)
    (R Q : ConvexBody E) (hR : (R : Set E) = body l h) (g : ι → ℝ)
    (hbound : ∀ x ∈ Q, ∀ i, l i x ≤ g i)
    (hvertex : ∀ b ∈ feasibleBases l h, vertexMap l b g ∈ Q)
    {r : ℝ} (hr : 0 < r) :
    (↑(Q + r • R) : Set E) = convexHull ℝ
      ((fun b : BasisIndex l => vertexMap l b (g + r • h)) '' feasibleBases l h) := by
  first
  | let V : Set E :=
      (fun b : BasisIndex l => vertexMap l b (g + r • h)) '' feasibleBases l h
    have hVfin : V.Finite := (Set.toFinite _).image _
    have hVsub : V ⊆ (↑(Q + r • R) : Set E) := by
      rintro x ⟨b, hb, rfl⟩
      dsimp only
      rw [map_add, map_smul]
      exact Set.add_mem_add (hvertex b hb)
        (Set.smul_mem_smul_set (by rwa [hR]))
    apply Subset.antisymm
    · intro x hx
      by_contra hnot
      obtain ⟨f, a, hf, hfx⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ V) (hVfin.isClosed_convexHull ℝ) hnot
      obtain ⟨b, hb, hbmax⟩ := exists_maximizing_basis l h
        (hR ▸ R.isCompact) (hR ▸ R.nonempty) f
      have hcoeff := maximizing_coefficients_nonnegative l h b hb
        (hsimple b hb) f hbmax
      have hxb : x ∈ body l (g + r • h) := by
        rwa [← minkowski_eq_halfspaces_of_refinement l h hsimple R Q hR g hbound hvertex hr]
      have hle := functional_le_vertex_of_normal_bounds l b f hcoeff
        (g + r • h) (fun j => hxb j)
      have hv : vertexMap l b (g + r • h) ∈ convexHull ℝ V :=
        subset_convexHull ℝ V ⟨b, hb, rfl⟩
      exact (hfx.trans_le (hle.trans (hf _ hv).le)).false
    · exact convexHull_min hVsub (Q + r • R).convex

theorem refinement_vertex_strict_inactive
    (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hsimple : ∀ b ∈ feasibleBases l h, ∀ i ∉ b.val, l i (vertexMap l b h) < h i)
    (Q : ConvexBody E) (g : ι → ℝ)
    (hbound : ∀ x ∈ Q, ∀ i, l i x ≤ g i)
    (hvertex : ∀ b ∈ feasibleBases l h, vertexMap l b g ∈ Q)
    {r : ℝ} (hr : 0 < r) (b : BasisIndex l) (hb : b ∈ feasibleBases l h)
    (i : ι) (hi : i ∉ b.val) :
    l i (vertexMap l b (g + r • h)) < (g + r • h) i := by
  first
  | have hq := hbound _ (hvertex b hb) i
    have hp := hsimple b hb i hi
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_lt_add_of_le_of_lt hq (mul_lt_mul_of_pos_left hp hr)

theorem active_eq_basis_of_strict (l : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (b : BasisIndex l)
    (hs : ∀ i ∉ b.val, l i (vertexMap l b h) < h i) :
    active l h (vertexMap l b h) = b.val := by
  first
  | ext i
    rw [mem_active]
    constructor
    · intro hi
      by_contra hni
      exact (hs i hni).ne hi
    · intro hi
      exact vertexMap_active l b h ⟨i, hi⟩

theorem feasibleBases_minkowski_refinement
    (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hsimple : ∀ b ∈ feasibleBases l h, ∀ i ∉ b.val, l i (vertexMap l b h) < h i)
    (R Q : ConvexBody E) (hR : (R : Set E) = body l h) (g : ι → ℝ)
    (hbound : ∀ x ∈ Q, ∀ i, l i x ≤ g i)
    (hvertex : ∀ b ∈ feasibleBases l h, vertexMap l b g ∈ Q)
    {r : ℝ} (hr : 0 < r) :
    feasibleBases l (g + r • h) = feasibleBases l h := by
  first
  | ext b
    constructor
    · intro hb
      have he := vertexMap_mem_extremePoints l b (g + r • h) hb
      rw [← minkowski_eq_halfspaces_of_refinement l h hsimple R Q hR g hbound hvertex hr,
        minkowski_eq_convexHull_refinement_vertices l h hsimple R Q hR g hbound hvertex hr] at he
      obtain ⟨a, ha, hab⟩ := extremePoints_convexHull_subset he
      dsimp only at hab
      have hactive : active l (g + r • h) (vertexMap l a (g + r • h)) = a.val :=
        active_eq_basis_of_strict l _ a
          (refinement_vertex_strict_inactive l h hsimple Q g hbound hvertex hr a ha)
      have hsub : b.val ⊆ a.val := by
        intro i hi
        rw [← hactive, mem_active, hab]
        exact vertexMap_active l b _ ⟨i, hi⟩
      have hba : b.val = a.val := Finset.eq_of_subset_of_card_le hsub (by
        rw [basisIndex_card l b, basisIndex_card l a])
      simpa only [show b = a from Subtype.ext hba] using ha
    · intro hb i
      by_cases hi : i ∈ b.val
      · exact (vertexMap_active l b _ ⟨i, hi⟩).le
      · exact (refinement_vertex_strict_inactive l h hsimple Q g hbound hvertex hr b hb i hi).le

/-- A feasible coordinate vertex of the total sum determines a feasible
supporting vertex of each summand. No simplicity of the summands is assumed. -/
theorem summand_vertex_mem {κ : Type*} [Fintype κ]
    (K : κ → ConvexBody E) (l : ι → E →L[ℝ] ℝ)
    (hbody : (↑(∑ k, K k) : Set E) =
      body l (fun i => ∑ k, BodySupport.support (K k) (l i)))
    (b : BasisIndex l)
    (hb : b ∈ feasibleBases l (fun i => ∑ k, BodySupport.support (K k) (l i)))
    (k : κ) : vertexMap l b (fun i => BodySupport.support (K k) (l i)) ∈ K k := by
  first
  | have hx : vertexMap l b (fun i => ∑ k, BodySupport.support (K k) (l i)) ∈ ∑ k, K k := by
      change vertexMap l b (fun i => ∑ k, BodySupport.support (K k) (l i)) ∈
        (↑(∑ k, K k) : Set E)
      rwa [hbody]
    obtain ⟨p, hp, hsum⟩ := (mem_sum_body K _).mp hx
    have heq : ∀ i ∈ b.val, l i (p k) = BodySupport.support (K k) (l i) := by
      intro i hi
      have hs : (∑ j, l i (p j)) = ∑ j, BodySupport.support (K j) (l i) := by
        rw [← map_sum, hsum, vertexMap_active l b _ ⟨i, hi⟩]
      exact (Finset.sum_eq_sum_iff_of_le
        (fun j (_ : j ∈ Finset.univ) => BodySupport.le_support (K j) (l i) (hp j))).mp hs
          k (Finset.mem_univ k)
    rw [vertexMap_unique l b _ heq]
    exact hp k

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/SimpleMinkowskiRefinement.lean -/

/- BEGIN SOURCE: VolumePolynomials/CommonSimplePolytopes.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Constructing a common simple refinement

The data below are constructed from the finite convex hulls in the tuple.
Their generic reference body is a small perturbation of the support heights
of the total sum. Adding a positive multiple of this body to every summand
gives actual simple polytopes with identical feasible normal bases.
-/

noncomputable section
open Set Filter Module Metric
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {κ : Type*} [Fintype κ]

structure CommonRefinement (K : κ → ConvexBody E) where
  facets : PolytopeGeometry.FixedFacets (fun k => (K k : Set E))
  reference : ConvexBody E
  reference_finite : PolytopeGeometry.IsFiniteHull (reference : Set E)
  height : Fin facets.count → ℝ
  height_pos : ∀ i, 0 < height i
  generic : Generic facets.normal height
  strict_facets : StrictFacets facets.normal height
  reference_eq : (reference : Set E) = body facets.normal height
  refines : feasibleBases facets.normal height ⊆
    feasibleBases facets.normal (fun i => ∑ k, BodySupport.support (K k) (facets.normal i))

namespace CommonRefinement

variable {K : κ → ConvexBody E} (D : CommonRefinement K)

theorem reference_strict_inactive : ∀ b ∈ feasibleBases D.facets.normal D.height,
    ∀ i ∉ b.val, D.facets.normal i (vertexMap D.facets.normal b D.height) < D.height i :=
  strict_inactive_of_generic D.facets.normal D.height D.generic

def summandHeight (k : κ) (i : Fin D.facets.count) : ℝ :=
  BodySupport.support (K k) (D.facets.normal i)

theorem total_body_eq : (↑(∑ k, K k) : Set E) =
    body D.facets.normal (fun i => ∑ k, D.summandHeight k i) := by
  first
  | have he := D.facets.body_eq (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
    simpa only [one_smul, one_mul, ← coe_sum_body,
      summandHeight, BodySupport.support, OAI.Paper092.SupportGeometry.support, body] using he

theorem summand_vertex (k : κ) (b : BasisIndex D.facets.normal)
    (hb : b ∈ feasibleBases D.facets.normal D.height) :
    vertexMap D.facets.normal b (D.summandHeight k) ∈ K k :=
  summand_vertex_mem K D.facets.normal D.total_body_eq b (D.refines hb) k

def approximant (r : ℝ) (k : κ) : ConvexBody E := K k + r • D.reference

def approximantHeight (r : ℝ) (k : κ) : Fin D.facets.count → ℝ :=
  D.summandHeight k + r • D.height

theorem approximant_eq_halfspaces {r : ℝ} (hr : 0 < r) (k : κ) :
    (D.approximant r k : Set E) = body D.facets.normal (D.approximantHeight r k) :=
  minkowski_eq_halfspaces_of_refinement D.facets.normal D.height D.reference_strict_inactive
    D.reference (K k) D.reference_eq (D.summandHeight k)
    (fun x hx i => BodySupport.le_support (K k) (D.facets.normal i) hx)
    (D.summand_vertex k) hr

theorem approximant_feasibleBases {r : ℝ} (hr : 0 < r) (k : κ) :
    feasibleBases D.facets.normal (D.approximantHeight r k) =
      feasibleBases D.facets.normal D.height :=
  feasibleBases_minkowski_refinement D.facets.normal D.height D.reference_strict_inactive
    D.reference (K k) D.reference_eq (D.summandHeight k)
    (fun x hx i => BodySupport.le_support (K k) (D.facets.normal i) hx)
    (D.summand_vertex k) hr

theorem approximant_strict_inactive {r : ℝ} (hr : 0 < r) (k : κ)
    (b : BasisIndex D.facets.normal) (hb : b ∈ feasibleBases D.facets.normal D.height)
    (i : Fin D.facets.count) (hi : i ∉ b.val) :
    D.facets.normal i (vertexMap D.facets.normal b (D.approximantHeight r k)) <
      D.approximantHeight r k i :=
  refinement_vertex_strict_inactive D.facets.normal D.height D.reference_strict_inactive (K k)
    (D.summandHeight k)
    (fun x hx i => BodySupport.le_support (K k) (D.facets.normal i) hx)
    (D.summand_vertex k) hr b hb i hi

theorem approximant_is_simple {r : ℝ} (hr : 0 < r) (k : κ)
    {x : E} (hx : x ∈ (D.approximant r k : Set E).extremePoints ℝ) :
    Function.Bijective
      (evaluation D.facets.normal (active D.facets.normal (D.approximantHeight r k) x)) := by
  first
  | rw [D.approximant_eq_halfspaces hr k] at hx
    obtain ⟨b, rfl⟩ := extreme_eq_vertexMap_without_generic D.facets.normal _ hx
    have hb : b ∈ feasibleBases D.facets.normal D.height := by
      rw [← D.approximant_feasibleBases hr k]
      exact hx.1
    rw [active_eq_basis_of_strict D.facets.normal _ b (D.approximant_strict_inactive hr k b hb)]
    exact b.property

theorem approximant_strictFacets {r : ℝ} (hr : 0 < r) (k : κ) :
    StrictFacets D.facets.normal (D.approximantHeight r k) := by
  first
  | intro i
    obtain ⟨p, hpi, hpj⟩ := D.strict_facets i
    obtain ⟨q, hq, hqi⟩ := BodySupport.exists_support (K k) (D.facets.normal i)
    refine ⟨q + r • p, ?_, fun j hji => ?_⟩
    · simp only [approximantHeight, summandHeight, Pi.add_apply, Pi.smul_apply,
        map_add, map_smul, smul_eq_mul, hqi, hpi]
    · have hqj := BodySupport.le_support (K k) (D.facets.normal j) hq
      have hp := mul_lt_mul_of_pos_left (hpj j hji) hr
      simpa only [approximantHeight, summandHeight, Pi.add_apply, Pi.smul_apply,
        map_add, map_smul, smul_eq_mul] using add_lt_add_of_le_of_lt hqj hp

theorem approximantHeight_pos (h0 : ∀ k, (0 : E) ∈ K k)
    {r : ℝ} (hr : 0 < r) (k : κ) (i : Fin D.facets.count) :
    0 < D.approximantHeight r k i := by
  first
  | have hg : 0 ≤ D.summandHeight k i := by
      simpa only [summandHeight, map_zero] using
        BodySupport.le_support (K k) (D.facets.normal i) (h0 k)
    exact add_pos_of_nonneg_of_pos hg (mul_pos hr (D.height_pos i))

theorem approximant_zero_mem_interior (h0 : ∀ k, (0 : E) ∈ K k)
    {r : ℝ} (hr : 0 < r) (k : κ) :
    (0 : E) ∈ interior (D.approximant r k : Set E) := by
  first
  | rw [D.approximant_eq_halfspaces hr k]
    exact zero_mem_interior_body D.facets.normal _ (D.approximantHeight_pos h0 hr k)

theorem approximant_isFiniteHull
    (hK : ∀ k, PolytopeGeometry.IsFiniteHull (K k : Set E)) (r : ℝ) (k : κ) :
    PolytopeGeometry.IsFiniteHull (D.approximant r k : Set E) :=
  (hK k).add (D.reference_finite.smul r)

theorem continuous_approximant : Continuous (fun r : ℝ => D.approximant r) := by
  first
  | unfold approximant
    fun_prop

theorem tendsto_approximant_zero : Tendsto (fun r : ℝ => D.approximant r) (𝓝 0) (𝓝 K) := by
  first
  | have hzero : D.approximant 0 = K := by
      funext k
      change K k + (0 : ℝ) • D.reference = K k
      rw [body_zero_smul, add_zero]
    have h := D.continuous_approximant.tendsto 0
    rw [hzero] at h
    exact h

end CommonRefinement

/-- The common simple refinement is constructed for every finite-hull tuple
whose centered sum has interior. Individual summands may be lower dimensional. -/
theorem exists_commonRefinement (K : κ → ConvexBody E)
    (hK : ∀ k, PolytopeGeometry.IsFiniteHull (K k : Set E))
    (h0 : ∀ k, (0 : E) ∈ K k)
    (hint : (0 : E) ∈ interior (↑(∑ k, K k) : Set E)) :
    Nonempty (CommonRefinement K) := by
  first
  | have hintSet : (0 : E) ∈ interior (∑ k, (K k : Set E)) := by
      simpa only [coe_sum_body] using hint
    obtain ⟨D⟩ := PolytopeGeometry.exists_fixedFacets (fun k => (K k : Set E))
      hK (fun k => (K k).nonempty) ⟨0, hintSet⟩
    let hbase : Fin D.count → ℝ := fun i => ∑ k, BodySupport.support (K k) (D.normal i)
    have hbody : (↑(∑ k, K k) : Set E) = body D.normal hbase := by
      have he := D.body_eq (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
      simpa only [one_smul, one_mul, ← coe_sum_body, hbase,
        BodySupport.support, OAI.Paper092.SupportGeometry.support, body] using he
    have hbasepos : ∀ i, 0 < hbase i := by
      intro i
      have hp := D.height_one_pos (fun k => (K k).isCompact) h0
        (by simpa only [coe_sum_body] using hint) i
      simpa only [hbase, PolytopeGeometry.FixedFacets.heightCoefficient,
        BodySupport.support, OAI.Paper092.SupportGeometry.support] using hp
    have hbasecompact : IsCompact (body D.normal hbase) := hbody ▸ (∑ k, K k).isCompact
    have hstrict : StrictFacets D.normal hbase := by
      simpa only [StrictFacets, hbase, BodySupport.support,
        OAI.Paper092.SupportGeometry.support] using D.strict_face_point
    obtain ⟨h, hg, hpos, href, hsf⟩ := exists_generic_refinement_strictFacets
      D.normal hbase D.normal_ne_zero hbasepos hstrict
    exact ⟨{
      facets := D
      reference := toBody D.normal hbase hbasepos hbasecompact h hpos
      reference_finite := toBody_isFiniteHull D.normal hbase hbasepos hbasecompact h hpos
      height := h
      height_pos := hpos
      generic := hg
      strict_facets := hsf
      reference_eq := rfl
      refines := href
    }⟩

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/CommonSimplePolytopes.lean -/

/- BEGIN SOURCE: VolumePolynomials/OpenConeExtension.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Extending additive functionals from a nonempty open convex cone

Every vector is an actual difference of two cone elements. Additivity makes
the difference of functional values independent of the representation. The
construction extends linear and bilinear mixed-support functionals to all
real support vectors, including directions that are not support functions.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace VolumePolynomials.OpenConeExtension

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (C : ConvexCone ℝ V) (hopen : IsOpen (C : Set V)) (hne : (C : Set V).Nonempty)

include hopen in
theorem exists_pos_sub_mem {h : V} (hh : h ∈ C) (x : V) :
    ∃ ε : ℝ, 0 < ε ∧ h - ε • x ∈ C := by
  first
  | have ht : Tendsto (fun t : ℝ => h - t • x) (𝓝 0) (𝓝 h) := by
      first
      | have hc : Continuous (fun t : ℝ => h - t • x) := by fun_prop
        simpa only [zero_smul, sub_zero] using
          hc.tendsto (0 : ℝ)
    obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp
      (ht.eventually (hopen.mem_nhds hh))
    refine ⟨r / 2, half_pos hr, hs ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    linarith

include hopen in
theorem exists_pos_sub_all {κ : Type*} [Finite κ]
    (h : κ → V) (hh : ∀ i, h i ∈ C) (x : V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, h i - ε • x ∈ C := by
  first
  | have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, h i - t • x ∈ C := by
      first
      | apply Filter.eventually_all.mpr
        intro i
        have ht : Tendsto (fun t : ℝ => h i - t • x) (𝓝 0) (𝓝 (h i)) := by
          have hc : Continuous (fun t : ℝ => h i - t • x) := by fun_prop
          simpa only [zero_smul, sub_zero] using
            hc.tendsto (0 : ℝ)
        exact ht.eventually (hopen.mem_nhds (hh i))
    obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp he
    refine ⟨r / 2, half_pos hr, hs ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    linarith

include hopen hne in
theorem exists_difference (x : V) : ∃ a ∈ C, ∃ b ∈ C, a - b = x := by
  first
  | obtain ⟨p, hp⟩ := hne
    have ht : Tendsto (fun t : ℝ => p + t • x) (𝓝 0) (𝓝 p) := by
      first
      | have hc : Continuous (fun t : ℝ => p + t • x) := by fun_prop
        simpa only [zero_smul, add_zero] using
          hc.tendsto (0 : ℝ)
    obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (hopen.mem_nhds hp))
    have heps : dist (ε / 2) 0 < ε := by
      first
      | rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        linarith
    refine ⟨(ε / 2)⁻¹ • (p + (ε / 2) • x),
      C.smul_mem (inv_pos.mpr (half_pos hε)) (hsmall heps),
      (ε / 2)⁻¹ • p, C.smul_mem (inv_pos.mpr (half_pos hε)) hp, ?_⟩
    rw [smul_add, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (half_pos hε).ne', one_smul]

def positivePart (x : V) : V := Classical.choose (exists_difference C hopen hne x)

def negativePart (x : V) : V :=
  Classical.choose (Classical.choose_spec (exists_difference C hopen hne x)).2

theorem positivePart_mem (x : V) : positivePart C hopen hne x ∈ C :=
  (Classical.choose_spec (exists_difference C hopen hne x)).1

theorem negativePart_mem (x : V) : negativePart C hopen hne x ∈ C :=
  (Classical.choose_spec (Classical.choose_spec (exists_difference C hopen hne x)).2).1

theorem positivePart_sub_negativePart (x : V) :
    positivePart C hopen hne x - negativePart C hopen hne x = x :=
  (Classical.choose_spec (Classical.choose_spec (exists_difference C hopen hne x)).2).2

/-- This operation is defined for every function. Its linearity in the
function is unconditional; linearity in the vector will use cone additivity. -/
def extension (f : V → ℝ) (x : V) : ℝ :=
  f (positivePart C hopen hne x) - f (negativePart C hopen hne x)

theorem extension_add_function (f g : V → ℝ) (x : V) :
    extension C hopen hne (fun y => f y + g y) x =
      extension C hopen hne f x + extension C hopen hne g x := by
  first
  | unfold extension
    ring

theorem extension_smul_function (r : ℝ) (f : V → ℝ) (x : V) :
    extension C hopen hne (fun y => r * f y) x = r * extension C hopen hne f x := by
  first
  | unfold extension
    ring

theorem extension_congr {f g : V → ℝ} (hfg : ∀ x ∈ C, f x = g x) (x : V) :
    extension C hopen hne f x = extension C hopen hne g x := by
  first
  | rw [extension, extension, hfg _ (positivePart_mem C hopen hne x),
      hfg _ (negativePart_mem C hopen hne x)]

def AdditiveOn (f : V → ℝ) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, f (a + b) = f a + f b

def PositiveHomogeneousOn (f : V → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x ∈ C, f (r • x) = r * f x

theorem extension_sub (f : V → ℝ) (hf : AdditiveOn C f)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
    extension C hopen hne f (a - b) = f a - f b := by
  first
  | let p := positivePart C hopen hne (a - b)
    let q := negativePart C hopen hne (a - b)
    have hp : p ∈ C := positivePart_mem C hopen hne _
    have hq : q ∈ C := negativePart_mem C hopen hne _
    have he : p - q = a - b := positivePart_sub_negativePart C hopen hne _
    have hadd : p + b = a + q := by
      first
      | have := sub_eq_sub_iff_add_eq_add.mp he
        simpa only [add_comm, add_left_comm, add_assoc] using this
    have hval := congrArg f hadd
    rw [hf p hp b hb, hf a ha q hq] at hval
    change f p - f q = f a - f b
    linarith

theorem extension_eq (f : V → ℝ) (hf : AdditiveOn C f) {x : V} (hx : x ∈ C) :
    extension C hopen hne f x = f x := by
  first
  | let p : V := Classical.choose hne
    have hp : p ∈ C := Classical.choose_spec hne
    have he := extension_sub C hopen hne f hf (C.add_mem hx hp) hp
    rw [add_sub_cancel_right, hf x hx p hp] at he
    simpa only [add_sub_cancel_right] using he

theorem extension_zero (f : V → ℝ) (hf : AdditiveOn C f) :
    extension C hopen hne f 0 = 0 := by
  first
  | let p : V := Classical.choose hne
    have hp : p ∈ C := Classical.choose_spec hne
    simpa only [sub_self] using extension_sub C hopen hne f hf hp hp

theorem extension_add (f : V → ℝ) (hf : AdditiveOn C f) (x y : V) :
    extension C hopen hne f (x + y) =
      extension C hopen hne f x + extension C hopen hne f y := by
  first
  | obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
    obtain ⟨c, hc, d, hd, rfl⟩ := exists_difference C hopen hne y
    rw [extension_sub C hopen hne f hf ha hb, extension_sub C hopen hne f hf hc hd,
      show (a - b) + (c - d) = (a + c) - (b + d) by abel,
      extension_sub C hopen hne f hf (C.add_mem ha hc) (C.add_mem hb hd),
      hf a ha c hc, hf b hb d hd]
    ring

theorem extension_neg (f : V → ℝ) (hf : AdditiveOn C f) (x : V) :
    extension C hopen hne f (-x) = -extension C hopen hne f x := by
  first
  | have he := extension_add C hopen hne f hf x (-x)
    rw [add_neg_cancel, extension_zero C hopen hne f hf] at he
    linarith

theorem extension_smul (f : V → ℝ) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) (r : ℝ) (x : V) :
    extension C hopen hne f (r • x) = r * extension C hopen hne f x := by
  first
  | rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hpos : 0 < -r := neg_pos.mpr hr
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
      rw [show r • (a - b) = (-r) • b - (-r) • a by
        rw [neg_smul, neg_smul, neg_sub_neg, smul_sub],
        extension_sub C hopen hne f hf (C.smul_mem hpos hb) (C.smul_mem hpos ha),
        hh (-r) hpos b hb, hh (-r) hpos a ha,
        extension_sub C hopen hne f hf ha hb]
      ring
    · rw [zero_smul, extension_zero C hopen hne f hf, zero_mul]
    · obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
      rw [smul_sub, extension_sub C hopen hne f hf (C.smul_mem hr ha) (C.smul_mem hr hb),
        hh r hr a ha, hh r hr b hb, extension_sub C hopen hne f hf ha hb]
      ring

def linearExtension (f : V → ℝ) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) : V →ₗ[ℝ] ℝ where
  toFun := extension C hopen hne f
  map_add' := extension_add C hopen hne f hf
  map_smul' := extension_smul C hopen hne f hf hh

theorem linearExtension_eq (f : V → ℝ) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) {x : V} (hx : x ∈ C) :
    linearExtension C hopen hne f hf hh x = f x := extension_eq C hopen hne f hf hx

include hopen hne in
theorem linearMap_ext_of_eq_on_cone {F G : V →ₗ[ℝ] ℝ}
    (hFG : ∀ x ∈ C, F x = G x) : F = G := by
  first
  | ext x
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
    rw [map_sub, map_sub, hFG a ha, hFG b hb]

/-- The two-variable extension is the actual four-term polarization of pairs
of cone elements. -/
def bilinearExtensionValue (f : V → V → ℝ) (x y : V) : ℝ :=
  extension C hopen hne (fun a => extension C hopen hne (f a) y) x

theorem bilinearExtensionValue_add_function (f g : V → V → ℝ) (x y : V) :
    bilinearExtensionValue C hopen hne (fun a b => f a b + g a b) x y =
      bilinearExtensionValue C hopen hne f x y + bilinearExtensionValue C hopen hne g x y := by
  first
  | simp only [bilinearExtensionValue, extension_add_function]

theorem bilinearExtensionValue_smul_function (r : ℝ) (f : V → V → ℝ) (x y : V) :
    bilinearExtensionValue C hopen hne (fun a b => r * f a b) x y =
      r * bilinearExtensionValue C hopen hne f x y := by
  first
  | simp only [bilinearExtensionValue, extension_smul_function]

include hopen in
theorem bilinear_reference_inequality_of_cone
    (B : LinearMap.BilinForm ℝ V) (hsym : ∀ x y, B x y = B y x)
    {h : V} (hh : h ∈ C)
    (hineq : ∀ y ∈ C, B y y * B h h ≤ B y h ^ 2) (x : V) :
    B x x * B h h ≤ B x h ^ 2 := by
  first
  | obtain ⟨ε, hε, hy⟩ := exists_pos_sub_mem C hopen hh (-x)
    rw [smul_neg, sub_neg_eq_add] at hy
    have hi := hineq _ hy
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hsym h x] at hi
    have he : ε ^ 2 * (B x x * B h h - B x h ^ 2) ≤ 0 := by nlinarith
    have he' : ε ^ 2 * (B x x * B h h - B x h ^ 2) ≤ ε ^ 2 * 0 := by
      simpa only [mul_zero] using he
    exact sub_nonpos.mp (Iff.mp (mul_le_mul_iff_right₀ (sq_pos_of_pos hε)) he')

theorem bilinearExtensionValue_symmetric (f : V → V → ℝ)
    (hs : ∀ x ∈ C, ∀ y ∈ C, f x y = f y x) (x y : V) :
    bilinearExtensionValue C hopen hne f x y = bilinearExtensionValue C hopen hne f y x := by
  first
  | unfold bilinearExtensionValue extension
    dsimp only
    rw [hs _ (positivePart_mem C hopen hne x) _ (positivePart_mem C hopen hne y),
      hs _ (positivePart_mem C hopen hne x) _ (negativePart_mem C hopen hne y),
      hs _ (negativePart_mem C hopen hne x) _ (positivePart_mem C hopen hne y),
      hs _ (negativePart_mem C hopen hne x) _ (negativePart_mem C hopen hne y)]
    ring

theorem bilinearExtensionValue_eq (f : V → V → ℝ)
    (ha : ∀ y ∈ C, AdditiveOn C (fun x => f x y))
    (hb : ∀ x ∈ C, AdditiveOn C (f x))
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    bilinearExtensionValue C hopen hne f x y = f x y := by
  first
  | unfold bilinearExtensionValue
    have he : extension C hopen hne (fun a => extension C hopen hne (f a) y) x =
        extension C hopen hne (fun a => f a y) x :=
      extension_congr C hopen hne (fun a ha => extension_eq C hopen hne (f a) (hb a ha) hy) x
    rw [he, extension_eq C hopen hne _ (ha y hy) hx]

def bilinearExtension (f : V → V → ℝ)
    (ha : ∀ y ∈ C, AdditiveOn C (fun x => f x y))
    (hha : ∀ y ∈ C, PositiveHomogeneousOn C (fun x => f x y))
    (hb : ∀ x ∈ C, AdditiveOn C (f x))
    (hhb : ∀ x ∈ C, PositiveHomogeneousOn C (f x)) : LinearMap.BilinForm ℝ V := by
  first
  | let F := bilinearExtensionValue C hopen hne f
    have hleftadd (x z y : V) : F (x + z) y = F x y + F z y := by
      first
      | apply extension_add C hopen hne
        intro a ha' b hb'
        apply Eq.trans (extension_congr C hopen hne
          (fun u hu => ha u hu a ha' b hb') y)
        exact extension_add_function C hopen hne (f a) (f b) y
    have hleftsmul (r : ℝ) (x y : V) : F (r • x) y = r * F x y := by
      first
      | apply extension_smul C hopen hne
        · intro a ha' b hb'
          exact Eq.trans (extension_congr C hopen hne (fun u hu => ha u hu a ha' b hb') y)
            (extension_add_function C hopen hne (f a) (f b) y)
        · intro t ht a ha'
          exact Eq.trans (extension_congr C hopen hne (fun u hu => hha u hu t ht a ha') y)
            (extension_smul_function C hopen hne t (f a) y)
    have hrightadd (x y z : V) : F x (y + z) = F x y + F x z := by
      first
      | exact Eq.trans (extension_congr C hopen hne
          (fun a ha' => extension_add C hopen hne (f a) (hb a ha') y z) x)
            (extension_add_function C hopen hne _ _ x)
    have hrightsmul (r : ℝ) (x y : V) : F x (r • y) = r * F x y := by
      first
      | exact Eq.trans (extension_congr C hopen hne
          (fun a ha' => extension_smul C hopen hne (f a) (hb a ha') (hhb a ha') r y) x)
            (extension_smul_function C hopen hne r _ x)
    exact {
      toFun := fun x => {
        toFun := F x
        map_add' := hrightadd x
        map_smul' := fun r y => hrightsmul r x y
      }
      map_add' := fun x y => LinearMap.ext (hleftadd x y)
      map_smul' := fun r x => LinearMap.ext (hleftsmul r x)
    }

end VolumePolynomials.OpenConeExtension
end -- closes the original EOF section from source line 24
end -- closes the original EOF section from source line 12
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/OpenConeExtension.lean -/

/- BEGIN SOURCE: VolumePolynomials/SupportTypeCone.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# The full open cone of a simple support type

The cone remembers exactly the feasible active bases. Its definition imposes
strict inequalities only at feasible vertices, so it does not subdivide the
type by irrelevant intersections of exterior hyperplanes. It contains all
positive common-refinement approximants and is closed under addition and
positive scaling.
-/

noncomputable section
open Set Module
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def typeRegion (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l)) : Set (ι → ℝ) :=
  {h | (∀ i, 0 < h i) ∧
    (∀ b ∈ F, ∀ i ∉ b.val, l i (vertexMap l b h) < h i) ∧
    feasibleBases l h ⊆ F}

theorem typeRegion_feasibleBases (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l))
    {h : ι → ℝ} (hh : h ∈ typeRegion l F) : feasibleBases l h = F := by
  first
  | apply Subset.antisymm hh.2.2
    intro b hb i
    by_cases hi : i ∈ b.val
    · exact (vertexMap_active l b h ⟨i, hi⟩).le
    · exact (hh.2.1 b hb i hi).le

theorem typeRegion_strict (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l))
    {h : ι → ℝ} (hh : h ∈ typeRegion l F) :
    ∀ b ∈ feasibleBases l h, ∀ i ∉ b.val, l i (vertexMap l b h) < h i := by
  first
  | rw [typeRegion_feasibleBases l F hh]
    exact hh.2.1

theorem isOpen_typeRegion (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l)) :
    IsOpen (typeRegion l F) := by
  first
  | classical
    have he : typeRegion l F = {h | ∀ i, 0 < h i} ∩
        (⋂ b : BasisIndex l, if b ∈ F then
          ⋂ i : ι, if i ∈ b.val then Set.univ
          else {h | l i (vertexMap l b h) < h i}
        else {h | b ∈ feasibleBases l h}ᶜ) := by
      ext h
      simp only [typeRegion, mem_ofPred_eq, mem_inter_iff, mem_iInter, Set.subset_def]
      constructor
      · rintro ⟨hp, hs, hf⟩
        refine ⟨hp, fun b => ?_⟩
        by_cases hb : b ∈ F
        · simp only [hb, ite_true, mem_iInter]
          intro i
          by_cases hi : i ∈ b.val
          · simp only [hi, ite_true, mem_univ]
          · simpa only [hi, ite_false, mem_ofPred_eq] using hs b hb i hi
        · simpa only [hb, ite_false, mem_compl_iff, mem_ofPred_eq] using mt (hf b) hb
      · rintro ⟨hp, hs⟩
        refine ⟨hp, ?_, ?_⟩
        · intro b hb i hi
          have hb' := hs b
          simp only [hb, ite_true, mem_iInter] at hb'
          simpa only [hi, ite_false, mem_ofPred_eq] using hb' i
        · intro b hb
          by_contra hnot
          have hn := hs b
          simpa only [hnot, ite_false, mem_compl_iff, mem_ofPred_eq, hb, not_true_eq_false] using hn
    rw [he]
    apply isOpen_positiveHeights.inter
    apply isOpen_iInter_of_finite
    intro b
    split_ifs
    · apply isOpen_iInter_of_finite
      intro i
      split_ifs
      · exact isOpen_univ
      · exact isOpen_lt ((l i).continuous.comp (vertexMap l b).continuous) (continuous_apply i)
    · exact (isClosed_feasibleBasis l b).isOpen_compl

theorem mem_typeRegion_self (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) (hp : ∀ i, 0 < h i) :
    h ∈ typeRegion l (feasibleBases l h) :=
  ⟨hp, strict_inactive_of_generic l h hg, Set.Subset.rfl⟩

theorem feasibleBases_smul (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    {r : ℝ} (hr : 0 < r) : feasibleBases l (r • h) = feasibleBases l h := by
  first
  | ext b
    change (∀ i, l i (vertexMap l b (r • h)) ≤ (r • h) i) ↔
      (∀ i, l i (vertexMap l b h) ≤ h i)
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul, mul_le_mul_iff_of_pos_left hr]

theorem typeRegion_smul (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l))
    {h : ι → ℝ} (hh : h ∈ typeRegion l F) {r : ℝ} (hr : 0 < r) :
    r • h ∈ typeRegion l F := by
  first
  | refine ⟨fun i => mul_pos hr (hh.1 i), ?_, ?_⟩
    · intro b hb i hi
      simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using
        mul_lt_mul_of_pos_left (hh.2.1 b hb i hi) hr
    · rw [feasibleBases_smul l h hr]
      exact hh.2.2

theorem typeRegion_add (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l))
    (h₀ : ι → ℝ) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h k : ι → ℝ} (hh : h ∈ typeRegion l F) (hk : k ∈ typeRegion l F) :
    h + k ∈ typeRegion l F := by
  first
  | let Q := toBody l h₀ hp hc h hh.1
    let R := toBody l h₀ hp hc k hk.1
    have hvertex : ∀ b ∈ feasibleBases l k, vertexMap l b h ∈ Q := by
      intro b hb
      have hbh : b ∈ feasibleBases l h := by
        rw [typeRegion_feasibleBases l F hh, ← typeRegion_feasibleBases l F hk]
        exact hb
      exact hbh
    have hsimple := typeRegion_strict l F hk
    refine ⟨fun i => add_pos (hh.1 i) (hk.1 i), ?_, ?_⟩
    · intro b hb i hi
      have hbk : b ∈ feasibleBases l k := by rw [typeRegion_feasibleBases l F hk]; exact hb
      simpa only [one_smul] using refinement_vertex_strict_inactive l k hsimple Q h
        (fun x hx i => hx i) hvertex zero_lt_one b hbk i hi
    · have he := feasibleBases_minkowski_refinement l k hsimple R Q rfl h
        (fun x hx i => hx i) hvertex zero_lt_one
      simpa only [one_smul, typeRegion_feasibleBases l F hk] using he.subset

theorem body_add_of_typeRegion (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l))
    (h₀ : ι → ℝ) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h k : ι → ℝ} (hh : h ∈ typeRegion l F) (hk : k ∈ typeRegion l F) :
    body l (h + k) = body l h + body l k := by
  first
  | let Q := toBody l h₀ hp hc h hh.1
    let R := toBody l h₀ hp hc k hk.1
    have hvertex : ∀ b ∈ feasibleBases l k, vertexMap l b h ∈ Q := by
      intro b hb
      rw [typeRegion_feasibleBases l F hk] at hb
      have hbh : b ∈ feasibleBases l h := by rw [typeRegion_feasibleBases l F hh]; exact hb
      exact hbh
    have he := minkowski_eq_halfspaces_of_refinement l k (typeRegion_strict l F hk)
      R Q rfl h (fun x hx i => hx i) hvertex zero_lt_one
    have hQ : (Q : Set E) = body l h := rfl
    have hR : (R : Set E) = body l k := rfl
    simpa only [one_smul, ConvexBody.coe_add, hQ, hR] using he.symm

def typeCone (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀)) : ConvexCone ℝ (ι → ℝ) where
  carrier := typeRegion l (feasibleBases l h₀)
  smul_mem' := by
    intro r hr h hh
    exact typeRegion_smul l _ hh hr
  add_mem' := by
    intro h hh k hk
    exact typeRegion_add l _ h₀ hp hc hh hk

theorem typeCone_isOpen (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀)) :
    IsOpen (typeCone l h₀ hp hc : Set (ι → ℝ)) := isOpen_typeRegion l _

theorem typeCone_nonempty (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀)) :
    (typeCone l h₀ hp hc : Set (ι → ℝ)).Nonempty :=
  ⟨h₀, mem_typeRegion_self l h₀ hg hp⟩

def coneBody (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : typeCone l h₀ hp hc) : ConvexBody E := toBody l h₀ hp hc h.val h.property.1

theorem coneBody_add (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h k : typeCone l h₀ hp hc) :
    coneBody l h₀ hp hc ⟨h.val + k.val, (typeCone l h₀ hp hc).add_mem h.property k.property⟩ =
      coneBody l h₀ hp hc h + coneBody l h₀ hp hc k := by
  first
  | apply ConvexBody.ext
    exact body_add_of_typeRegion l _ h₀ hp hc h.property k.property

theorem coneBody_smul (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : typeCone l h₀ hp hc) {r : ℝ} (hr : 0 < r) :
    coneBody l h₀ hp hc ⟨r • h.val, (typeCone l h₀ hp hc).smul_mem hr h.property⟩ =
      r • coneBody l h₀ hp hc h := by
  first
  | apply ConvexBody.ext
    exact body_smul l h.val hr

namespace CommonRefinement

variable {κ : Type*} [Fintype κ] {K : κ → ConvexBody E} (D : CommonRefinement K)

def supportCone : ConvexCone ℝ (Fin D.facets.count → ℝ) :=
  typeCone D.facets.normal D.height D.height_pos (D.reference_eq ▸ D.reference.isCompact)

theorem supportCone_isOpen : IsOpen (D.supportCone : Set (Fin D.facets.count → ℝ)) :=
  typeCone_isOpen _ _ _ _

theorem supportCone_nonempty : (D.supportCone : Set (Fin D.facets.count → ℝ)).Nonempty :=
  typeCone_nonempty _ _ D.generic _ _

theorem approximantHeight_mem_supportCone (h0 : ∀ k, (0 : E) ∈ K k)
    {r : ℝ} (hr : 0 < r) (k : κ) : D.approximantHeight r k ∈ D.supportCone :=
  ⟨D.approximantHeight_pos h0 hr k, D.approximant_strict_inactive hr k,
    (D.approximant_feasibleBases hr k).subset⟩

end CommonRefinement
end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/SupportTypeCone.lean -/

/- BEGIN SOURCE: VolumePolynomials/MixedSupportForm.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# The actual mixed-volume form on all support vectors

On the open cone of a fixed simple support type, support addition is actual
Minkowski addition. The proved mixed-volume laws therefore extend uniquely to
an ordinary symmetric bilinear form on every real height vector. Its matrix
is defined by evaluation on the ordinary coordinate basis. No geometric
inequality or sign condition is part of this construction.
-/

noncomputable section
open Set MeasureTheory Module LinearMap Matrix
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- A harmless total extension of the genuine support-body map. Every use in
the bilinear extension evaluates this map at an element of the support cone. -/
def bodyAtHeight (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : ι → ℝ) : ConvexBody E :=
  if hh : h ∈ typeCone l h₀ hp hc then coneBody l h₀ hp hc ⟨h, hh⟩ else 0

theorem bodyAtHeight_eq (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h : ι → ℝ} (hh : h ∈ typeCone l h₀ hp hc) :
    bodyAtHeight l h₀ hp hc h = coneBody l h₀ hp hc ⟨h, hh⟩ := by
  first
  | simp only [bodyAtHeight, dif_pos hh]

theorem coe_bodyAtHeight (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h : ι → ℝ} (hh : h ∈ typeCone l h₀ hp hc) :
    (bodyAtHeight l h₀ hp hc h : Set E) = body l h := by
  first
  | rw [bodyAtHeight_eq l h₀ hp hc hh]
    rfl

theorem bodyAtHeight_add (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h k : ι → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (hk : k ∈ typeCone l h₀ hp hc) :
    bodyAtHeight l h₀ hp hc (h + k) =
      bodyAtHeight l h₀ hp hc h + bodyAtHeight l h₀ hp hc k := by
  first
  | rw [bodyAtHeight_eq l h₀ hp hc ((typeCone l h₀ hp hc).add_mem hh hk),
      bodyAtHeight_eq l h₀ hp hc hh, bodyAtHeight_eq l h₀ hp hc hk]
    exact coneBody_add l h₀ hp hc ⟨h, hh⟩ ⟨k, hk⟩

theorem bodyAtHeight_smul (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h : ι → ℝ} (hh : h ∈ typeCone l h₀ hp hc) {r : ℝ} (hr : 0 < r) :
    bodyAtHeight l h₀ hp hc (r • h) = r • bodyAtHeight l h₀ hp hc h := by
  first
  | rw [bodyAtHeight_eq l h₀ hp hc ((typeCone l h₀ hp hc).smul_mem hr hh),
      bodyAtHeight_eq l h₀ hp hc hh]
    exact coneBody_smul l h₀ hp hc ⟨h, hh⟩ hr

variable [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem mixedVolume_cons_cons_swap {d : ℕ} (A B : ConvexBody E)
    (K : Fin d → ConvexBody E) :
    mixedVolume μ (Fin.cons A (Fin.cons B K)) =
      mixedVolume μ (Fin.cons B (Fin.cons A K)) := by
  first
  | have he := mixedVolume_reindex μ (Fin.cons A (Fin.cons B K))
      (Equiv.swap (0 : Fin (d + 2)) 1)
    change mixedVolume μ ((Matrix.vecCons A (Matrix.vecCons B K)) ∘
      Equiv.swap 0 1) = _ at he
    rw [Matrix.cons_cons_comp_swap_zero_one] at he
    exact he.symm

theorem mixedVolume_cons_add {d : ℕ} (A B : ConvexBody E)
    (K : Fin d → ConvexBody E) :
    mixedVolume μ (Fin.cons (A + B) K) =
      mixedVolume μ (Fin.cons A K) + mixedVolume μ (Fin.cons B K) := by
  first
  | simpa only [Fin.update_cons_zero] using
      mixedVolume_add μ (Fin.cons A K) 0 A B

theorem mixedVolume_cons_smul {d : ℕ} (A : ConvexBody E)
    (K : Fin d → ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    mixedVolume μ (Fin.cons (r • A) K) = r * mixedVolume μ (Fin.cons A K) := by
  first
  | simpa only [Fin.update_cons_zero] using
      mixedVolume_smul μ (Fin.cons A K) 0 A hr

def mixedSupportValue (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x y : ι → ℝ) : ℝ :=
  mixedVolume μ (Fin.cons (bodyAtHeight l h₀ hp hc x)
    (Fin.cons (bodyAtHeight l h₀ hp hc y) K))

theorem mixedSupportValue_symmetric (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x y : ι → ℝ) :
    mixedSupportValue μ l h₀ hp hc K x y = mixedSupportValue μ l h₀ hp hc K y x :=
  mixedVolume_cons_cons_swap μ _ _ K

theorem mixedSupportValue_additive_left (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (y : ι → ℝ) :
    OpenConeExtension.AdditiveOn (typeCone l h₀ hp hc)
      (fun x => mixedSupportValue μ l h₀ hp hc K x y) := by
  first
  | intro a ha b hb
    unfold mixedSupportValue
    dsimp only
    rw [bodyAtHeight_add l h₀ hp hc ha hb, mixedVolume_cons_add]

theorem mixedSupportValue_homogeneous_left (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (y : ι → ℝ) :
    OpenConeExtension.PositiveHomogeneousOn (typeCone l h₀ hp hc)
      (fun x => mixedSupportValue μ l h₀ hp hc K x y) := by
  first
  | intro r hr x hx
    unfold mixedSupportValue
    dsimp only
    rw [bodyAtHeight_smul l h₀ hp hc hx hr, mixedVolume_cons_smul μ _ _ hr.le]

theorem mixedSupportValue_additive_right (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x : ι → ℝ) :
    OpenConeExtension.AdditiveOn (typeCone l h₀ hp hc)
      (mixedSupportValue μ l h₀ hp hc K x) := by
  first
  | intro a ha b hb
    simpa only [mixedSupportValue_symmetric μ l h₀ hp hc K x] using
      mixedSupportValue_additive_left μ l h₀ hp hc K x a ha b hb

theorem mixedSupportValue_homogeneous_right (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x : ι → ℝ) :
    OpenConeExtension.PositiveHomogeneousOn (typeCone l h₀ hp hc)
      (mixedSupportValue μ l h₀ hp hc K x) := by
  first
  | intro r hr y hy
    simpa only [mixedSupportValue_symmetric μ l h₀ hp hc K x] using
      mixedSupportValue_homogeneous_left μ l h₀ hp hc K x r hr y hy

/-- The full symmetric bilinear form, defined from the actual mixed volumes
of genuine compact convex bodies through their open support cone. -/
def mixedSupportForm (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  OpenConeExtension.bilinearExtension (typeCone l h₀ hp hc)
    (typeCone_isOpen l h₀ hp hc) (typeCone_nonempty l h₀ hg hp hc)
    (mixedSupportValue μ l h₀ hp hc K)
    (fun y _ => mixedSupportValue_additive_left μ l h₀ hp hc K y)
    (fun y _ => mixedSupportValue_homogeneous_left μ l h₀ hp hc K y)
    (fun x _ => mixedSupportValue_additive_right μ l h₀ hp hc K x)
    (fun x _ => mixedSupportValue_homogeneous_right μ l h₀ hp hc K x)

theorem mixedSupportForm_eq_value (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) {x y : ι → ℝ}
    (hx : x ∈ typeCone l h₀ hp hc) (hy : y ∈ typeCone l h₀ hp hc) :
    mixedSupportForm μ l h₀ hg hp hc K x y = mixedSupportValue μ l h₀ hp hc K x y :=
  OpenConeExtension.bilinearExtensionValue_eq _ _ _ _
    (fun z _ => mixedSupportValue_additive_left μ l h₀ hp hc K z)
    (fun z _ => mixedSupportValue_additive_right μ l h₀ hp hc K z) hx hy

theorem mixedSupportForm_eq (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) {x y : ι → ℝ}
    (hx : x ∈ typeCone l h₀ hp hc) (hy : y ∈ typeCone l h₀ hp hc) :
    mixedSupportForm μ l h₀ hg hp hc K x y =
      mixedVolume μ (Fin.cons (coneBody l h₀ hp hc ⟨x, hx⟩)
        (Fin.cons (coneBody l h₀ hp hc ⟨y, hy⟩) K)) := by
  first
  | change OpenConeExtension.bilinearExtensionValue _ _ _ _ x y = _
    rw [OpenConeExtension.bilinearExtensionValue_eq _ _ _ _
      (fun z _ => mixedSupportValue_additive_left μ l h₀ hp hc K z)
      (fun z _ => mixedSupportValue_additive_right μ l h₀ hp hc K z) hx hy]
    simp only [mixedSupportValue, bodyAtHeight_eq l h₀ hp hc hx,
      bodyAtHeight_eq l h₀ hp hc hy]

theorem mixedSupportForm_symmetric (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x y : ι → ℝ) :
    mixedSupportForm μ l h₀ hg hp hc K x y =
      mixedSupportForm μ l h₀ hg hp hc K y x :=
  OpenConeExtension.bilinearExtensionValue_symmetric _ _ _ _
    (fun x _ y _ => mixedSupportValue_symmetric μ l h₀ hp hc K x y) x y

def mixedSupportMatrix (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) : Matrix ι ι ℝ :=
  fun i j => mixedSupportForm μ l h₀ hg hp hc K (Pi.single i 1) (Pi.single j 1)

theorem mixedSupportMatrix_symmetric (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) :
    ∀ i j, mixedSupportMatrix μ l h₀ hg hp hc K i j =
      mixedSupportMatrix μ l h₀ hg hp hc K j i :=
  fun i j => mixedSupportForm_symmetric μ l h₀ hg hp hc K _ _

theorem mixedSupportForm_eq_dotProduct (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x y : ι → ℝ) :
    mixedSupportForm μ l h₀ hg hp hc K x y =
      x ⬝ᵥ (mixedSupportMatrix μ l h₀ hg hp hc K *ᵥ y) := by
  first
  | let B := mixedSupportForm μ l h₀ hg hp hc K
    change B x y = _
    calc
      B x y = B (∑ i, x i • Pi.single i 1) (∑ j, y j • Pi.single j 1) := by
        rw [← pi_eq_sum_univ' x, ← pi_eq_sum_univ' y]
      _ = ∑ i, x i * ∑ j, y j * B (Pi.single i 1) (Pi.single j 1) := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = x ⬝ᵥ (mixedSupportMatrix μ l h₀ hg hp hc K *ᵥ y) := by
        simp only [dotProduct, mulVec, mixedSupportMatrix]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 22
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/MixedSupportForm.lean -/

/- BEGIN SOURCE: VolumePolynomials/SupportConeFacets.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Actual facets throughout the open support cone

Every defining height is the attained support value throughout the type cone.
Strict relative-interior facet points persist as a consequence of openness:
lower all the other heights by a small common amount. The fixed-kernel facet
bodies are therefore literal slices in a fixed hyperplane, and increasing a
different height gives actual set inclusion of these lower-dimensional bodies.
-/

noncomputable section
open Set Module Filter
open scoped Pointwise Topology BigOperators

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_feasibleBasis_containing (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (i : ι) :
    ∃ b : BasisIndex l, b ∈ feasibleBases l h₀ ∧ i ∈ b.val := by
  first
  | have hn : (body l h₀).Nonempty := ⟨0, fun i => by
      simpa only [map_zero] using (hp i).le⟩
    obtain ⟨b, hb, hmax⟩ := exists_maximizing_basis l h₀ hc hn (l i)
    obtain ⟨x, hxi, hxj⟩ := hf i
    have hx : x ∈ body l h₀ := by
      intro j
      by_cases hj : j = i
      · subst j
        exact hxi.le
      · exact (hxj j hj).le
    refine ⟨b, hb, ?_⟩
    by_contra hi
    have hstrict := strict_inactive_of_generic l h₀ hg b hb i hi
    have hbound := hmax x hx
    rw [hxi] at hbound
    exact (not_lt_of_ge hbound) hstrict

theorem bodyAtHeight_support (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) {h : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) (i : ι) :
    SupportGeometry.support (bodyAtHeight l h₀ hp hc h : Set E) (l i) = h i := by
  first
  | obtain ⟨b, hb, hi⟩ := exists_feasibleBasis_containing l h₀ hg hp hc hf i
    have hbh : b ∈ feasibleBases l h := by
      rw [typeRegion_feasibleBases l _ hh]
      exact hb
    apply le_antisymm
    · apply SupportGeometry.support_le (bodyAtHeight l h₀ hp hc h).nonempty
      intro x hx
      rw [coe_bodyAtHeight l h₀ hp hc hh] at hx
      exact hx i
    · have hm : vertexMap l b h ∈ bodyAtHeight l h₀ hp hc h := by
        change vertexMap l b h ∈ (bodyAtHeight l h₀ hp hc h : Set E)
        rw [coe_bodyAtHeight l h₀ hp hc hh]
        exact hbh
      simpa only [vertexMap_active l b h ⟨i, hi⟩] using
        SupportGeometry.le_support (bodyAtHeight l h₀ hp hc h).isCompact (l i) hm

theorem typeCone_strictFacets (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) {h : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) : StrictFacets l h := by
  first
  | intro i
    let q : ι → ℝ := fun j => if j = i then 0 else 1
    obtain ⟨ε, hε, hh'⟩ := OpenConeExtension.exists_pos_sub_mem
      (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc) hh q
    obtain ⟨b, hb, hi⟩ := exists_feasibleBasis_containing l h₀ hg hp hc hf i
    have hbh : b ∈ feasibleBases l (h - ε • q) := by
      rw [typeRegion_feasibleBases l _ hh']
      exact hb
    refine ⟨vertexMap l b (h - ε • q), ?_, ?_⟩
    · rw [vertexMap_active l b _ ⟨i, hi⟩]
      simp only [Pi.sub_apply, Pi.smul_apply, q, if_pos rfl, ite_true, smul_zero, sub_zero]
    · intro j hji
      have hj := hbh j
      simp only [Pi.sub_apply, Pi.smul_apply, q, if_neg hji, smul_eq_mul, mul_one] at hj
      linarith

theorem kernelBody_bodyAtHeight_mem_iff (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) {h : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) (i : ι) (v : E) (hv : l i v = 1)
    (z : LinearMap.ker (l i).toLinearMap) :
    z ∈ kernelBody (bodyAtHeight l h₀ hp hc h) (l i) v hv ↔
      h i • v + (z : E) ∈ body l h := by
  first
  | change z ∈ LinearFrame.kernelPart (l i) v hv ''
      (l i).toExposed (bodyAtHeight l h₀ hp hc h : Set E) ↔ _
    rw [exposed_eq_support_level (bodyAtHeight l h₀ hp hc h).isCompact
      (bodyAtHeight l h₀ hp hc h).nonempty,
      bodyAtHeight_support l h₀ hg hp hc hf hh i,
      coe_bodyAtHeight l h₀ hp hc hh]
    constructor
    · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
      change h i • v + (x - l i x • v) ∈ body l h
      rw [hxi]
      rw [show h i • v + (x - h i • v) = x by abel]
      exact hx
    · intro hz
      refine ⟨h i • v + (z : E), ⟨hz, ?_⟩, ?_⟩
      · simp only [map_add, map_smul, smul_eq_mul, hv, mul_one,
          show l i (z : E) = 0 from z.property, add_zero]
      · apply Subtype.ext
        change h i • v + (z : E) - l i (h i • v + (z : E)) • v = (z : E)
        simp only [map_add, map_smul, smul_eq_mul, hv, mul_one,
          show l i (z : E) = 0 from z.property, add_zero]
        abel

/-- Raising any constraints while keeping the selected facet height fixed
enlarges its body in the same kernel coordinates. -/
theorem kernelBody_bodyAtHeight_mono (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) {h k : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) (hk : k ∈ typeCone l h₀ hp hc)
    (hmono : ∀ j, h j ≤ k j) (i : ι) (hi : h i = k i)
    (v : E) (hv : l i v = 1) :
    kernelBody (bodyAtHeight l h₀ hp hc h) (l i) v hv ≤
      kernelBody (bodyAtHeight l h₀ hp hc k) (l i) v hv := by
  first
  | intro z hz
    rw [kernelBody_bodyAtHeight_mem_iff l h₀ hg hp hc hf hh i v hv] at hz
    rw [kernelBody_bodyAtHeight_mem_iff l h₀ hg hp hc hf hk i v hv, ← hi]
    exact fun j => (hz j).trans (hmono j)

theorem kernelBody_add (K L : ConvexBody E) (l : E →L[ℝ] ℝ)
    (v : E) (hv : l v = 1) :
    kernelBody (K + L) l v hv = kernelBody K l v hv + kernelBody L l v hv := by
  first
  | apply ConvexBody.ext
    change LinearFrame.kernelPart l v hv '' l.toExposed ((K : Set E) + (L : Set E)) = _
    rw [PolytopeFaces.exposed_add, Set.image_add (LinearFrame.kernelPart l v hv)]
    rfl

theorem kernelBody_smul (K : ConvexBody E) (l : E →L[ℝ] ℝ)
    (v : E) (hv : l v = 1) {r : ℝ} (hr : 0 < r) :
    kernelBody (r • K) l v hv = r • kernelBody K l v hv := by
  first
  | apply ConvexBody.ext
    change LinearFrame.kernelPart l v hv '' l.toExposed (r • (K : Set E)) = _
    rw [PolytopeFaces.exposed_smul l _ hr,
      Set.image_smul_comm (LinearFrame.kernelPart l v hv) r _
        (fun x => (LinearFrame.kernelPart l v hv).map_smul r x)]
    rfl

/-- The selected facet has nonempty interior in its own kernel, in every
ambient dimension. This is proved by the actual strict slice inequalities. -/
theorem kernelBody_bodyAtHeight_interior_nonempty
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) {h : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) (i : ι) (v : E) (hv : l i v = 1) :
    (interior (kernelBody (bodyAtHeight l h₀ hp hc h) (l i) v hv :
      Set (LinearMap.ker (l i).toLinearMap))).Nonempty := by
  first
  | obtain ⟨x, hxi, hxj⟩ := typeCone_strictFacets l h₀ hg hp hc hf hh i
    let U : Set (LinearMap.ker (l i).toLinearMap) :=
      {z | ∀ j, j ≠ i → l j (h i • v + (z : E)) < h j}
    have hopen : IsOpen U := by
      simp only [U, Set.setOf_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_lt ((l j).continuous.comp (continuous_const.add continuous_subtype_val))
          continuous_const
    have hsub : U ⊆ (kernelBody (bodyAtHeight l h₀ hp hc h) (l i) v hv :
        Set (LinearMap.ker (l i).toLinearMap)) := by
      intro z hz
      change z ∈ kernelBody (bodyAtHeight l h₀ hp hc h) (l i) v hv
      rw [kernelBody_bodyAtHeight_mem_iff l h₀ hg hp hc hf hh i v hv]
      intro j
      by_cases hji : j = i
      · subst j
        simp only [map_add, map_smul, smul_eq_mul, hv, mul_one,
          show l i (z : E) = 0 from z.property, add_zero, le_refl]
      · exact (hz j hji).le
    have hpoint : h i • v + ((LinearFrame.kernelPart (l i) v hv x :
        LinearMap.ker (l i).toLinearMap) : E) = x := by
      rw [LinearFrame.kernelPart_coe, hxi]
      abel
    refine ⟨LinearFrame.kernelPart (l i) v hv x, ?_⟩
    apply (hopen.subset_interior_iff.mpr hsub)
    intro j hji
    rw [hpoint]
    exact hxj j hji

theorem typeCone_sum_mem {κ : Type*} [Fintype κ] [Nonempty κ]
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : κ → ι → ℝ) (hh : ∀ j, h j ∈ typeCone l h₀ hp hc) :
    (∑ j, h j) ∈ typeCone l h₀ hp hc :=
  Finset.sum_induction_nonempty h (fun x => x ∈ typeCone l h₀ hp hc)
    (fun _ _ ha hb => (typeCone l h₀ hp hc).add_mem ha hb)
    Finset.univ_nonempty (fun j _ => hh j)

theorem bodyAtHeight_sum {κ : Type*} [Fintype κ] [Nonempty κ]
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : κ → ι → ℝ) (hh : ∀ j, h j ∈ typeCone l h₀ hp hc) :
    bodyAtHeight l h₀ hp hc (∑ j, h j) = ∑ j, bodyAtHeight l h₀ hp hc (h j) := by
  first
  | have he := Finset.sum_induction_nonempty
      (fun j => (h j, bodyAtHeight l h₀ hp hc (h j)))
      (fun p : (ι → ℝ) × ConvexBody E =>
        p.1 ∈ typeCone l h₀ hp hc ∧ bodyAtHeight l h₀ hp hc p.1 = p.2)
      (fun a b ha hb => ⟨(typeCone l h₀ hp hc).add_mem ha.1 hb.1,
        (bodyAtHeight_add l h₀ hp hc ha.1 hb.1).trans (congrArg₂ (· + ·) ha.2 hb.2)⟩)
      (Finset.univ_nonempty : (Finset.univ : Finset κ).Nonempty)
      (fun j _ => ⟨hh j, rfl⟩)
    rw [← prod_mk_sum] at he
    exact he.2

theorem bodyAtHeight_weighted_sum {κ : Type*} [Fintype κ] [Nonempty κ]
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : κ → ι → ℝ) (hh : ∀ j, h j ∈ typeCone l h₀ hp hc)
    (t : κ → ℝ) (ht : ∀ j, 0 < t j) :
    bodyAtHeight l h₀ hp hc (∑ j, t j • h j) =
      ∑ j, t j • bodyAtHeight l h₀ hp hc (h j) := by
  first
  | rw [bodyAtHeight_sum l h₀ hp hc _
      (fun j => (typeCone l h₀ hp hc).smul_mem (ht j) (hh j))]
    exact Finset.sum_congr rfl (fun j _ => bodyAtHeight_smul l h₀ hp hc (hh j) (ht j))

/-- The same, originally constructed normals form a genuine `FixedFacets`
family for every finite nonempty tuple from the type cone. This exposes the
already proved first-variation identity without choosing a new facet system. -/
def fixedFacetsOfCone {m : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (h : κ → Fin m → ℝ) (hh : ∀ j, h j ∈ typeCone l h₀ hp hc) :
    FixedFacets (fun j => (bodyAtHeight l h₀ hp hc (h j) : Set E)) where
  count := m
  normal := l
  normal_ne_zero := hn
  positive_ray_injective := hray
  body_eq t ht := by
    first
    | have hsupport (j : κ) (i : Fin m) :
          SupportGeometry.support (bodyAtHeight l h₀ hp hc (h j) : Set E) (l i) = h j i :=
        bodyAtHeight_support l h₀ hg hp hc hf (hh j) i
      simp only [hsupport]
      have hs := typeCone_sum_mem l h₀ hp hc (fun j => t j • h j)
        (fun j => (typeCone l h₀ hp hc).smul_mem (ht j) (hh j))
      have he := congrArg (fun K : ConvexBody E => (K : Set E))
        (bodyAtHeight_weighted_sum l h₀ hp hc h hh t ht)
      rw [coe_bodyAtHeight l h₀ hp hc hs, coe_sum_body] at he
      simpa only [ConvexBody.coe_smul, body, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] using he.symm
  strict_face_point := by
    first
    | have hsupport (j : κ) (i : Fin m) :
          SupportGeometry.support (bodyAtHeight l h₀ hp hc (h j) : Set E) (l i) = h j i :=
        bodyAtHeight_support l h₀ hg hp hc hf (hh j) i
      have hs := typeCone_sum_mem l h₀ hp hc h hh
      have hf' := typeCone_strictFacets l h₀ hg hp hc hf hs
      simpa only [hsupport, StrictFacets, Finset.sum_apply] using hf'

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/SupportConeFacets.lean -/

/- BEGIN SOURCE: VolumePolynomials/MixedSupportOperator.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Facet coordinates and the sign of the genuine mixed-support operator

The first-variation identity identifies every row of the symmetric form with
an actual lower-dimensional mixed volume. Increasing a distinct support
height enlarges the corresponding fixed-hyperplane slice, so monotonicity of
actual mixed volume proves every off-diagonal matrix entry nonnegative.
This avoids assuming a ridge formula or an abstract operator representation.
-/

noncomputable section
open Set MeasureTheory Module Matrix LinearMap
open scoped Pointwise BigOperators Topology

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {m d : ℕ}

private theorem map_finCons {α β : Type*} {n : ℕ}
    (f : α → β) (a : α) (s : Fin n → α) :
    (fun j : Fin (n + 1) => f ((Fin.cons a s : Fin (n + 1) → α) j)) =
      (Fin.cons (f a) (fun j : Fin n => f (s j)) : Fin (n + 1) → β) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

private theorem kernelBody_finCons (a : ConvexBody E) (s : Fin d → ConvexBody E)
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    (fun j : Fin (d + 1) =>
      kernelBody ((Fin.cons a s : Fin (d + 1) → ConvexBody E) j) l v hv) =
      (Fin.cons (kernelBody a l v hv) (fun j : Fin d => kernelBody (s j) l v hv) :
        Fin (d + 1) → ConvexBody (LinearMap.ker l.toLinearMap)) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

def coneTuple (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (H : Fin d → Fin m → ℝ) : Fin d → ConvexBody E :=
  fun j => bodyAtHeight l h₀ hp hc (H j)

def facetMixedValue (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (H : Fin d → Fin m → ℝ) (y : Fin m → ℝ)
    (i : Fin m) (v : E) (hv : l i v = 1) : ℝ :=
  mixedVolume (kernelMeasure (l i))
    (Fin.cons (kernelBody (bodyAtHeight l h₀ hp hc y) (l i) v hv)
      (fun j => kernelBody (bodyAtHeight l h₀ hp hc (H j)) (l i) v hv))

theorem mixedSupportForm_facet_on_cone
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin d → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    {x y : Fin m → ℝ} (hx : x ∈ typeCone l h₀ hp hc)
    (hy : y ∈ typeCone l h₀ hp hc) :
    ((d + 2 : ℕ) : ℝ) *
      mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc H) x y =
      ∑ i, facetFrameFactor (l i) (v i) (hv i) * x i *
        facetMixedValue l h₀ hp hc H y i (v i) (hv i) := by
  first
  | let G : Fin (d + 1) → Fin m → ℝ := Fin.cons y H
    have hG : ∀ j, G j ∈ typeCone l h₀ hp hc :=
      fun j => Fin.cases hy hH j
    let K : Fin (d + 1) → ConvexBody E := fun j => bodyAtHeight l h₀ hp hc (G j)
    let D := fixedFacetsOfCone l h₀ hg hp hc hf hn hray G hG
    have hK0 : ∀ j, (0 : E) ∈ K j := by
      intro j
      change (0 : E) ∈ (K j : Set E)
      rw [show (K j : Set E) = body l (G j) from coe_bodyAtHeight l h₀ hp hc (hG j)]
      exact fun i => by simpa only [map_zero] using ((hG j).1 i).le
    have hsum : (∑ j, (K j : Set E)) = body l (∑ j, G j) := by
      rw [← coe_sum_body, ← bodyAtHeight_sum l h₀ hp hc G hG,
        coe_bodyAtHeight l h₀ hp hc (typeCone_sum_mem l h₀ hp hc G hG)]
    have hKint : (0 : E) ∈ interior (∑ j, (K j : Set E)) := by
      rw [hsum]
      exact zero_mem_interior_body l _ (typeCone_sum_mem l h₀ hp hc G hG).1
    have he := mixedVolume_facet_identity K D hK0 hKint v hv
      (bodyAtHeight l h₀ hp hc x)
    have hsupport (i : Fin m) :
        SupportGeometry.support (bodyAtHeight l h₀ hp hc x : Set E) (l i) = x i :=
      bodyAtHeight_support l h₀ hg hp hc hf hx i
    rw [mixedSupportForm_eq_value volume l h₀ hg hp hc _ hx hy]
    unfold mixedSupportValue coneTuple facetMixedValue
    have hadd : d + 1 + 1 = d + 2 := by omega
    simp only [D, fixedFacetsOfCone, K, G, coneTuple, mixedSupportValue,
      hsupport, facetMixedValue, map_finCons, kernelBody_finCons, hadd] at he
    convert he using 1 <;> rfl

/-- The facet formula extends in its first argument to every real height
direction, not just those that define a convex body. -/
theorem mixedSupportForm_facet
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin d → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    (x : Fin m → ℝ) {y : Fin m → ℝ} (hy : y ∈ typeCone l h₀ hp hc) :
    ((d + 2 : ℕ) : ℝ) *
      mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc H) x y =
      ∑ i, facetFrameFactor (l i) (v i) (hv i) * x i *
        facetMixedValue l h₀ hp hc H y i (v i) (hv i) := by
  first
  | obtain ⟨a, ha, b, hb, rfl⟩ := OpenConeExtension.exists_difference
      (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
      (typeCone_nonempty l h₀ hg hp hc) x
    have hfa := mixedSupportForm_facet_on_cone l h₀ hg hp hc hf hn hray H hH v hv ha hy
    have hfb := mixedSupportForm_facet_on_cone l h₀ hg hp hc hf hn hray H hH v hv hb hy
    rw [LinearMap.BilinForm.sub_left, mul_sub, hfa, hfb, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring

theorem mixedSupportForm_coordinate_facet
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin d → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    (i : Fin m) {y : Fin m → ℝ} (hy : y ∈ typeCone l h₀ hp hc) :
    ((d + 2 : ℕ) : ℝ) *
      mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc H) (Pi.single i 1) y =
      facetFrameFactor (l i) (v i) (hv i) *
        facetMixedValue l h₀ hp hc H y i (v i) (hv i) := by
  first
  | simpa only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using
      mixedSupportForm_facet l h₀ hg hp hc hf hn hray H hH v hv (Pi.single i 1) hy

/-- Every off-diagonal entry of the actual symmetric mixed-support matrix is
nonnegative. The proof uses inclusion of genuine fixed-kernel facet bodies. -/
theorem mixedSupportMatrix_offdiag_nonnegative
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin d → Fin m → ℝ) (hH : ∀ k, H k ∈ typeCone l h₀ hp hc)
    (hdim : finrank ℝ E = d + 2) (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    (i j : Fin m) (hij : i ≠ j) :
    0 ≤ mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc H) i j := by
  first
  | have href : h₀ ∈ typeCone l h₀ hp hc := mem_typeRegion_self l h₀ hg hp
    obtain ⟨ε, hε, hplus⟩ := OpenConeExtension.exists_pos_sub_mem
      (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc) href (-(Pi.single j 1))
    rw [smul_neg, sub_neg_eq_add] at hplus
    have hle : kernelBody (bodyAtHeight l h₀ hp hc h₀) (l i) (v i) (hv i) ≤
        kernelBody (bodyAtHeight l h₀ hp hc (h₀ + ε • Pi.single j 1)) (l i) (v i) (hv i) := by
      apply kernelBody_bodyAtHeight_mono l h₀ hg hp hc hf href hplus
      · intro k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact le_add_of_nonneg_right (mul_nonneg hε.le (by
          by_cases hk : k = j <;> simp [Pi.single_apply, hk]))
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hij,
          smul_zero, add_zero]
    have hkdim : finrank ℝ (LinearMap.ker (l i).toLinearMap) = d + 1 := by
      have he := LinearFrame.finrank_kernel_add_one (l i) (v i) (hv i)
      rw [hdim] at he
      omega
    letI : Nontrivial (LinearMap.ker (l i).toLinearMap) :=
      Module.nontrivial_of_finrank_eq_succ hkdim
    have hmono : facetMixedValue l h₀ hp hc H h₀ i (v i) (hv i) ≤
        facetMixedValue l h₀ hp hc H (h₀ + ε • Pi.single j 1) i (v i) (hv i) :=
      mixedVolume_mono_first_all (kernelMeasure (l i)) _ hkdim _ _ hle
    have hf0 := mixedSupportForm_coordinate_facet l h₀ hg hp hc hf hn hray H hH v hv i href
    have hf1 := mixedSupportForm_coordinate_facet l h₀ hg hp hc hf hn hray H hH v hv i hplus
    have hscaled := mul_le_mul_of_nonneg_left hmono (facetFrameFactor_nonneg (l i) (v i) (hv i))
    rw [← hf0, ← hf1, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right] at hscaled
    change 0 ≤ mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc H)
      (Pi.single i 1) (Pi.single j 1)
    have hdimpos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
    have hs := Iff.mp (mul_le_mul_iff_of_pos_left hdimpos) hscaled
    have hz : 0 ≤ ε * mixedSupportForm volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc H) (Pi.single i 1) (Pi.single j 1) := by linarith
    exact nonneg_of_mul_nonneg_right hz hε

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/MixedSupportOperator.lean -/
