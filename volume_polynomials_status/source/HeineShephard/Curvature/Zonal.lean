module

public import HeineShephard.Curvature.Plane
public import HeineShephard.Curvature.Reproducing
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finite expansion of a polynomial in the spherical inner product

We include dimension two. Rotation invariance and even restriction to a
great circle give one polynomial for each zonal harmonic. Their pairwise
orthogonality supplies a basis for the polynomials of degree at most k.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Metric MvPolynomial Module
open scoped RealInnerProductSpace Polynomial

variable {d l m k : ℕ}

theorem zonal_rotation (l : ℕ) (u v : Sphere d) (A : Euclid d ≃ₗᵢ[ℝ] Euclid d) :
    zonal l (A.unitSphereEquiv u) (A.unitSphereEquiv v) = zonal l u v :=
  zonalHarmonic_map_linearIsometryEquiv l A u v

theorem zonal_invariant (l : ℕ) {u v w : Sphere d}
    (h : ⟪u.val, v.val⟫ = ⟪u.val, w.val⟫) : zonal l u v = zonal l u w := by
  obtain ⟨A, hu, hv⟩ := exists_rotation_fixing v w h
  rw [← zonal_rotation l u v A, show A.unitSphereEquiv u = u from Subtype.ext (by simpa using hu),
    show A.unitSphereEquiv v = w from Subtype.ext (by simpa using hv)]

theorem zonal_self (l : ℕ) (u : Sphere d) :
    zonal l u u = (harmonicDim d l : ℝ) := by
  have : Nonempty (Fin d) := by
    by_contra! hh
    exact sphere_ne_zero u (Subsingleton.elim _ _)
  rw [zonal, zonalHarmonic_apply_self, harmonicDim_eq ℝ]

@[fun_prop]
theorem continuous_zonal (l : ℕ) (u : Sphere d) :
    Continuous (zonal l u) := (zonalHarmonic l u : C(Sphere d, ℝ)).continuous

theorem integral_zonal_harmonic (l : ℕ) (u : Sphere d) (Y : HarmonicSpace d m) :
    (∫ v, zonal l u v * (Y : C(Sphere d, ℝ)) v ∂σ d) =
      if l = m then (Y : C(Sphere d, ℝ)) u else 0 := by
  split
  next h =>
    subst l
    exact integral_zonalHarmonic_mul _ u Y
  next h =>
    obtain ⟨p, hp, he⟩ := mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic l u).property
    obtain ⟨q, hq, hf⟩ := mem_sphericalHarmonicSubmodule_iff.mp Y.property
    simp only [zonal, ← he, ← hf]
    exact integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp hq h

theorem integral_zonal_zonal (l m : ℕ) (u : Sphere d) :
    (∫ v, zonal l u v * zonal m u v ∂σ d) =
      if l = m then (harmonicDim d m : ℝ) else 0 := by
  simpa only [zonal_self] using
    (show (∫ v, zonal l u v * zonal m u v ∂σ d) =
      if l = m then zonal m u u else 0 from integral_zonal_harmonic l u (zonalHarmonic m u))

theorem exists_zonal_polynomial (hd : 2 ≤ d) (l : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ l ∧
      ∀ u v : Sphere d, q.eval ⟪u.val, v.val⟫ = zonal l u v := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  obtain ⟨p, hp, he⟩ := mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic l (axis a)).property
  obtain ⟨q, hq, heval⟩ := plane_restriction hab p
  refine ⟨q, hq.trans (mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le, ?_⟩
  have haxis (v : Sphere d) : q.eval ⟪(axis a).val, v.val⟫ = zonal l (axis a) v := by
    rw [inner_axis]
    let w := Real.sqrt (1 - v.val a ^ 2)
    have hw : v.val a ^ 2 + w ^ 2 = 1 := perp_length (abs_coordinate_le v a)
    have hs (t : ℝ) (ht : v.val a ^ 2 + t ^ 2 = 1) :
        MvPolynomial.eval (plane a b (v.val a) t) p = zonal l (axis a) v := by
      let y : Sphere d := ⟨plane a b (v.val a) t, plane_unit hab ht⟩
      have he' : sphereEval p y = zonal l (axis a) y := by rw [he]; rfl
      rw [sphereEval_apply] at he'
      exact he'.trans (zonal_invariant _ (by rw [inner_axis, inner_axis]; exact plane_left hab _ _))
    rw [heval _ _ hw, hs _ hw, hs (-w) (by rw [neg_sq]; exact hw)]
    ring
  intro u v
  obtain ⟨A, hu⟩ := exists_rotation u (axis a)
  rw [← zonal_rotation l u v A, show A.unitSphereEquiv u = axis a from Subtype.ext (by simpa using hu),
    ← haxis, ← show A.unitSphereEquiv u = axis a from Subtype.ext (by simpa using hu)]
  simp

theorem zonal_coeff_unique (hd : 2 ≤ d) {c : Fin (k + 1) → ℝ} (u : Sphere d)
    (hc : ∀ v : Sphere d, ∑ i, c i * zonal i.val u v = 0) (j : Fin (k + 1)) :
    c j = 0 := by
  have he : (∫ v, (∑ i, c i * zonal i.val u v) * zonal j.val u v ∂σ d) = 0 := by
    simp_rw [hc, zero_mul]
    rw [integral_zero]
  simp_rw [Finset.sum_mul, mul_assoc] at he
  rw [integral_finsetSum] at he
  · simp_rw [integral_const_mul, integral_zonal_zonal, ← Fin.ext_iff, mul_ite, mul_zero] at he
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)] at he
    exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast (harmonicDim_pos hd j).ne')
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)


private theorem poly_mem {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    p ∈ Polynomial.degreeLT ℝ (k + 1) :=
  Polynomial.mem_degreeLT.mpr (Polynomial.degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)))

theorem expand_inner_product (hd : 2 ≤ d) {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    ∃ c : Fin (k + 1) → ℝ, ∀ u v : Sphere d,
      p.eval ⟪u.val, v.val⟫ = ∑ i, c i * zonal i.val u v := by
  choose q hq hval using exists_zonal_polynomial hd
  let Q : Fin (k + 1) → Polynomial.degreeLT ℝ (k + 1) := fun i =>
    ⟨q i.val, poly_mem ((hq i).trans (Nat.le_of_lt_succ i.isLt))⟩
  have hQ (u v : Sphere d) (c : Fin (k + 1) → ℝ) :
      (∑ i, c i • Q i : Polynomial.degreeLT ℝ (k + 1)).val.eval ⟪u.val, v.val⟫ =
        ∑ i, c i * zonal i.val u v := by
    simp only [Q, Submodule.coe_sum, Submodule.coe_smul_of_tower, Polynomial.eval_finsetSum,
      Polynomial.eval_smul, smul_eq_mul, hval]
  have hi : LinearIndependent ℝ Q := by
    refine Fintype.linearIndependent_iff.mpr fun c hc =>
      zonal_coeff_unique hd (axis ⟨0, by omega⟩) fun v => ?_
    rw [← hQ, hc, Submodule.coe_zero, Polynomial.eval_zero]
  let e := Polynomial.degreeLTEquiv ℝ (k + 1)
  have := Module.Finite.equiv e.symm
  have hcard : Fintype.card (Fin (k + 1)) = finrank ℝ (Polynomial.degreeLT ℝ (k + 1)) := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  let b := basisOfLinearIndependentOfCardEqFinrank' Q hi hcard
  let r : Polynomial.degreeLT ℝ (k + 1) := ⟨p, poly_mem hp⟩
  have hr : ∑ i, b.repr r i • Q i = r := by
    simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank'] using b.sum_repr r
  refine ⟨fun i => b.repr r i, fun u v => ?_⟩
  rw [← hQ, hr]

end HeineShephard.Curvature
