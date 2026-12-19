module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import HeineShephard.Curvature.DirichletMoments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Even and odd spherical monomial integrals

Excerpt adapted from Google DeepMind, google-deepmind/formal-papers,
PaperLib/Probability/Distributions/UniformSphereMoments.lean,
revision 6fbdced1be1cb1154052f19f5ca64052e32dc819. Licensed under Apache 2.0.
Only the monomial lemmas required by (4.4) are retained here.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Integrability, Reflection Parity, and General Monomial Moments -/

section MonomialMoments

variable {ι : Type*} [Fintype ι]

private lemma norm_prod_pow_le_one (k : ι → ℕ) (u : sphere (0 : EuclideanSpace ℝ ι) 1) :
    ‖∏ i, u.val i ^ k i‖ ≤ 1 := by
  rw [← coe_nnNorm, NNReal.coe_le_one, nnNorm_prod]
  refine Finset.prod_le_one fun i _ ↦ ?_
  rw [← NNReal.coe_le_one, coe_nnNorm, norm_pow]
  exact pow_le_one₀ (norm_nonneg _)
    (by simpa [norm_eq_of_mem_sphere u] using PiLp.norm_apply_le u.val i)

/-- Every finite coordinate monomial `u ↦ ∏ i, u.val i ^ k i` on the Euclidean unit sphere belongs
to `Lᵖ` for all `p : ℝ≥0∞` under `uniformSphereMeasure`. -/
theorem memLp_prod_pow_uniformSphereMeasure (k : ι → ℕ) (p : ℝ≥0∞) :
    MemLp (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ i, u.val i ^ k i) p
      (uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
  MemLp.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall (norm_prod_pow_le_one k))

/-- Every finite coordinate monomial `u ↦ ∏ i, u.val i ^ k i` on the Euclidean unit sphere is
integrable under `uniformSphereMeasure`. -/
theorem integrable_prod_pow_uniformSphereMeasure (k : ι → ℕ) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ i, u.val i ^ k i)
      (uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
  (memLp_prod_pow_uniformSphereMeasure k 1).integrable le_rfl

private def coordFlipEquiv [DecidableEq ι] (j : ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 fun i ↦ if i = j then -x i else x i
  invFun x := WithLp.toLp 2 fun i ↦ if i = j then -x i else x i
  left_inv x := by ext i; by_cases h : i = j <;> simp [h]
  right_inv x := by ext i; by_cases h : i = j <;> simp [h]
  map_add' x y := by ext i; by_cases h : i = j <;> simp [h]; ring
  map_smul' c x := by ext i; by_cases h : i = j <;> simp [h]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : i = j <;> simp [h]

private lemma coordFlipEquiv_apply [DecidableEq ι] (j : ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    coordFlipEquiv j x i = if i = j then -x i else x i := rfl

/-- **Parity vanishing of spherical monomials**: if at least one coordinate exponent `k j` is odd,
then the monomial `∏ i, u.val i ^ k i` integrates to `0` under `uniformSphereMeasure`. -/
theorem integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd {k : ι → ℕ} (hk : ∃ j, Odd (k j)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i, u.val i ^ k i)
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
  classical
  obtain ⟨j, hj⟩ := hk
  let f := coordFlipEquiv (ι := ι) j
  let g : sphere (0 : EuclideanSpace ℝ ι) 1 → sphere (0 : EuclideanSpace ℝ ι) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  have hprod (u : sphere (0 : EuclideanSpace ℝ ι) 1) :
      (∏ i, (g u).val i ^ k i) = -(∏ i, u.val i ^ k i) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ (g u).val i ^ k i) j,
      Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ u.val i ^ k i) j]
    have hgj : (g u).val j ^ k j = -(u.val j ^ k j) := by
      simpa [g, f, coordFlipEquiv_apply] using hj.neg_pow (u.val j)
    have hrest : (∏ i : {i // i ≠ j}, (g u).val i.1 ^ k i.1) =
        ∏ i : {i // i ≠ j}, u.val i.1 ^ k i.1 :=
      Finset.prod_congr rfl fun i _ ↦ by simp [g, f, coordFlipEquiv_apply, i.2]
    rw [hgj, hrest, neg_mul]
  have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ ι)) hg.aemeasurable
    (f := fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ i, u.val i ^ k i) (by fun_prop)
  rw [f.map_uniformSphereMeasure] at hmap
  simp_rw [hprod, integral_neg] at hmap
  linarith

/-- **Even monomial moment formula on the Euclidean unit sphere**: for any multi-index `m : ι → ℕ`,
the integral of `∏ i, u.val i ^ (2 * m i)` under `uniformSphereMeasure` equals the symmetric
Dirichlet `(1 / 2, ..., 1 / 2)` Gamma ratio (both sides equal `0` when `IsEmpty ι`). -/
theorem integral_prod_pow_even_uniformSphereMeasure (m : ι → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i, u.val i ^ (2 * m i))
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
    Real.Gamma ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2 + ∑ i, (m i : ℝ)) *
      ∏ i, (Real.Gamma (1 / 2 + (m i : ℝ)) / Real.Gamma (1 / 2)) := by
  by_cases hι : Nonempty ι
  · let _ : Nonempty ι := hι
    let sqMap : sphere (0 : EuclideanSpace ℝ ι) 1 → EuclideanSpace ℝ ι :=
      fun u ↦ WithLp.toLp 2 fun i ↦ (u.val i) ^ 2
    have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ ι)) (φ := sqMap)
      (f := fun x : EuclideanSpace ℝ ι ↦ ∏ i, x i ^ m i) (by fun_prop) (by fun_prop)
    have hlhs : (∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i, u.val i ^ (2 * m i))
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι)) =
        ∫ u, (∏ i, (sqMap u) i ^ m i) ∂uniformSphereMeasure (EuclideanSpace ℝ ι) :=
      integral_congr_ae (Filter.Eventually.of_forall fun u ↦
        Finset.prod_congr rfl fun i _ ↦ by simp [sqMap, pow_mul])
    rw [hlhs, ← hmap, map_sq_uniformSphereMeasure,
      integral_prod_pow_dirichletMeasure (fun _ : ι ↦ (by norm_num : (0 : ℝ) < 1 / 2)) m]
    have hsum : (∑ _ : ι, (1 / 2 : ℝ)) = (Fintype.card ι : ℝ) / 2 := by simp [div_eq_mul_inv]
    rw [hsum]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hzero : uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := Subsingleton.elim _ _
    simp [hzero, Fintype.card_eq_zero]

end MonomialMoments
end ProbabilityTheory
