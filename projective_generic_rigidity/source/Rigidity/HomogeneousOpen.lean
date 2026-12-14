module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open MvPolynomial
open scoped Classical
variable {I : Type*}

theorem homogeneous_eval (p : MvPolynomial I ℝ) (n : ℕ) (x : I → ℝ) (t : ℝ) :
    eval (fun i => t * x i) (homogeneousComponent n p) =
      eval x (homogeneousComponent n p) * t ^ n := by
  rw [homogeneousComponent_apply,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := (Finset.mem_filter.mp hd).2
  rw [eval_monomial,eval_monomial,← h,Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib]
  ring

/-- A nonzero homogeneous part of a polynomial cuts out a projective
exceptional set. Outside it the original polynomial is nonzero at some
positive rescaling of the same matrix. -/
theorem homogeneous_open (p : MvPolynomial I ℝ) (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : MvPolynomial I ℝ), q.IsHomogeneous n ∧ q ≠ 0 ∧
      (∀ (x : I → ℝ) (t : ℝ), eval (fun i => t * x i) q = eval x q * t ^ n) ∧
      ∀ x : I → ℝ, eval x q ≠ 0 → ∃ t : ℝ, 0 < t ∧ eval (fun i => t * x i) p ≠ 0 := by
  have some : ∃ n ∈ Finset.range (p.totalDegree+1), homogeneousComponent n p ≠ 0 := by
    by_contra! h
    exact hp ((sum_homogeneousComponent p).symm.trans (Finset.sum_eq_zero h))
  obtain ⟨n,hn,nz⟩ := some
  refine ⟨n,_,homogeneousComponent_isHomogeneous n p,nz,homogeneous_eval p n,?_⟩
  intro x hx
  let r := ∑ m ∈ Finset.range (p.totalDegree+1),
    Polynomial.monomial m (eval x (homogeneousComponent m p))
  have ev (t : ℝ) : r.eval t = eval (fun i => t * x i) p := by
    unfold r
    rw [Polynomial.eval_finsetSum]
    conv_rhs => rhs; rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [Polynomial.eval_monomial,homogeneous_eval]
  have ne : r ≠ 0 := by
    have e : r.coeff n = eval x (homogeneousComponent n p) := by
      unfold r
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial,Finset.sum_ite_eq',hn,↓reduceIte]
    intro h
    rw [h,Polynomial.coeff_zero] at e
    exact hx e.symm
  obtain ⟨t,ht⟩ := Polynomial.exists_max_root r ne
  obtain ⟨s,hs⟩ := exists_gt (max 0 t)
  refine ⟨s,(le_max_left _ _).trans_lt hs,fun h => ?_⟩
  exact ((le_max_right _ _).trans_lt hs).not_ge (ht s ((ev s).trans h))

end ProjectiveRigidity
