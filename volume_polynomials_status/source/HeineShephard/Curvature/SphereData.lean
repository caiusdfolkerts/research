module

public import HeineShephard.Curvature.HomogeneousData
public import HeineShephard.Curvature.MatchingWords

/-!
# Rational Gram entries by a uniform program

The spherical monomial formula (4.4) is a primitive-recursive expression
with variable dimension and arbitrary exponents. Its bilinear extension
gives the Gram matrix of a list of homogeneous polynomials.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume MixedVolume.Represented HeineShephard.Uniform VolumePolynomials MvPolynomial

variable {d l : ℕ}

def exponentList (a : Fin d →₀ ℕ) : Word := List.ofFn fun i => a i

@[simp] theorem exponentList_length (a : Fin d →₀ ℕ) : (exponentList a).length = d := by
  simp [exponentList]

@[simp] theorem exponentList_getD (a : Fin d →₀ ℕ) (i : Fin d) :
    (exponentList a).getD i.val 0 = a i := by
  simp [exponentList, List.getD_eq_getElem?_getD, i.isLt]

theorem exponentList_exponent (a : MultiIndex d l) : exponentList (exponent a) = multi a := rfl

def sumExponents (u v : Word) : Word :=
  (List.range u.length).map fun i => u.getD i 0 + v.getD i 0

theorem sumExponents_eq (a b : Fin d →₀ ℕ) :
    sumExponents (exponentList a) (exponentList b) = exponentList (a + b) := by
  rw [sumExponents, exponentList_length, EliminationCorrectness.range_map]
  simp only [exponentList_getD]
  rfl

def sphereData (w : Word) : ℚ :=
  if AllMem (List.range w.length) (fun i => w.getD i 0 % 2 = 0) then
    ((List.range w.length).map fun i =>
      ((List.range (w.getD i 0 / 2)).map fun j : ℕ => 2 * (j : ℚ) + 1).prod).prod /
      ((List.range (((List.range w.length).map fun i => w.getD i 0 / 2).sum)).map
        fun j : ℕ => (w.length : ℚ) + 2 * j).prod
  else 0

theorem range_prod (m : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map f).prod = ∏ i ∈ Finset.range m, f i := by
  rw [EliminationCorrectness.range_map, List.prod_ofFn, Fin.prod_univ_eq_prod_range f m]

theorem sphereData_eq (a : Fin d →₀ ℕ) :
    sphereData (exponentList a) = sphereMonomial a := by
  rw [sphereData, exponentList_length, sphereMonomial]
  simp only [allRange, exponentList_getD, Nat.even_iff, range_sum, range_prod]
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [exponentList_getD]

theorem mean_monomial (a : Fin d →₀ ℕ) (r : ℚ) :
    meanLinear d (monomial a r) = r * sphereMonomial a := by
  by_cases hr : r = 0 <;>
    simp [meanLinear_apply, sphereMean, support_monomial, hr, coeff_monomial]

def pairingData (d l : ℕ) (c e : List ℚ) : ℚ :=
  ((indices d l).map fun u =>
    ((indices d l).map fun v =>
      coordinate l c u * coordinate l e v * sphereData (sumExponents u v)).sum).sum

theorem pairingData_eq (d l : ℕ) (c e : List ℚ) :
    pairingData d l c e = sphereMean (polynomial d l c * polynomial d l e) := by
  rw [← meanLinear_apply, pairingData, sum_indices, polynomial, polynomial, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_indices, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [monomial_mul_monomial, mean_monomial, ← sphereData_eq, ← sumExponents_eq,
    exponentList_exponent, exponentList_exponent]

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_sumExponents {u v : α → Word} (hu : Primitive u) (hv : Primitive v) :
    Primitive (fun x => sumExponents (u x) (v x)) := by
  unfold sumExponents
  fun_prop

@[fun_prop] theorem primitive_sphereData {u : α → Word} (hu : Primitive u) :
    Primitive (fun x => sphereData (u x)) := by
  unfold sphereData
  fun_prop

@[fun_prop] theorem primitive_pairingData {d l : α → ℕ} {c e : α → List ℚ}
    (hd : Primitive d) (hl : Primitive l) (hc : Primitive c) (he : Primitive e) :
    Primitive (fun x => pairingData (d x) (l x) (c x) (e x)) := by
  unfold pairingData
  fun_prop

@[fun_prop] theorem effective_pairingData {d l : α → ℕ} {c e : α → List ℚ}
    (hd : Effective d) (hl : Effective l) (hc : Effective c) (he : Effective e) :
    Effective (fun x => pairingData (d x) (l x) (c x) (e x)) := by
  have h : Primitive (fun x : (ℕ × ℕ) × List ℚ × List ℚ =>
      pairingData x.1.1 x.1.2 x.2.1 x.2.2) := by fun_prop
  exact h.effective.comp ((hd.pair hl).pair (hc.pair he))

end HeineShephard.Curvature.Data
