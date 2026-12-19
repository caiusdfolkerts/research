module

public import HeineShephard.Curvature.RationalHaar
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact integration of rational polynomials in matrix entries

The list of entries of a monomial is written in row-major order, repeating
each index according to the corresponding exponent. Its integral is computed
by the finite rational moment formula, followed by linear extension.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory MvPolynomial Matrix.OrthogonalGroup

variable {d : ℕ}

abbrev Entry (d : ℕ) := Fin d × Fin d
abbrev MatrixPoly (d : ℕ) := MvPolynomial (Entry d) ℚ

def entryWord (a : Entry d →₀ ℕ) : List (Entry d) :=
  (List.ofFn fun i : Fin d =>
    (List.ofFn fun j : Fin d => List.replicate (a (i, j)) (i, j)).flatten).flatten

theorem prod_entryWord (a : Entry d →₀ ℕ) (f : Entry d → ℝ) :
    (∏ i : Fin (entryWord a).length, f (entryWord a)[i.val]) =
      ∏ e : Entry d, f e ^ a e := by
  rw [Fin.prod_univ_fun_getElem, Fintype.prod_prod_type]
  simp only [entryWord, List.map_flatten, List.prod_flatten, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, List.map_replicate, List.prod_replicate]

def haarMonomial (a : Entry d →₀ ℕ) : ℚ :=
  haarMoment (fun i : Fin (entryWord a).length => (entryWord a)[i.val].1)
    (fun i => (entryWord a)[i.val].2)

def entries (U : Rotation d) (e : Entry d) : ℝ := U.val e.1 e.2

@[fun_prop]
theorem continuous_entries (e : Entry d) : Continuous (fun U : Rotation d => entries U e) :=
  continuous_coe_matrix_apply _ _

theorem integral_haarMonomial (a : Entry d →₀ ℕ) :
    (∫ U : Rotation d, (∏ e, entries U e ^ a e) ∂haar d) = (haarMonomial a : ℝ) := by
  simp_rw [← prod_entryWord a (entries _)]
  exact haarMoment_eq _ _

def haarEval (p : MatrixPoly d) : ℚ :=
  ∑ a ∈ p.support, p.coeff a * haarMonomial a

def rotEval (U : Rotation d) : MatrixPoly d →+* ℝ := eval₂Hom (algebraMap ℚ ℝ) (entries U)

theorem integral_haarEval (p : MatrixPoly d) :
    (∫ U : Rotation d, rotEval U p ∂haar d) = (haarEval p : ℝ) := by
  have he (U : Rotation d) : rotEval U p =
      ∑ a ∈ p.support, (p.coeff a : ℝ) * ∏ e, entries U e ^ a e := by
    conv_lhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [rotEval, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => integrable_haar (by fun_prop))]
  simp only [integral_const_mul, integral_haarMonomial, haarEval, Rat.cast_sum, Rat.cast_mul]

def peakPoly (d : ℕ) : MatrixPoly d :=
  1 + C (d : ℚ)⁻¹ * ∑ i : Fin d, X (i, i)

theorem rotEval_peakPoly (U : Rotation d) : rotEval U (peakPoly d) = peak U := by
  simp only [peakPoly, map_add, map_one, map_mul, map_sum, rotEval, eval₂Hom_C, eval₂Hom_X',
    eq_ratCast, Rat.cast_inv, Rat.cast_natCast, entries, peak, Matrix.trace, Matrix.diag_apply,
    div_eq_inv_mul]

def massQ (d k : ℕ) : ℚ := haarEval (peakPoly d ^ k)

theorem massQ_eq (d k : ℕ) : (massQ d k : ℝ) = mass d k := by
  rw [massQ, ← integral_haarEval]
  simp only [map_pow, rotEval_peakPoly, mass]

end HeineShephard.Curvature
