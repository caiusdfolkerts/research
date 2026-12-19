module

public import HeineShephard.Effective.PrimitiveFunProp
public import VolumePolynomials.RationalInterpolation

/-! Uniform exact interpolation with natural-number dimensions and indices.

The existing Lagrange correctness theorem is retained. Its coefficient recursion
is implemented by a finite coefficient-list fold; every coefficient and sample
weight is computed by one primitive recursive program with all bounds supplied
as input. There is no fixed bound on dimension, degree, index, or denominator.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace MixedVolume.UniformInterpolation

open Represented VolumePolynomials
open scoped BigOperators

/-- Multiply a finite coefficient vector by the normalized factor
`(X-a)/(x-a)`, retaining its final coefficient. -/
def coefficientStep (x a : ℚ) (cs : List ℚ) : List ℚ :=
  (List.range (cs.length+1)).map fun k =>
    (x-a)⁻¹ * ((0::cs).getD k 0 - a*cs.getD k 0)

theorem coefficientStep_getD (x a : ℚ) (cs : List ℚ) (k : ℕ) :
    (coefficientStep x a cs).getD k 0 =
      (x-a)⁻¹ * ((0::cs).getD k 0 - a*cs.getD k 0) := by
  by_cases hk : k < cs.length+1
  · simp only [coefficientStep,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range hk,Option.map_some,Option.getD_some]
  · have hstep : (coefficientStep x a cs).length ≤ k := by
      simp only [coefficientStep,List.length_map,List.length_range]
      omega
    have hshift : (0::cs).length ≤ k := by simp only [List.length_cons]; omega
    have hcs : cs.length ≤ k := by omega
    rw [List.getD_eq_default (coefficientStep x a cs) 0 hstep,
      List.getD_eq_default (0::cs) 0 hshift,List.getD_eq_default cs 0 hcs]
    simp

def coefficientList (x : ℚ) (nodes : List ℚ) : List ℚ :=
  nodes.foldr (coefficientStep x) [1]

theorem coefficientList_length (x : ℚ) (nodes : List ℚ) :
    (coefficientList x nodes).length = nodes.length+1 := by
  induction nodes with
  | nil => rfl
  | cons a nodes ih =>
    change (coefficientStep x a (coefficientList x nodes)).length = _
    simp only [coefficientStep,List.length_map,List.length_range,List.length_cons,ih]

/-- The finite-list program computes exactly the previously justified
Lagrange coefficient, including all indices beyond the polynomial degree. -/
theorem coefficientList_getD (x : ℚ) (nodes : List ℚ) (k : ℕ) :
    (coefficientList x nodes).getD k 0 = lagrangeCoefficient x nodes k := by
  induction nodes generalizing k with
  | nil => cases k <;> simp [coefficientList,lagrangeCoefficient]
  | cons a nodes ih =>
    change (coefficientStep x a (coefficientList x nodes)).getD k 0 = _
    rw [coefficientStep_getD]
    cases k with
    | zero =>
        simp only [List.getD_cons_zero,ih,lagrangeCoefficient,zero_sub]
    | succ k =>
        simp only [List.getD_cons_succ,ih,lagrangeCoefficient]

variable {α : Type} [Representation α]

@[fun_prop] theorem coefficientStep_primitive {x a : α → ℚ} {cs : α → List ℚ}
    (hx : Primitive x) (ha : Primitive a) (hc : Primitive cs) :
    Primitive (fun u => coefficientStep (x u) (a u) (cs u)) := by
  unfold coefficientStep
  fun_prop

@[fun_prop] theorem coefficientList_primitive {x : α → ℚ} {nodes : α → List ℚ}
    (hx : Primitive x) (hn : Primitive nodes) :
    Primitive (fun u => coefficientList (x u) (nodes u)) := by
  unfold coefficientList
  apply Primitive.list_foldr
    (h := fun u : α × (ℚ × List ℚ) => coefficientStep (x u.1) u.2.1 u.2.2)
    hn (Primitive.const [1])
  exact coefficientStep_primitive (hx.comp Primitive.fst)
    (Primitive.fst.comp Primitive.snd) (Primitive.snd.comp Primitive.snd)

@[fun_prop] theorem lagrangeCoefficient_primitive {x : α → ℚ}
    {nodes : α → List ℚ} {k : α → ℕ}
    (hx : Primitive x) (hn : Primitive nodes) (hk : Primitive k) :
    Primitive (fun u => lagrangeCoefficient (x u) (nodes u) (k u)) := by
  exact (Primitive.list_getD 0 (coefficientList_primitive hx hn) hk).of_eq
    (fun u => coefficientList_getD (x u) (nodes u) (k u))

/-- The list of all other interpolation nodes, with a variable bound. -/
def otherNodes (N j : ℕ) : List ℚ :=
  ((List.range N).filter (fun k => decide (k ≠ j))).map (fun k : ℕ => (k : ℚ)+1)

@[fun_prop] theorem otherNodes_primitive {N j : α → ℕ}
    (hN : Primitive N) (hj : Primitive j) :
    Primitive (fun u => otherNodes (N u) (j u)) := by
  unfold otherNodes
  fun_prop

/-- Runtime inputs are the interpolation-table size, node number, and
coefficient index. The function remains total for arbitrary natural inputs. -/
def extractionWeight (N j k : ℕ) : ℚ :=
  (coefficientList ((j : ℚ)+1) (otherNodes N j)).getD k 0

@[fun_prop] theorem extractionWeight_primitive {N j k : α → ℕ}
    (hN : Primitive N) (hj : Primitive j) (hk : Primitive k) :
    Primitive (fun u => extractionWeight (N u) (j u) (k u)) := by
  unfold extractionWeight
  fun_prop

theorem finRange_values (N : ℕ) :
    (List.finRange N).map (Fin.val : Fin N → ℕ) = List.range N := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem otherNodes_eq (N : ℕ) (j : Fin N) :
    otherNodes N j =
      (((List.finRange N).filter (fun k => decide (k ≠ j))).map
        (fun k : Fin N => (k.val : ℚ)+1)) := by
  unfold otherNodes
  rw [←finRange_values N,List.filter_map,List.map_map]
  simp only [Function.comp_def,ne_eq,Fin.val_inj]

/-- Compatibility with every entry of the already proved coefficient extractor. -/
theorem extractionWeight_eq {n d : ℕ} (a : MultiIndex n d)
    (j : Fin (interpolationSize n d)) :
    extractionWeight (interpolationSize n d) j (coefficientCode a) =
      coefficientExtractionWeight a j := by
  rw [extractionWeight,coefficientList_getD,otherNodes_eq]
  rfl

/-- Runtime sample weights, with a variable coordinate index and base. -/
def sampleWeight (base node coordinate : ℕ) : ℚ :=
  ((node : ℚ)+1) ^ (base ^ coordinate)

@[fun_prop] theorem sampleWeight_primitive {base node coordinate : α → ℕ}
    (hb : Primitive base) (hn : Primitive node) (hi : Primitive coordinate) :
    Primitive (fun u => sampleWeight (base u) (node u) (coordinate u)) := by
  unfold sampleWeight
  fun_prop

theorem sampleWeight_eq {n d : ℕ} (j : Fin (interpolationSize n d)) (i : Fin n) :
    sampleWeight (d+2) j i = interpolationWeight j i := rfl

/-- The base and the entire exponent list are computational inputs. -/
@[fun_prop] theorem ofDigits_primitive {base : α → ℕ} {digits : α → List ℕ}
    (hb : Primitive base) (hd : Primitive digits) :
    Primitive (fun u => Nat.ofDigits (base u) (digits u)) := by
  have h := Primitive.list_foldr
    (h := fun u : α × (ℕ × ℕ) => u.2.1 + base u.1 * u.2.2)
    hd (Primitive.const (0 : ℕ))
    ((Primitive.fst.comp Primitive.snd).nat_add
      ((hb.comp Primitive.fst).nat_mul (Primitive.snd.comp Primitive.snd)))
  apply h.of_eq
  intro u
  simpa only [Nat.cast_id] using (Nat.ofDigits_eq_foldr (base u) (digits u)).symm

/-- Recover one coefficient from a finite list of sample values. All lengths
and the requested index are ordinary input data to the same program. -/
def coefficientFromSamples (N k : ℕ) (values : List ℚ) : ℚ :=
  ((List.range N).map fun j => extractionWeight N j k * values.getD j 0).sum

@[fun_prop] theorem coefficientFromSamples_primitive {N k : α → ℕ}
    {values : α → List ℚ} (hN : Primitive N) (hk : Primitive k)
    (hv : Primitive values) :
    Primitive (fun u => coefficientFromSamples (N u) (k u) (values u)) := by
  unfold coefficientFromSamples
  fun_prop

/-- The uniform program recovers the intended ordinary coefficient for every
dimension and degree whenever its list supplies the exact interpolation samples. -/
theorem coefficientFromSamples_cast {n d : ℕ} (c : Coefficients n d)
    (a : MultiIndex n d) (values : List ℚ)
    (hvalues : ∀ j : Fin (interpolationSize n d),
      (values.getD j 0 : ℝ) = evaluate c (fun i => (interpolationWeight j i : ℝ))) :
    (coefficientFromSamples (interpolationSize n d) (coefficientCode a) values : ℝ) =
      c a := by
  rw [coefficient_eq_rational_samples c a]
  unfold coefficientFromSamples
  rw [Primitive.range_sum_eq_fin_sum]
  simp only [Rat.cast_sum,Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [extractionWeight_eq,hvalues]

end MixedVolume.UniformInterpolation

end -- noncomputable section
end -- public section
