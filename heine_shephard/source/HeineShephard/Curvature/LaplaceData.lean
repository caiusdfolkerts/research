module

public import HeineShephard.Curvature.HomogeneousData

/-!
# Testing harmonicity by the rational Laplacian

The output coefficient indexed by a only uses the d coefficients
indexed by a+2eᵢ. For degrees zero and one the test is automatic.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume MixedVolume.Represented HeineShephard.Uniform VolumePolynomials MvPolynomial

variable {d l : ℕ}

def raised (w : Word) (i : ℕ) : Word :=
  (List.range w.length).map fun j => w.getD j 0 + (if j = i then 2 else 0)

theorem coeff_raised (c : List ℚ) (hl : 2 ≤ l) (a : MultiIndex d (l - 2)) (i : Fin d) :
    (polynomial d l c).coeff (exponent a + Finsupp.single i 1 + Finsupp.single i 1) =
      coordinate l c (raised (multi a) i.val) := by
  let e := exponent a + Finsupp.single i 1 + Finsupp.single i 1
  have he : e.degree = l := by
    simp only [e, map_add, degree_exponent, Finsupp.degree_single]
    omega
  change (polynomial d l c).coeff e = _
  rw [← exponent_multiIndexOfDegree e he, coeff_polynomial, raised, multi, multi, pack_length,
    EliminationCorrectness.range_map]
  congr 1
  unfold pack
  apply congrArg List.ofFn
  funext j
  change e j = (pack a.val).getD j.val 0 + _
  rw [pack_getD]
  by_cases hj : j = i
  · subst j
    simp [e]
  · simp [e, hj, Fin.val_inj]

def laplaceCoefficient (d l : ℕ) (c : List ℚ) (w : Word) : ℚ :=
  ((List.range d).map fun i =>
    coordinate l c (raised w i) * ((w.getD i 0 : ℚ) + 2) * ((w.getD i 0 : ℚ) + 1)).sum

theorem laplaceCoefficient_eq (c : List ℚ) (hl : 2 ≤ l) (a : MultiIndex d (l - 2)) :
    laplaceCoefficient d l c (multi a) =
      (laplacian (polynomial d l c)).coeff (exponent a) := by
  rw [laplaceCoefficient, range_sum, laplacian_apply, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_pderiv, coeff_pderiv, coeff_raised _ hl]
  simp only [multi, pack_getD, Finsupp.add_apply, Finsupp.single_eq_same, exponent_apply,
    Nat.cast_add, Nat.cast_one]
  ring

def Harmonic (d l : ℕ) (c : List ℚ) : Prop :=
  l ≤ 1 ∨ AllMem (indices d (l - 2)) (fun w => laplaceCoefficient d l c w = 0)

instance (d l : ℕ) (c : List ℚ) : Decidable (Harmonic d l c) := by
  unfold Harmonic
  infer_instance

theorem harmonic_iff (d l : ℕ) (c : List ℚ) :
    Harmonic d l c ↔ polynomial d l c ∈ harmonicSubmodule (Fin d) ℚ l := by
  have hp := homogeneous_polynomial d l c
  rw [Harmonic, all_indices, mem_harmonicSubmodule_iff, and_iff_right hp]
  by_cases hl : l ≤ 1
  · simp [hl, hp.laplacian_eq_zero_of_le_one hl]
  rw [or_iff_right hl]
  simp_rw [laplaceCoefficient_eq c (by omega : 2 ≤ l)]
  constructor
  · exact fun h => homogeneous_ext hp.laplacian (isHomogeneous_zero _ _ _) h
  · intro h a
    rw [h]
    rfl

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_raised {w : α → Word} {i : α → ℕ}
    (hw : Primitive w) (hi : Primitive i) :
    Primitive (fun x => raised (w x) (i x)) := by
  unfold raised
  fun_prop

@[fun_prop] theorem primitive_laplaceCoefficient {d l : α → ℕ} {c : α → List ℚ} {w : α → Word}
    (hd : Primitive d) (hl : Primitive l) (hc : Primitive c) (hw : Primitive w) :
    Primitive (fun x => laplaceCoefficient (d x) (l x) (c x) (w x)) := by
  unfold laplaceCoefficient
  fun_prop

@[fun_prop] theorem primitive_harmonic {d l : α → ℕ} {c : α → List ℚ}
    (hd : Primitive d) (hl : Primitive l) (hc : Primitive c) :
    PrimitivePred (fun x => Harmonic (d x) (l x) (c x)) := by
  unfold Harmonic
  fun_prop

end HeineShephard.Curvature.Data
