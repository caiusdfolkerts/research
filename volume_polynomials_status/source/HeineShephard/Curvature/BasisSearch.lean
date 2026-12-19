module

public import HeineShephard.Curvature.LaplaceData
public import HeineShephard.Curvature.SphereData

/-!
# A computable choice of a rational orthogonal basis in each degree

Each trial is a finite array of coefficient lists. Primitive-recursive
tests certify harmonicity, orthogonality, nonvanishing, and the constant
normalization. Their completeness follows from rational orthogonalization.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume.Represented MvPolynomial

def count (d l : ℕ) : ℕ :=
  if l ≤ 1 then d.multichoose l else d.multichoose l - d.multichoose (l - 2)

theorem count_eq (d l : ℕ) : count d l = harmonicDim d l := rfl

def BasisTest (x : (ℕ × ℕ) × List (List ℚ)) : Prop :=
  let d := x.1.1
  let l := x.1.2
  let row := fun b => x.2.getD b []
  (¬(l = 0) ∨ AllMem (indices d 0) (fun w => coordinate 0 (row 0) w = 1)) ∧
  AllMem (List.range (count d l)) fun b =>
    Harmonic d l (row b) ∧
    ¬AllMem (indices d l) (fun w => coordinate l (row b) w = 0) ∧
    AllMem (List.range (count d l)) fun c =>
      b = c ∨ pairingData d l (row b) (row c) = 0

instance : DecidablePred BasisTest := by
  intro x
  unfold BasisTest
  dsimp only
  infer_instance

theorem basisTest_iff (d l : ℕ) (a : List (List ℚ)) :
    BasisTest ((d, l), a) ↔ RationalBasis d l (count d l)
      (fun b => polynomial d l (a.getD b [])) := by
  simp only [BasisTest, AllMem, List.mem_range, harmonic_iff,
    pairingData_eq]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨count_eq d l, ?_, fun b hb => (h b hb).1, ?_, ?_⟩
    · intro he
      subst l
      exact (polynomial_one_iff _ _).mpr (hc.resolve_left (not_not.mpr rfl))
    · intro b hb hp
      exact (h b hb).2.1 ((polynomial_zero_iff _ _ _).mp hp)
    · intro b c hb hc hbc
      exact ((h b hb).2.2 c hc).resolve_left hbc
  · intro R
    refine ⟨?_, fun b hb => ⟨R.harmonic b hb, ?_, ?_⟩⟩
    · by_cases hl : l = 0
      · subst l
        exact Or.inr ((polynomial_one_iff _ _).mp (R.constant rfl))
      exact Or.inl hl
    · exact fun hz => R.nonzero b hb ((polynomial_zero_iff _ _ _).mpr hz)
    · intro c hc
      exact or_iff_not_imp_left.mpr (R.orthogonal b c hb hc)

theorem basisTest_total (x : ℕ × ℕ) : ∃ a, BasisTest (x, a) := by
  rcases x with ⟨d, l⟩
  obtain ⟨F, hF⟩ := exists_rationalBasis d l
  choose row hr using fun b : Fin (count d l) =>
    exists_polynomial (mem_harmonicSubmodule_iff.mp (hF.harmonic b b.isLt)).1
  let a := List.ofFn row
  have he (b : ℕ) (hb : b < count d l) : polynomial d l (a.getD b []) = F b := by
    simpa [a, List.getD_eq_getElem?_getD, hb] using hr ⟨b,hb⟩
  refine ⟨a, (basisTest_iff _ _ _).mpr ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro hl
    rw [he 0 (by simp [count_eq, hl])]
    exact hF.constant hl
  · intro b hb
    rw [he b hb]
    exact hF.harmonic b hb
  · intro b hb
    rw [he b hb]
    exact hF.nonzero b hb
  · intro b c hb hc hbc
    rw [he b hb, he c hc]
    exact hF.orthogonal b c hb hc hbc

def basisArray (d l : ℕ) := search BasisTest basisTest_total (d, l)

def row (d l b : ℕ) : List ℚ := (basisArray d l).getD b []

theorem basis_correct (d l : ℕ) :
    RationalBasis d l (count d l) (fun b => polynomial d l (row d l b)) :=
  (basisTest_iff _ _ _).mp (search_spec BasisTest basisTest_total (d, l))

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_count {d l : α → ℕ} (hd : Primitive d) (hl : Primitive l) :
    Primitive (fun x => count (d x) (l x)) := by
  unfold count
  fun_prop

theorem primitive_basisTest : PrimitivePred BasisTest := by
  unfold BasisTest
  dsimp only
  fun_prop

@[fun_prop] theorem effective_count {d l : α → ℕ} (hd : Effective d) (hl : Effective l) :
    Effective (fun x => count (d x) (l x)) :=
  (primitive_count Primitive.fst Primitive.snd).effective.comp (hd.pair hl)

@[fun_prop] theorem effective_basisArray {d l : α → ℕ} (hd : Effective d) (hl : Effective l) :
    Effective (fun x => basisArray (d x) (l x)) :=
  (effective_search BasisTest basisTest_total primitive_basisTest.effective).comp (hd.pair hl)

@[fun_prop] theorem effective_row {d l b : α → ℕ}
    (hd : Effective d) (hl : Effective l) (hb : Effective b) :
    Effective (fun x => row (d x) (l x) (b x)) := by
  unfold row
  fun_prop

end HeineShephard.Curvature.Data
