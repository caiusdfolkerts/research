/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import HeineShephard.Effective.EliminationCorrectness
public import HeineShephard.Effective.EffectiveGrids

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace MixedVolume.GridCorrectness
open VolumePolynomials EliminationCorrectness

theorem selections_eq {α : Type} {n : ℕ} (L : Fin n → List α) :
    EffectiveGrids.selections L = RationalHulls.selections L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [EffectiveGrids.selections,RationalHulls.selections,ih]

theorem nodup_selections {α : Type} {n : ℕ} (L : Fin n → List α)
    (hL : ∀ i, (L i).Nodup) : (EffectiveGrids.selections L).Nodup := by
  induction n with
  | zero => simp [EffectiveGrids.selections]
  | succ n ih =>
    apply List.nodup_flatMap.mpr
    constructor
    · intro a ha
      apply (ih (Fin.tail L) (fun i => hL i.succ)).map
      intro f g hfg
      funext i
      exact congrFun hfg i.succ
    · apply (hL 0).imp
      intro a b hab x hx hy
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      obtain ⟨g,hg,hfg⟩ := List.mem_map.mp hy
      exact hab (congrFun hfg 0).symm

theorem coordinateGrid_eq (R k : ℕ) :
    EffectiveGrids.coordinateGrid R k = RationalHulls.coordinateGrid R k := by
  rw [EffectiveGrids.coordinateGrid,range_map]
  simp only [RationalHulls.coordinateGrid]

theorem candidateTuples_eq (n d R k : ℕ) :
    EffectiveGrids.candidateTuples n d R k = RationalHulls.candidateTuples n d R k := by
  simp only [EffectiveGrids.candidateTuples,EffectiveGrids.candidates,
    EffectiveGrids.vertexGrid,selections_eq,coordinateGrid_eq,
    RationalHulls.candidateTuples,RationalHulls.candidates,RationalHulls.vertexGrid]

def integerIndex {d : ℕ} (R k : ℕ) (v : Fin d → ℕ) : Fin d → ℤ :=
  fun i => (v i : ℤ)-((R+1)*(k+1) : ℕ)

theorem integerIndex_injective (d R k : ℕ) :
    Function.Injective (integerIndex (d := d) R k) := by
  intro a b h
  funext i
  have hi := congrFun h i
  dsimp [integerIndex] at hi
  have he : (a i : ℤ) = (b i : ℤ) := sub_left_inj.mp hi
  exact_mod_cast he

theorem integerIndex_cast {d : ℕ} (R k : ℕ) (v : Fin d → ℕ) (i : Fin d) :
    (integerIndex R k v i : ℚ) = (v i : ℚ)-((R+1)*(k+1) : ℕ) := by
  simp [integerIndex]

theorem indexList_nodup (d R k : ℕ) : (EffectiveGrids.indexList d R k).Nodup :=
  nodup_selections _ (fun _ => List.nodup_range)

theorem mem_indexList_iff {d R k : ℕ} (v : Fin d → ℕ) :
    v ∈ EffectiveGrids.indexList d R k ↔ ∀ i, v i<2*(R+1)*(k+1) := by
  rw [EffectiveGrids.indexList,selections_eq,RationalHulls.mem_selections]
  simp

theorem integerIndex_grid {d R k : ℕ} (v : Fin d → ℕ)
    (hv : v ∈ EffectiveGrids.indexList d R k) :
    integerIndex R k v ∈ RationalElimination.gridIndices d R k := by
  rw [RationalElimination.gridIndices,Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Ico]
  have hi := (mem_indexList_iff v).mp hv i
  have hi' : (v i : ℤ)<2*((R : ℤ)+1)*((k : ℤ)+1) := by exact_mod_cast hi
  have hn : (0 : ℤ)≤v i := Int.natCast_nonneg _
  simp only [integerIndex,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  constructor <;> nlinarith

theorem exists_integerIndex {d R k : ℕ} (ν : Fin d → ℤ)
    (hν : ν ∈ RationalElimination.gridIndices d R k) :
    ∃ v ∈ EffectiveGrids.indexList d R k, integerIndex R k v=ν := by
  rw [RationalElimination.gridIndices,Fintype.mem_piFinset] at hν
  let v : Fin d → ℕ := fun i => (ν i + ((R+1)*(k+1) : ℕ)).toNat
  have hn (i : Fin d) : (0 : ℤ)≤ν i+((R+1)*(k+1) : ℕ) := by
    have hi := (Finset.mem_Ico.mp (hν i)).1
    push_cast
    nlinarith
  have he (i : Fin d) : (v i : ℤ)=ν i+((R+1)*(k+1) : ℕ) := Int.toNat_of_nonneg (hn i)
  refine ⟨v,(mem_indexList_iff v).mpr ?_,?_⟩
  · intro i
    have hi := (Finset.mem_Ico.mp (hν i)).2
    have h : (v i : ℤ)<(2*(R+1)*(k+1) : ℕ) := by
      rw [he]
      push_cast
      nlinarith
    exact_mod_cast h
  · funext i
    simp only [integerIndex,he,add_sub_cancel_right]

theorem value_pack {d : ℕ} (p : RationalElimination.Inequality d) (x : Fin d → ℚ) :
    EffectiveGrids.value d (pack p) x=p.rationalValue x := by
  simp only [EffectiveGrids.value,coefficient_pack,RationalElimination.Inequality.rationalValue]

theorem corner_pack {d : ℕ} (outer : Bool) (p : RationalElimination.Inequality d)
    (R k : ℕ) (v : Fin d → ℕ) :
    EffectiveGrids.corner d outer (pack p) R k v =
      if outer then p.lowerCorner k (integerIndex R k v)
      else p.upperCorner k (integerIndex R k v) := by
  cases outer <;> funext i
  · simp only [EffectiveGrids.corner,Bool.false_eq_true,ite_false,coefficient_pack,
      RationalElimination.Inequality.upperCorner,integerIndex_cast]
    split_ifs <;> simp
  · simp only [EffectiveGrids.corner,ite_true,coefficient_pack,
      RationalElimination.Inequality.lowerCorner,RationalElimination.Inequality.upperCorner,
      RationalElimination.negative,neg_nonneg,integerIndex_cast]
    split_ifs <;> simp

theorem test_pack {d : ℕ} (outer : Bool) (S : List (RationalElimination.Inequality d))
    (R k : ℕ) (v : Fin d → ℕ) :
    EffectiveGrids.Test d outer (S.map pack) R k v ↔
      if outer then RationalElimination.outerTest S k (integerIndex R k v)
      else RationalElimination.innerTest S k (integerIndex R k v) := by
  have hbound (p : RationalElimination.Inequality d) : (pack p).2 = p.bound := rfl
  cases outer <;>
    simp only [EffectiveGrids.Test,List.mem_map,forall_exists_index,and_imp,
      forall_apply_eq_imp_iff₂,corner_pack,Bool.false_eq_true,ite_false,ite_true,value_pack,
      hbound,RationalElimination.innerTest,RationalElimination.outerTest]

theorem boxVolume_pack {d : ℕ} (outer : Bool) (S : List (RationalElimination.Inequality d))
    (R k : ℕ) :
    EffectiveGrids.boxVolume d outer (S.map pack) R k =
      if outer then RationalElimination.upperVolume S R k else RationalElimination.lowerVolume S R k := by
  let P : (Fin d → ℕ) → Prop := fun v => EffectiveGrids.Test d outer (S.map pack) R k v
  let Q : (Fin d → ℤ) → Prop := fun ν =>
    if outer then RationalElimination.outerTest S k ν else RationalElimination.innerTest S k ν
  have hP (v) : P v ↔ Q (integerIndex R k v) := test_pack outer S R k v
  let A := (EffectiveGrids.indexList d R k).filter P
  let B := (RationalElimination.gridIndices d R k).filter Q
  have hcard : A.toFinset.card = B.card := by
    apply Finset.card_bij (fun v _ => integerIndex R k v)
    · intro v hv
      have hv' : v∈EffectiveGrids.indexList d R k ∧ P v := by simpa [A] using hv
      exact Finset.mem_filter.mpr ⟨integerIndex_grid v hv'.1,(hP v).mp hv'.2⟩
    · intro a ha b hb h
      exact integerIndex_injective d R k h
    · intro ν hν
      obtain ⟨hνg,hνq⟩ := Finset.mem_filter.mp hν
      obtain ⟨v,hv,he⟩ := exists_integerIndex ν hνg
      refine ⟨v,?_,he⟩
      have hp : P v := (hP v).mpr (by rwa [he])
      simpa [A] using And.intro hv hp
  have hnodup : A.Nodup := (indexList_nodup d R k).filter _
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  cases outer <;>
    simp only [EffectiveGrids.boxVolume,RationalElimination.upperVolume,
      RationalElimination.lowerVolume,RationalElimination.innerIndices,
      RationalElimination.outerIndices,ite_true,Bool.false_eq_true,ite_false] <;>
    exact congrArg (fun a : ℕ => (a : ℚ)/((k : ℚ)+1)^d) hcard

end MixedVolume.GridCorrectness

end
