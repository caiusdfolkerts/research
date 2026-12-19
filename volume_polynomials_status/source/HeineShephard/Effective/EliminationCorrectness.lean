/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import VolumePolynomials.MainQuadraticCharacterization
public import HeineShephard.Effective.EffectiveElimination

/-! Equality of the uniform list program and the geometric halfspace algorithm.
These are equalities of the actual rational lists, including all degenerate,
inconsistent and empty inputs, rather than a restriction to generic polytopes.
-/

@[expose] public section
set_option autoImplicit false

namespace MixedVolume.EliminationCorrectness
open VolumePolynomials

def pack {n : ℕ} (p : RationalElimination.Inequality n) : EffectiveElimination.Inequality :=
  (List.ofFn p.coefficient,p.bound)

theorem range_map {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

@[simp] theorem coefficient_pack {n : ℕ} (p : RationalElimination.Inequality n) (i : Fin n) :
    EffectiveElimination.coefficient (pack p) i = p.coefficient i := by
  simp [EffectiveElimination.coefficient,pack,List.getD_eq_getElem?_getD,i.isLt]

@[simp] theorem tail_pack {n : ℕ} (p : RationalElimination.Inequality (n+1)) :
    EffectiveElimination.tail n (pack p) = pack p.tail := by
  apply Prod.ext
  · change (List.ofFn p.coefficient).take n = List.ofFn (fun i : Fin n => p.coefficient i.castSucc)
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_take, List.getElem_ofFn]
      exact congrArg p.coefficient (Fin.ext rfl)
  · rfl

@[simp] theorem combine_pack {n : ℕ} (l u : RationalElimination.Inequality (n+1)) :
    EffectiveElimination.combine n (pack l) (pack u) = pack (RationalElimination.Inequality.combine l u) := by
  have hlast (p : RationalElimination.Inequality (n+1)) :
      EffectiveElimination.coefficient (pack p) n = p.last :=
    coefficient_pack p (Fin.last n)
  apply Prod.ext
  · change (List.range n).map (fun i =>
      EffectiveElimination.coefficient (pack u) n * EffectiveElimination.coefficient (pack l) i -
      EffectiveElimination.coefficient (pack l) n * EffectiveElimination.coefficient (pack u) i) =
        List.ofFn (fun i : Fin n => u.last * l.coefficient i.castSucc - l.last * u.coefficient i.castSucc)
    rw [range_map]
    congr 1
    funext i
    have hli : EffectiveElimination.coefficient (pack l) (i : ℕ) = l.coefficient i.castSucc :=
      coefficient_pack l i.castSucc
    have hui : EffectiveElimination.coefficient (pack u) (i : ℕ) = u.coefficient i.castSucc :=
      coefficient_pack u i.castSucc
    rw [hlast u, hlast l, hli, hui]
  · change EffectiveElimination.coefficient (pack u) n * l.bound -
      EffectiveElimination.coefficient (pack l) n * u.bound = u.last * l.bound - l.last * u.bound
    rw [hlast u, hlast l]

@[simp] theorem negative_pack {n : ℕ} (p : RationalElimination.Inequality n) :
    EffectiveElimination.negative (pack p) = pack (RationalElimination.negative p) := by
  simp [EffectiveElimination.negative,pack,RationalElimination.negative,List.map_ofFn,Function.comp_def]

theorem equality_pack {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    EffectiveElimination.equality (List.ofFn a) b = (RationalElimination.equality a b).map pack := by
  simp [EffectiveElimination.equality, RationalElimination.equality,
    EffectiveElimination.negative, RationalElimination.negative, pack,
    List.map_ofFn, Function.comp_def]

theorem eliminate_pack {n : ℕ} (S : List (RationalElimination.Inequality (n+1))) :
    EffectiveElimination.eliminate n (S.map pack) = (RationalElimination.eliminate S).map pack := by
  have hlast (p : RationalElimination.Inequality (n+1)) :
      EffectiveElimination.coefficient (pack p) n=p.last := coefficient_pack p (Fin.last n)
  have hz : (S.map pack).filter (fun p => EffectiveElimination.coefficient p n=0) =
      (S.filter (fun p => p.last=0)).map pack := by
    simp only [List.filter_map,Function.comp_def,hlast]
  have hn : (S.map pack).filter (fun p => EffectiveElimination.coefficient p n<0) =
      (S.filter (fun p => p.last<0)).map pack := by
    simp only [List.filter_map,Function.comp_def,hlast]
  have hp : (S.map pack).filter (fun p => 0<EffectiveElimination.coefficient p n) =
      (S.filter (fun p => 0<p.last)).map pack := by
    simp only [List.filter_map,Function.comp_def,hlast]
  simp only [EffectiveElimination.eliminate,hz,hn,hp,RationalElimination.eliminate,List.map_append,List.map_map,
    List.map_flatMap,List.flatMap_map,Function.comp_def]
  congr 1
  · congr 1
    exact funext fun p => tail_pack p
  · apply List.flatMap_congr
    intro l hl
    congr 1
    exact funext fun u => combine_pack l u

theorem eliminateSuffix_pack (n m : ℕ) (S : List (RationalElimination.Inequality (n+m))) :
    EffectiveElimination.eliminateSuffix n m (S.map pack) = (RationalElimination.eliminateSuffix n m S).map pack := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [EffectiveElimination.eliminateSuffix,eliminate_pack,RationalElimination.eliminateSuffix]
    exact ih (RationalElimination.eliminate S)

theorem ofFn_append {α : Type} {n m : ℕ} (a : Fin n → α) (b : Fin m → α) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
  rw [List.ofFn_add]
  simp

private theorem nonnegative_coefficients (n m : ℕ) (j : Fin m) :
    (List.range (n+m)).map (fun i => if i=n+j then (-1 : ℚ) else 0) =
      List.ofFn (RationalElimination.nonnegativeConstraint n j).coefficient := by
  rw [range_map]
  congr 1
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [RationalElimination.nonnegativeConstraint,Fin.append_left]
    have h : (a : ℕ) ≠ n+j := by omega
    simp [h]
  · simp only [RationalElimination.nonnegativeConstraint,Fin.append_right]
    by_cases h : b = j
    · subst b
      simp
    · have hval : (b : ℕ) ≠ (j : ℕ) := fun he => h (Fin.ext he)
      simp [h,hval]

private theorem sum_coefficients (n m : ℕ) :
    (List.range (n+m)).map (fun i => if i<n then (0 : ℚ) else 1) =
      List.ofFn (Fin.append (fun _ : Fin n => (0 : ℚ)) (fun _ : Fin m => 1)) := by
  rw [range_map]
  congr 1
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [a.isLt]
  · simp

theorem barycentricSystem_pack (n : ℕ) (L : List (Fin n → ℚ)) :
    EffectiveElimination.barycentricSystem n L = (RationalElimination.barycentricSystem L.get).map pack := by
  have hfirst :
      (List.range L.length).map (fun j =>
        ((List.range (n+L.length)).map (fun i => if i=n+j then (-1 : ℚ) else 0),0)) =
      (List.ofFn (RationalElimination.nonnegativeConstraint n (m := L.length))).map pack := by
    rw [range_map,List.map_ofFn]
    congr 1
    funext j
    exact Prod.ext (nonnegative_coefficients n L.length j) rfl
  have hlast (i : Fin n) :
      EffectiveElimination.equality ((List.ofFn (fun k : Fin n => if k=i then (1 : ℚ) else 0)) ++
        L.map (fun v => -v i)) 0 =
      (RationalElimination.equality (Fin.append (fun k => if k=i then 1 else 0)
        (fun j => -L.get j i)) 0).map pack := by
    rw [←equality_pack,ofFn_append]
    congr 2
    simpa only [List.get_eq_getElem] using (List.ofFn_getElem_eq_map L (fun v => -v i)).symm
  have hcoordinates :
      (List.ofFn (fun i : Fin n =>
        EffectiveElimination.equality
          ((List.ofFn (fun k : Fin n => if k=i then (1 : ℚ) else 0)) ++
            L.map (fun v => -v i)) 0)).flatten =
      ((List.ofFn (fun i : Fin n =>
        RationalElimination.equality
          (Fin.append (fun k => if k=i then 1 else 0)
            (fun j => -L.get j i)) 0)).flatten).map pack := by
    rw [List.map_flatten,List.map_ofFn]
    exact congrArg List.flatten (congrArg List.ofFn (funext hlast))
  simp only [EffectiveElimination.barycentricSystem,RationalElimination.barycentricSystem,
    List.map_append,hfirst,sum_coefficients,equality_pack,hcoordinates]

theorem hullHalfspaces_pack (n : ℕ) (L : List (Fin n → ℚ)) :
    EffectiveElimination.hullHalfspaces n L = (RationalElimination.hullHalfspaces L.get).map pack := by
  rw [EffectiveElimination.hullHalfspaces,barycentricSystem_pack,eliminateSuffix_pack,RationalElimination.hullHalfspaces]

end MixedVolume.EliminationCorrectness

end
