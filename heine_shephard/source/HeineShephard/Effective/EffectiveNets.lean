/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import HeineShephard.Effective.GridCorrectness
public import HeineShephard.Effective.RepresentedSearch
public import HeineShephard.Effective.CoefficientCoding

/-! Actual computability of the finite rational coefficient nets.

The terminating sample search is the same `Nat.find` used in the geometric
construction. The equalities in the preceding modules identify every finite
list operation with its dimension-indexed geometric counterpart. The result
therefore computes the existing model, without a replacement assumption.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace MixedVolume.Represented.Effective

theorem ceil : Effective (Nat.ceil : ℚ → ℕ) := by
  have hp : EffectivePred (fun p : ℚ × ℕ => p.1 ≤ (p.2 : ℚ)) :=
    EffectivePred.le fst snd.nat
  have he (q : ℚ) : ∃ k : ℕ, q ≤ (k : ℚ) := ⟨⌈q⌉₊,Nat.le_ceil q⟩
  apply (find hp he).of_eq
  intro q
  apply Nat.le_antisymm
  · exact Nat.find_min' (he q) (Nat.le_ceil q)
  · exact Nat.ceil_le.mpr (Nat.find_spec (he q))

end MixedVolume.Represented.Effective

namespace MixedVolume.EffectiveNets
open VolumePolynomials Represented CoefficientCoding

theorem radiusBound_primitive (d : ℕ) : Primitive (@RationalHulls.radiusBound d) := by
  apply Primitive.list_sum
  apply Primitive.list_map
    (g := fun p : List (Fin d → ℚ) × (Fin d → ℚ) => ∑ i, |p.2 i|) Primitive.id
  apply Primitive.finite_sum
  intro i
  exact (Primitive.fin_app.comp (Primitive.snd.pair (Primitive.const i))).abs

theorem integerRadius_effective (d : ℕ) : Effective (@RationalHulls.integerRadius d) :=
  Effective.ceil.comp (radiusBound_primitive d).effective

theorem hullBoxVolume_effective (d : ℕ) (outer : Bool) :
    Effective (fun p : List (Fin d → ℚ) × ℕ =>
      if outer then RationalElimination.upperVolume (RationalElimination.hullHalfspaces p.1.get)
        (RationalHulls.integerRadius p.1) p.2
      else RationalElimination.lowerVolume (RationalElimination.hullHalfspaces p.1.get)
        (RationalHulls.integerRadius p.1) p.2) := by
  have hh : Effective (fun p : List (Fin d → ℚ) × ℕ =>
      EffectiveElimination.hullHalfspaces d p.1) :=
    (EffectiveElimination.hullHalfspaces_primitive d).effective.comp Effective.fst
  have hr : Effective (fun p : List (Fin d → ℚ) × ℕ =>
      RationalHulls.integerRadius p.1) := (integerRadius_effective d).comp Effective.fst
  have h := (EffectiveGrids.boxVolume_primitive d outer).effective.comp
    (hh.pair (hr.pair Effective.snd))
  exact h.of_eq fun p => by
    rw [EliminationCorrectness.hullHalfspaces_pack,GridCorrectness.boxVolume_pack]

theorem tolerance_primitive : Primitive RationalCoefficientNets.samplingTolerance :=
  (Primitive.const (1 : ℚ)).div (Primitive.id.nat.add (Primitive.const 1))

set_option maxHeartbeats 1000000 in
theorem sample_effective (d : ℕ) :
    Effective (fun p : List (Fin d → ℚ) × ℕ =>
      RationalHulls.approximateHullVolume p.1 (RationalCoefficientNets.samplingTolerance p.2)
        (RationalCoefficientNets.samplingTolerance_pos p.2)) := by
  let P : (List (Fin d → ℚ) × ℕ) × ℕ → Prop := fun p =>
    RationalElimination.upperVolume (RationalElimination.hullHalfspaces p.1.1.get)
      (RationalHulls.integerRadius p.1.1) p.2 -
    RationalElimination.lowerVolume (RationalElimination.hullHalfspaces p.1.1.get)
      (RationalHulls.integerRadius p.1.1) p.2 <
      RationalCoefficientNets.samplingTolerance p.1.2
  have hupper := (hullBoxVolume_effective d true).of_eq
    (g := fun p : List (Fin d → ℚ) × ℕ =>
      RationalElimination.upperVolume (RationalElimination.hullHalfspaces p.1.get)
        (RationalHulls.integerRadius p.1) p.2)
    (fun _ => ite_eq_left rfl)
  have hlower := (hullBoxVolume_effective d false).of_eq
    (g := fun p : List (Fin d → ℚ) × ℕ =>
      RationalElimination.lowerVolume (RationalElimination.hullHalfspaces p.1.get)
        (RationalHulls.integerRadius p.1) p.2)
    (fun _ => ite_eq_right (by decide))
  have hargs : Effective (fun x : (List (Fin d → ℚ) × ℕ) × ℕ =>
      (x.1.1,x.2)) :=
    ((Effective.fst (α := List (Fin d → ℚ)) (β := ℕ)).comp
      (Effective.fst (α := List (Fin d → ℚ) × ℕ) (β := ℕ))).pair Effective.snd
  have hgap := (hupper.comp hargs).sub (hlower.comp hargs)
  have htolerance := tolerance_primitive.effective.comp
    ((Effective.snd (α := List (Fin d → ℚ)) (β := ℕ)).comp
      (Effective.fst (α := List (Fin d → ℚ) × ℕ) (β := ℕ)))
  have hP : EffectivePred P :=
    (EffectivePred.lt hgap htolerance).of_eq (q := P) (fun _ => Iff.rfl)
  have he (p : List (Fin d → ℚ) × ℕ) : ∃ j, P (p,j) :=
    RationalElimination.exists_gap_lt (RationalElimination.hullHalfspaces p.1.get)
      (RationalHulls.integerRadius p.1)
      (by rw [RationalHulls.halfspaces_solution_eq_hull]; exact RationalHulls.hull_subset_ambient p.1)
      (RationalCoefficientNets.samplingTolerance p.2) (RationalCoefficientNets.samplingTolerance_pos p.2)
  have hj := Effective.find hP he
  have h := hlower.comp (Effective.fst.pair hj)
  exact h.of_eq fun p => rfl

theorem weightedVertices_primitive (n d : ℕ) (t : Fin n → ℚ) :
    Primitive (fun L : Fin n → List (Fin d → ℚ) => RationalHulls.weightedVertices L t) := by
  have h : Primitive (fun L : Fin n → List (Fin d → ℚ) =>
      (EffectiveGrids.selections L).map (fun f => ∑ i, t i • f i)) := by
    apply Primitive.list_map
      (g := fun p : (Fin n → List (Fin d → ℚ)) × (Fin n → Fin d → ℚ) =>
        ∑ i, t i • p.2 i) (EffectiveGrids.selections_primitive n)
    apply Primitive.fin_function
    intro j
    apply (Primitive.finite_sum (fun i =>
      (Primitive.const (t i)).mul
        (Primitive.fin_app.comp
          ((Primitive.fin_app.comp (Primitive.snd.pair (Primitive.const i))).pair
            (Primitive.const j))))).of_eq
    intro x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact h.of_eq fun _ => by rw [GridCorrectness.selections_eq]; rfl

set_option maxHeartbeats 1000000 in
theorem coefficient_effective (n d : ℕ) (a : MultiIndex n d) :
    Effective (fun p : (Fin n → List (Fin d → ℚ)) × ℕ =>
      RationalHulls.approximateCoefficients p.1 (RationalCoefficientNets.samplingTolerance p.2)
        (RationalCoefficientNets.samplingTolerance_pos p.2) a) := by
  have hweights (j : Fin (interpolationSize n d)) :=
    (weightedVertices_primitive n d (interpolationWeight j)).effective.comp
      (Effective.fst (α := Fin n → List (Fin d → ℚ)) (β := ℕ))
  have hsamples (j : Fin (interpolationSize n d)) :=
    (sample_effective d).comp ((hweights j).pair
      (Effective.snd (α := Fin n → List (Fin d → ℚ)) (β := ℕ)))
  have hsum := Effective.finite_sum (fun j : Fin (interpolationSize n d) =>
    (Effective.const (coefficientExtractionWeight a j)).mul (hsamples j))
  exact hsum.of_eq
    (g := fun p : (Fin n → List (Fin d → ℚ)) × ℕ =>
      RationalHulls.approximateCoefficients p.1 (RationalCoefficientNets.samplingTolerance p.2)
        (RationalCoefficientNets.samplingTolerance_pos p.2) a)
    (fun _ => rfl)

noncomputable def netList (n d R k : ℕ) : List (Fin (coordinateCount n d) → ℚ) :=
  (RationalHulls.candidateTuples n d R (RationalCoefficientNets.resolution n d k)).map
    (fun L i => RationalHulls.approximateCoefficients L (RationalCoefficientNets.samplingTolerance k)
      (RationalCoefficientNets.samplingTolerance_pos k) ((coordinateEquiv n d).symm i))

set_option maxHeartbeats 1000000 in
theorem netList_effective (n d R : ℕ) : Effective (netList n d R) := by
  have hres : Primitive (RationalCoefficientNets.resolution n d) :=
    Primitive.nat_mul (Primitive.const (RationalCoefficientNets.gridMultiplier n d))
      (Primitive.nat_add Primitive.id (Primitive.const 1))
  have hc : Primitive (fun k =>
      RationalHulls.candidateTuples n d R (RationalCoefficientNets.resolution n d k)) :=
    ((EffectiveGrids.candidateTuples_primitive n d R).comp hres).of_eq
      (fun k => GridCorrectness.candidateTuples_eq n d R _)
  have hswap := (Effective.snd (α := ℕ) (β := Fin n → List (Fin d → ℚ))).pair
    (Effective.fst (α := ℕ) (β := Fin n → List (Fin d → ℚ)))
  have heach (i : Fin (coordinateCount n d)) :=
    (coefficient_effective n d ((coordinateEquiv n d).symm i)).comp hswap
  have hg := Effective.fin_function heach
  have hmap := Effective.list_map hc.effective hg
  exact hmap.of_eq (g := netList n d R) (fun _ => rfl)

theorem mem_netList_iff (n d R k : ℕ) (q : Fin (coordinateCount n d) → ℚ) :
    q ∈ netList n d R k ↔
      (fun a => q (coordinateEquiv n d a)) ∈ RationalCoefficientNets.coefficientNet n d R k := by
  simp only [netList,RationalCoefficientNets.coefficientNet,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨L,hL,rfl⟩
    exact ⟨L,hL,by funext a; simp⟩
  · rintro ⟨L,hL,hq⟩
    refine ⟨L,hL,?_⟩
    funext i
    simpa only [Equiv.apply_symm_apply] using congrFun hq ((coordinateEquiv n d).symm i)

theorem netError_primitive (n d R : ℕ) : Primitive (RationalCoefficientNets.netError n d R) :=
  ((Primitive.const (((Fintype.card (MultiIndex n d) : ℚ)+1) *
    RationalCoefficientNets.coordinateBudget n d R))).mul tolerance_primitive

end MixedVolume.EffectiveNets

end
