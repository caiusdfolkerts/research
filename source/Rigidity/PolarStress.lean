module
public import Rigidity.VirtualStress
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Matrix

/-- Oriented corner incidences of the polar boundary. Around vertex i, each
neighbor j labels the initial corner of their common polar edge. -/
structure PolarBoundary (V F : Type*) where
  p : V → Vec3
  edge : V → V → Prop
  symm : ∀ ⦃i j⦄, edge i j → edge j i
  next : ∀ i, Equiv.Perm {j // edge i j}
  face : ∀ i, {j // edge i j} → F
  opposite : ∀ i j (h : edge i j), face j ⟨i,symm h⟩ = face i (next i ⟨j,h⟩)
  nonzero : ∀ i, p i ⬝ᵥ p i ≠ 0
  independent : ∀ i j, edge i j → (p i ⨯₃ p j) ⬝ᵥ (p i ⨯₃ p j) ≠ 0

namespace PolarBoundary
variable {V F : Type*} [Fintype V] (P : PolarBoundary V F)
local instance (i : V) : Fintype {j // P.edge i j} := by classical infer_instance

def cycle (i : V) : PolarCycle {j // P.edge i j} :=
  ⟨P.next i,P.p i,fun j => P.p j,P.nonzero i,fun j => P.independent _ _ j.property⟩

/-- A virtual support assigns a single corner vector to each primal facet. -/
structure Support where
  value : V → ℝ
  corner : F → Vec3
  compatible : ∀ i j, P.p i ⬝ᵥ corner (P.face i j) = value i

def localSupport (h : P.Support) (i : V) : (P.cycle i).Support where
  corner j := h.corner (P.face i j)
  center := h.value i
  adjacent j := h.value j
  centerEq := h.compatible i
  sideEq j := by
    constructor
    · rw [P.opposite j.val i (P.symm j.property)]
      exact h.compatible _ _
    · change P.p j ⬝ᵥ h.corner (P.face i (P.next i j)) = h.value j
      rw [← P.opposite i j j.property]
      exact h.compatible _ _

def weight (h : P.Support) (i j : V) (e : P.edge i j) : ℝ :=
  (P.cycle i).weight (P.localSupport h i) ⟨j,e⟩

omit [Fintype V] in
theorem weight_symm (h : P.Support) (i j : V) (e : P.edge i j) :
    P.weight h i j e = P.weight h j i (P.symm e) := by
  change ((h.corner (P.face i (P.next i ⟨j,e⟩))-h.corner (P.face i ⟨j,e⟩)) ⬝ᵥ _) / _ = _
  unfold weight PolarCycle.weight localSupport cycle
  simp only
  rw [← P.opposite i j e, ← P.opposite j i (P.symm e), ← cross_anticomm (P.p i) (P.p j)]
  simp only [dotProduct_neg, neg_dotProduct,neg_neg, sub_dotProduct]
  ring

def stress (h : P.Support) (i j : V) : ℝ := by
  classical
  exact (if j = i then (P.cycle i).diagonal (P.localSupport h i) else 0) +
    (if e : P.edge i j then P.weight h i j e else 0)

theorem stress_symm (h : P.Support) (i j : V) : P.stress h i j = P.stress h j i := by
  classical
  by_cases eq : j = i
  · subst j; rfl
  by_cases e : P.edge i j
  · simp [stress,eq,Ne.symm eq,e,P.symm e,P.weight_symm h i j e]
  · have e' : ¬ P.edge j i := fun hij => e (P.symm hij)
    simp [stress,eq,Ne.symm eq,e,e']

theorem off_edge (h : P.Support) {i j : V} (hne : i ≠ j) (he : ¬ P.edge i j) :
    P.stress h i j = 0 := by classical simp [stress,Ne.symm hne,he]

theorem rowAction {W : Type*} [AddCommGroup W] [Module ℝ W]
    (h : P.Support) (i : V) (w : V → W) :
    ∑ j, P.stress h i j • w j =
      (P.cycle i).diagonal (P.localSupport h i) • w i +
        ∑ j : {j // P.edge i j}, P.weight h i j j.property • w j := by
  classical
  simp only [stress,add_smul, Finset.sum_add_distrib,ite_smul,zero_smul]
  congr 1
  · simp
  · have term (j : V) : (if e : P.edge i j then P.weight h i j e else 0) • w j =
        if e : P.edge i j then P.weight h i j e • w j else 0 := by split <;> simp_all
    simp_rw [term]
    let f (j : V) := if e : P.edge i j then P.weight h i j e • w j else 0
    change ∑ j, f j = _
    rw [← Fintype.sum_subtype_add_sum_subtype (P.edge i) f]
    have pos (j : {j // P.edge i j}) : f j = P.weight h i j j.property • w j := dite_eq_left j.property
    have neg (j : {j // ¬ P.edge i j}) : f j = 0 := dite_eq_right j.property
    simp only [pos,neg,Finset.sum_const_zero,add_zero]

theorem equilibrium (h : P.Support) (i : V) : ∑ j, P.stress h i j • P.p j = 0 := by
  rw [P.rowAction]
  exact (P.cycle i).equilibrium (P.localSupport h i)

theorem polarization (h k : P.Support) (i : V) :
    ∑ j, P.stress h i j * k.value j = ∑ j, P.stress k i j * h.value j := by
  change ∑ j, P.stress h i j • k.value j = ∑ j, P.stress k i j • h.value j
  rw [P.rowAction,P.rowAction]
  exact (P.cycle i).action_comm (P.localSupport h i) (P.localSupport k i)

end PolarBoundary
end ProjectiveRigidity
