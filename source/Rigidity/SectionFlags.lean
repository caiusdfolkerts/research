module
public import Rigidity.LinkKernel

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face}

/-- The interval from S up to W has rank three. The intermediate
faces form a polygon with vertices of rank one and edges of rank two. -/
abbrev Third (S : P.Face) := {W : P.Face // S ≤ W ∧ rank W = rank S + 3}
abbrev Node (W : Third S) := {i : Link S // i.val ≤ W.val}
abbrev Side {W : Third S} (i : Node W) := {U : Link i.val.val // U.val ≤ W.val}

def thirdOf (i : Link S) (U : Link i.val) (T : Link U.val) : Third S :=
  ⟨T.val,i.property.1.trans (U.property.1.trans T.property.1),third_rank i U T⟩
def nodeOf (i : Link S) (U : Link i.val) (T : Link U.val) : Node (thirdOf i U T) :=
  ⟨i,U.property.1.trans T.property.1⟩
def sideOf (i : Link S) (U : Link i.val) (T : Link U.val) : Side (nodeOf i U T) :=
  ⟨U,T.property.1⟩

variable {W : Third S}

def peak {i : Node W} (e : Side i) : Link e.val.val :=
  ⟨W.val,e.property,by rw [W.property.2,e.val.property.2,i.val.property.2]⟩

theorem third_dim (W : Third S) : 3 ≤ dim S := by
  have := rank_dim S
  have := rank_dim W.val
  have := W.property.2
  omega

variable [Fintype V]

theorem node_nonempty (W : Third S) : Nonempty (Node W) := by
  have lt : S < W.val := lt_of_le_of_ne W.property.1 (fun h => by
    have := W.property.2; have hr := congrArg rank h; omega)
  obtain ⟨i,hi⟩ := link_below lt
  exact ⟨⟨i,hi⟩⟩

theorem side_nonempty (i : Node W) : Nonempty (Side i) := by
  have lt : i.val.val < W.val := lt_of_le_of_ne i.property (fun h => by
    have := i.val.property.2; rw [h,W.property.2] at this; omega)
  obtain ⟨U,hU⟩ := link_below lt
  exact ⟨⟨U,hU⟩⟩

variable (i : Node W) (e : Side i)

def across : Node W := ⟨other i.val e.val,(other_le i.val e.val).trans e.property⟩
def returning : Side (across i e) := ⟨back i.val e.val,e.property⟩
def turn : Side i := ⟨other e.val (peak e),other_le _ _⟩

theorem across_ne : across i e ≠ i := fun h => other_ne i.val e.val (congrArg Subtype.val h)
theorem turn_ne : turn i e ≠ e := fun h => other_ne e.val (peak e) (congrArg Subtype.val h)

@[simp] theorem across_return : across (across i e) (returning i e) = i :=
  Subtype.ext (other_back i.val e.val)

theorem side_pair : Finset.univ = {e,turn i e} := by
  ext u
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact (intermediate e.val (peak e) u.property).imp (fun h => Subtype.ext h)
    (fun h => Subtype.ext h)

theorem section_connected (B : Node W → Prop) (st : ∃ i, B i)
    (step : ∀ i, B i → ∀ e : Side i, B (across i e)) (k : Node W) : B k := by
  obtain ⟨r,hr⟩ := st
  let D (T : P.Face) := T ≤ W.val
  let C (j : Link S) := ∃ h : D j.val, B ⟨j,h⟩
  have reg : Region D := .inr ⟨W.val,fun _ => Iff.rfl⟩
  have start : ∃ j, D j.val ∧ C j := ⟨r.val,r.property,r.property,hr⟩
  have next (j : Link S) (_ : D j.val) (hj : C j) (U : Link j.val) (hU : D U.val) :
      C (other j U) := by
    obtain ⟨h,hj⟩ := hj
    exact ⟨(other_le j U).trans hU,step ⟨j,h⟩ hj ⟨U,hU⟩⟩
  obtain ⟨_,hk⟩ := propagate (le_trans (by decide : 2 ≤ 3) (third_dim W)) reg C start next
    k.val k.property
  exact hk

abbrev Darts (W : Third S) := Σ i : Node W, Side i
def reverseDart (a : Darts W) : Darts W := ⟨across a.1 a.2,returning a.1 a.2⟩

omit [Fintype V] in
theorem dart_ext {a b : Darts W} (h : a.1 = b.1) (e : a.2.val.val = b.2.val.val) : a = b := by
  obtain ⟨i,U⟩ := a
  obtain ⟨j,R⟩ := b
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext e))

theorem reverseDart_involutive : Function.Involutive (reverseDart (W := W)) := by
  rintro ⟨i,u⟩
  exact dart_ext (across_return i u) rfl

theorem sum_darts {A : Type*} [AddCommMonoid A] (W : Third S)
    (f : ∀ i : Node W, Side i → A) :
    (∑ i, ∑ e, f (across i e) (returning i e)) = ∑ i, ∑ e, f i e := by
  have eq := Equiv.sum_comp (reverseDart_involutive (W := W)).toPerm
    (fun a : Darts W => f a.1 a.2)
  simp only [Fintype.sum_sigma] at eq
  exact eq


abbrev Chains (S : P.Face) := Σ i : Link S, Σ U : Link i.val, Link U.val

def regroup (S : P.Face) : Chains S ≃ Σ W : Third S, Darts W where
  toFun a := ⟨thirdOf a.1 a.2.1 a.2.2,nodeOf a.1 a.2.1 a.2.2,sideOf a.1 a.2.1 a.2.2⟩
  invFun a := ⟨a.2.1.val,a.2.2.val,peak a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_sections {A : Type*} [AddCommMonoid A] (S : P.Face)
    (f : ∀ i : Link S, ∀ U : Link i.val, Link U.val → A) :
    (∑ i, ∑ U, ∑ T, f i U T) =
      ∑ W : Third S, ∑ i : Node W, ∑ e : Side i, f i.val e.val (peak e) := by
  have eq := Equiv.sum_comp (regroup S).symm (fun a : Chains S => f a.1 a.2.1 a.2.2)
  simp only [Fintype.sum_sigma] at eq
  exact eq.symm

end ProjectiveRigidity.Polytope
