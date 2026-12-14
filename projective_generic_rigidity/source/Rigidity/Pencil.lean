module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Rigidity.Transport
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Homogeneous
open Module LinearMap
variable {K : Type*} [Field K]
variable {E V F : Type*} [AddCommGroup E] [Module K E] [Fintype V]
variable (x : V → E) (edge : V → V → Prop)

/-- Fixed homogeneous space before the quotient in (2.1). -/
def bars : Submodule K (V → Dual K E) where
  carrier := {a | (∀ i, a i (x i) = 0) ∧ ∀ i j, edge i j → a i (x j) + a j (x i) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    refine ⟨fun i => by simp [ha,hb], fun i j h => ?_⟩
    simp only [Pi.add_apply, add_apply]
    rw [add_add_add_comm, ea i j h, eb i j h, add_zero]
  smul_mem' := by
    rintro t a ⟨ha,ea⟩
    exact ⟨fun i => by simp [ha], fun i j h => by simp [← mul_add, ea i j h]⟩

/-- Infinitesimal trivial motions are evaluations of alternating forms. -/
def trivial : Submodule K (bars (K := K) x edge) where
  carrier := {a | ∃ form : E →ₗ[K] Dual K E, (∀ y, form y y = 0) ∧ ∀ i, a.val i = form (x i)}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨K,hK,h⟩ ⟨L,hL,j⟩
    exact ⟨K+L, fun y => by simp [hK,hL], fun i => by simp [h,j]⟩
  smul_mem' := by
    rintro t a ⟨K,hK,h⟩
    exact ⟨t • K, fun y => by simp [hK], fun i => by simp [h]⟩

variable (incident : F → V → Prop)

/-- Affine dependencies in one facet, extended by zero to all labels. -/
def dependencies (f : F) : Submodule K (V → K) where
  carrier := {l | (∀ i, ¬ incident f i → l i = 0) ∧ ∑ i, l i • x i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨fun i h => by simp [ha i h,hb i h], by simp [add_smul,Finset.sum_add_distrib,ea,eb]⟩
  smul_mem' := by
    rintro t a ⟨ha,ea⟩
    exact ⟨fun i h => by simp [ha i h], by simp [mul_smul,← Finset.smul_sum,ea]⟩

variable (normal : F → Dual K E)

def row (B : Dual K E →ₗ[K] E) (a : bars (K := K) x edge) (f : F) :
    Dual K (dependencies (K := K) x incident f) where
  toFun l := ∑ i, l.val i * normal f (B (a.val i))
  map_add' l k := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' t l := by simp [mul_assoc, Finset.mul_sum]

def rows (B : Dual K E →ₗ[K] E) :
    bars (K := K) x edge →ₗ[K] (∀ f, Dual K (dependencies (K := K) x incident f)) where
  toFun a := row x edge incident normal B a
  map_add' a b := by ext f l; simp [row,mul_add,Finset.sum_add_distrib]
  map_smul' t a := by ext f l; simp [row,Finset.mul_sum,mul_left_comm]

theorem trivial_le_kernel (B : Dual K E →ₗ[K] E) :
    trivial (K := K) x edge ≤ ker (rows x edge incident normal B) := by
  rintro a ⟨K,_,h⟩
  apply LinearMap.mem_ker.mpr
  ext f l
  change (∑ i, l.val i * normal f (B (a.val i))) = 0
  simp_rw [h]
  have dep := congrArg (fun z => normal f (B (K z))) l.property.2
  simpa using dep

/-- Two representatives differ by evaluation of one alternating form. -/
def motionSetoid : Setoid (bars (K := K) x edge) where
  r a b := ∃ L : E →ₗ[K] Dual K E, (∀ y, L y y = 0) ∧
    ∀ i y, a.val i y = b.val i y + L (x i) y
  iseqv := {
    refl := fun a => ⟨0, by simp, by simp⟩
    symm := by
      rintro a b ⟨L,hL,h⟩
      refine ⟨-L,fun y => by simp [hL],fun i y => ?_⟩
      simp only [h i y, LinearMap.neg_apply]
      abel
    trans := by
      rintro a b c ⟨L,hL,h⟩ ⟨M,hM,k⟩
      refine ⟨M+L,fun y => by simp [hL,hM],fun i y => ?_⟩
      rw [h,k]
      simp [add_assoc] }

abbrev MotionClass := Quotient (motionSetoid (K := K) x edge)

def classOf (a : bars (K := K) x edge) : MotionClass (K := K) x edge := Quotient.mk _ a

theorem rows_respect (B : Dual K E →ₗ[K] E) (a b : bars (K := K) x edge)
    (h : (motionSetoid (K := K) x edge).r a b) :
    rows x edge incident normal B a = rows x edge incident normal B b := by
  obtain ⟨L,_,hL⟩ := h
  have each (i : V) : a.val i = b.val i + L (x i) := by ext y; exact hL i y
  ext f l
  change (∑ i, l.val i * normal f (B (a.val i))) = ∑ i, l.val i * normal f (B (b.val i))
  have dep := congrArg (fun z => normal f (B (L z))) l.property.2
  have vanishes : (∑ i, l.val i * normal f (B (L (x i)))) = 0 := by simpa using dep
  simp [each,mul_add,Finset.sum_add_distrib,vanishes]

/-- C(B) on the fixed quotient H/T, with values in the dual facet-dependence spaces. -/
def pencil (B : Dual K E →ₗ[K] E) :
    MotionClass (K := K) x edge → ∀ f, Dual K (dependencies (K := K) x incident f) :=
  Quotient.lift (s := motionSetoid (K := K) x edge)
    (fun a => rows x edge incident normal B a) (fun a b h => rows_respect x edge incident normal B a b h)

theorem pencil_apply (B : Dual K E →ₗ[K] E) (a : bars (K := K) x edge) (f : F)
    (l : dependencies (K := K) x incident f) :
    pencil x edge incident normal B (classOf x edge a) f l =
      ∑ i, l.val i * normal f (B (a.val i)) := rfl

theorem pencil_add (B : Dual K E →ₗ[K] E) (a b : bars (K := K) x edge) :
    pencil x edge incident normal B (classOf x edge (a+b)) =
      pencil x edge incident normal B (classOf x edge a) + pencil x edge incident normal B (classOf x edge b) :=
  (rows x edge incident normal B).map_add a b

theorem pencil_smul (B : Dual K E →ₗ[K] E) (t : K) (a : bars (K := K) x edge) :
    pencil x edge incident normal B (classOf x edge (t • a)) =
      t • pencil x edge incident normal B (classOf x edge a) :=
  (rows x edge incident normal B).map_smul t a

/-- Rank-one symmetric form qqᵀ acting on covectors. -/
def rankOne (q : E) : Dual K E →ₗ[K] E where
  toFun a := a q • q
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [mul_smul]

/-- At the limiting rank-one form, the pencil tests exactly the affine
compatibility of the scalar radial values, as in (4.1). -/
theorem rankOneKernel (q : E) (hn : ∀ f, normal f q ≠ 0) (a : bars (K := K) x edge) :
    pencil x edge incident normal (rankOne q) (classOf x edge a) = 0 ↔
      ∀ f (l : dependencies (K := K) x incident f), ∑ i, l.val i * a.val i q = 0 := by
  have eval (f : F) (l : dependencies (K := K) x incident f) :
      pencil x edge incident normal (rankOne q) (classOf x edge a) f l =
        (∑ i, l.val i * a.val i q) * normal f q := by
    simp [pencil_apply,rankOne,Finset.sum_mul,mul_assoc]
  constructor
  · intro h f l
    have hz := congrArg (fun z : ∀ f, Dual K (dependencies (K := K) x incident f) => z f l)
      h
    change pencil x edge incident normal (rankOne q) (classOf x edge a) f l = 0 at hz
    exact (mul_eq_zero.mp ((eval f l).symm.trans hz)).resolve_right (hn f)
  · intro h
    ext f l
    rw [eval,h,zero_mul]
    rfl

end ProjectiveRigidity.Homogeneous
