module
public import Rigidity.Chart
public import Rigidity.EuclideanMotions
public import Rigidity.Stress

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*}

def BarField (p u : V → Space d) (edge : V → V → Prop) : Prop :=
  ∀ i j, edge i j → ⟪p i - p j,u i - u j⟫ = 0

def ConeField (p u : V → Space d) (edge : V → V → Prop) : Prop :=
  BarField p u edge ∧ ∀ i, ⟪p i,u i⟫ = 0

/-- Linear data on each support-one facet. The representing vectors can
be chosen independently on the different facets. -/
def FacetLinear (p : V → Space d) (inc : F → V → Prop) (x : F → V → ℝ) : Prop :=
  ∀ f, ∃ y : Space d, ∀ i, inc f i → x f i = ⟪p i,y⟫

variable [Fintype V]

def stressAction (M : V → V → ℝ) (u : V → Space d) (i : V) :=
  ∑ j, M i j • u j

def energy (M : V → V → ℝ) (z : V → ℝ) := ∑ i, (∑ j, M i j * z j) * z i

def balanced (M : V → V → ℝ) (z : V → ℝ) : Prop :=
  ∑ i, (∑ j, M i j) * z i = 0

/-- The polar form and the two work identities needed by the singular
perturbation. The second identity tests the coned field against variations
of the facet equations, allowing a common height correction at each vertex. -/
structure PolarCertificate (p : V → Space d) (a : F → Space d)
    (edge : V → V → Prop) (inc : F → V → Prop) where
  M : V → V → ℝ
  symm : ∀ i j, M i j = M j i
  support : ∀ i j, M i j ≠ 0 → i = j ∨ edge i j
  equilibrium : ∀ i, stressAction M p i = 0
  nonpositive : ∀ z, balanced M z → energy M z ≤ 0
  radical : ∀ z, balanced M z → energy M z = 0 → ∃ t : Space d, ∀ i, z i = ⟪p i,t⟫
  star_span : ∀ i (x : Space d), (∀ j, i = j ∨ edge i j → ⟪x,p j⟫ = 0) → x = 0
  plane : ∀ f i, inc f i → ⟪p i,a f⟫ = 1
  radial : ∀ u, BarField p u edge →
    FacetLinear p inc (fun _ i => ⟪p i,u i⟫) → energy M (fun i => ⟪p i,u i⟫) = 0
  angular : ∀ u, ConeField p u edge → ∀ (q : V → Space d) (b : V → ℝ),
    FacetLinear p inc (fun f i => ⟪a f,q i⟫ - b i) →
    ∑ i, ⟪stressAction M u i,q i⟫ = 0

namespace PolarCertificate
variable {p : V → Space d} {a : F → Space d} {edge : V → V → Prop} {inc : F → V → Prop}
    (C : PolarCertificate p a edge inc)
include C

theorem removeTranslation (u : V → Space d) (hu : BarField p u edge)
    (linear : FacetLinear p inc (fun _ i => ⟪p i,u i⟫)) :
    ∃ t, ConeField p (fun i => u i - t) edge := by
  have work : balanced C.M (fun i => ⟪p i,u i⟫) := by
    apply stressWork p u C.M C.symm C.equilibrium
    intro i j h
    rcases C.support i j h with rfl | e
    · simp
    · exact hu i j e
  obtain ⟨t,ht⟩ := C.radical _ work (C.radial u hu linear)
  exact ⟨t, (fun i j e => by simpa using hu i j e), fun i => by
    rw [inner_sub_right, ht i, sub_self]⟩

theorem cone_balance (u : V → Space d) (hu : ConeField p u edge) (x : Space d) :
    balanced C.M (fun i => ⟪u i,x⟫) := by
  have work := C.angular u hu (fun _ => x) 0 (fun f =>
    ⟨⟪a f,x⟫ • a f, fun i e => by rw [real_inner_smul_right, C.plane f i e]; simp⟩)
  simp only [stressAction, sum_inner, real_inner_smul_left] at work
  rw [Finset.sum_comm] at work
  unfold balanced
  simp only [Finset.sum_mul]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [C.symm i j]).trans work

theorem cone_tangent (u : V → Space d) (hu : ConeField p u edge) (i : V) :
    ⟪p i,stressAction C.M u i⟫ = 0 := by
  have zero := congrArg (fun x => ⟪x,u i⟫) (C.equilibrium i)
  simp only [stressAction, sum_inner, real_inner_smul_left, inner_zero_left] at zero
  unfold stressAction
  rw [inner_sum]
  apply Eq.trans _ (show -(∑ j, C.M i j * ⟪p j,u i⟫) = 0 by rw [zero,neg_zero])
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right]
  by_cases h : C.M i j = 0
  · simp [h]
  rcases C.support i j h with rfl | e
  · simp [hu.2]
  have hb := hu.1 i j e
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hu.2, hu.2] at hb
  rw [show ⟪p i,u j⟫ = -⟪p j,u i⟫ by linarith, mul_neg]

theorem column_linear (u : V → Space d) (hu : ConeField p u edge)
    (h : Axis d) (zero : ∑ i, ⟪stressAction C.M u i,h.proj (u i)⟫ = 0)
    (x : Space d) (hx : ⟪h.e,x⟫ = 0) :
    ∃ t : Space d, ∀ i, ⟪u i,x⟫ = ⟪p i,t⟫ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let z (k : Fin d) (i : V) := ⟪u i,h.proj (b k)⟫
  have neg (k : Fin d) : energy C.M (z k) ≤ 0 :=
    C.nonpositive _ (C.cone_balance u hu _)
  have total : ∑ k, energy C.M (z k) = 0 := by
    unfold energy
    rw [Finset.sum_comm]
    apply Eq.trans _ zero
    apply Finset.sum_congr rfl
    intro i _
    rw [← h.paired, ← b.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_comm (h.proj (u i)) (b k), h.symmetric, h.symmetric]
    simp only [stressAction, sum_inner, real_inner_smul_left, z]
  have eq (k : Fin d) : energy C.M (z k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => neg j)).mp total k (Finset.mem_univ _)
  choose t ht using fun k => C.radical _ (C.cone_balance u hu (h.proj (b k))) (eq k)
  refine ⟨∑ k, ⟪b k,x⟫ • t k, fun i => ?_⟩
  have proj : h.proj x = x := by rw [h.proj_apply, hx, zero_smul, sub_zero]
  calc
    _ = ⟪h.proj (u i),x⟫ := by rw [h.symmetric,proj]
    _ = _ := by
      rw [← b.sum_inner_mul_inner, inner_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [real_inner_smul_right, h.symmetric, ht k i, mul_comm]

theorem cone_stress_zero (u : V → Space d) (hu : ConeField p u edge)
    (h : Axis d) (avoid : ∀ i, ⟪h.e,p i⟫ ≠ 0)
    (zero : ∑ i, ⟪stressAction C.M u i,h.proj (u i)⟫ = 0) :
    ∀ i, stressAction C.M u i = 0 := by
  intro i
  let w := stressAction C.M u i
  obtain ⟨t,ht⟩ := C.column_linear u hu h zero (h.proj w) (h.orth w)
  have perp : ⟪w,h.proj w⟫ = 0 := by
    change ⟪∑ j, C.M i j • u j,h.proj w⟫ = 0
    simp only [sum_inner, real_inner_smul_left, ht]
    simpa only [stressAction, sum_inner, real_inner_smul_left, inner_zero_left] using
      congrArg (fun x => ⟪x,t⟫) (C.equilibrium i)
  have pw : h.proj w = 0 := inner_self_eq_zero.mp ((h.paired _ _).trans perp)
  have he := h.decompose w
  rw [pw, zero_add] at he
  have tan : ⟪p i,w⟫ = 0 := C.cone_tangent u hu i
  rw [← he, real_inner_smul_right, real_inner_comm h.e (p i)] at tan
  exact he.symm.trans (by rw [(mul_eq_zero.mp tan).resolve_right (avoid i), zero_smul])

variable [Nonempty V]

/-- Annihilation of the coned field by the stress linearizes every column.
The equations at a vertex and its neighbors make the resulting map skew. -/
theorem cone_rotation (u : V → Space d) (hu : ConeField p u edge)
    (zero : ∀ i, stressAction C.M u i = 0) :
    ∃ c : RotationData d, ∀ i, u i = rotation c (p i) := by
  have rep (x : Space d) : ∃ t, ∀ i, ⟪u i,x⟫ = ⟪p i,t⟫ := by
    apply C.radical _ (C.cone_balance u hu x)
    apply Finset.sum_eq_zero
    intro i _
    have eq := congrArg (fun w => ⟪w,x⟫) (zero i)
    simp only [stressAction, sum_inner, real_inner_smul_left, inner_zero_left] at eq
    exact mul_eq_zero_of_left eq _
  choose t ht using rep
  have extp {x y : Space d} (he : ∀ i, ⟪p i,x⟫ = ⟪p i,y⟫) : x = y := by
    apply sub_eq_zero.mp
    apply C.star_span (Classical.choice ‹Nonempty V›)
    intro j _
    rw [real_inner_comm, inner_sub_right, he, sub_self]
  let B : Module.End ℝ (Space d) :=
    { toFun := fun x => -t x
      map_add' := by
        intro x y
        apply extp
        intro i
        simp only [inner_neg_right, inner_add_right, ← ht, neg_add]
      map_smul' := by
        intro r x
        apply extp
        intro i
        simp only [inner_neg_right, real_inner_smul_right, ← ht, mul_neg, RingHom.id_apply] }
  have eq (i : V) : u i = B (p i) := by
    change u i = -t (p i)
    apply eq_neg_iff_add_eq_zero.mpr
    apply C.star_span i
    intro j hj
    rw [inner_add_left, real_inner_comm (p j) (t (p i)), ← ht]
    rcases hj with rfl | e
    · rw [real_inner_comm, hu.2, zero_add]
    · have h := hu.1 i j e
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hu.2, hu.2] at h
      rw [real_inner_comm (p j), real_inner_comm (p i)]
      linarith
  have skew (x y : Space d) : ⟪B x,y⟫ = -⟪x,B y⟫ := by
    have ad : B.adjoint y = -B y := by
      apply extp
      intro i
      rw [LinearMap.adjoint_inner_right, ← eq, ht]
      change _ = ⟪p i,- -t y⟫
      rw [neg_neg]
    rw [← LinearMap.adjoint_inner_right, ad, inner_neg_right]
  obtain ⟨c,hc⟩ := rotation_of_skew B skew
  exact ⟨c, by rw [hc]; exact eq⟩

end PolarCertificate
end ProjectiveRigidity
