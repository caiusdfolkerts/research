module
public import Rigidity.RankLocus
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
open MvPolynomial
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

abbrev Rows :=
  ({ij : V × V // P.edge ij.1 ij.2} → ℝ) × ({fi : F × V // P.incident fi.1 fi.2} → ℝ) × (F → ℝ)

def constraints (p : V → Space d) (a : F → Space d) : Velocities d V F →ₗ[ℝ] P.Rows where
  toFun v :=
    (fun e =>
       let (i,j) := e.val
       ⟪p i - p j, v.1 i - v.1 j⟫,
     fun e =>
       let (f,i) := e.val
       ⟪a f, v.1 i - v.1 (P.root f)⟫ + ⟪v.2 f, p i - p (P.root f)⟫,
     fun f => ⟪a f, v.2 f⟫)
  map_add' := by
    intro u v
    ext <;> simp [add_sub_add_comm, inner_add_left, inner_add_right]
    ring
  map_smul' := by
    intro r v
    ext <;> simp [← smul_sub, real_inner_smul_left, real_inner_smul_right, mul_add]

theorem constraints_ker : (P.constraints P.p P.a).ker = P.motions := by
  ext v
  simp [LinearMap.mem_ker, constraints, motions, IsMotion, funext_iff, Subtype.forall, Prod.forall]

def coordinateOperator : (Coordinates d V F → ℝ) →ₗ[ℝ] Velocities d V F →ₗ[ℝ] P.Rows where
  toFun x := P.constraints (P.atCoordinates x).p (P.atCoordinates x).a
  map_add' := by
    intro x y
    have add (i : V ⊕ F) :
        (WithLp.toLp 2 fun k => x (i,k) + y (i,k) : Space d) =
          (WithLp.toLp 2 fun k => x (i,k)) + (WithLp.toLp 2 fun k => y (i,k)) := rfl
    apply LinearMap.ext
    intro v
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun f => ?_))
    all_goals
      simp [constraints, atCoordinates, add, add_sub_add_comm, inner_add_left, inner_add_right]
    ring
  map_smul' := by
    intro r x
    have scale (i : V ⊕ F) :
        (WithLp.toLp 2 fun k => r * x (i,k) : Space d) =
          r • (WithLp.toLp 2 fun k => x (i,k) : Space d) := rfl
    apply LinearMap.ext
    intro v
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun f => ?_))
    all_goals
      simp [constraints, atCoordinates, scale, ← smul_sub, real_inner_smul_left, real_inner_smul_right, mul_add]

variable [Fintype V] [Fintype F]

theorem nullityMinor (x : Coordinates d V F → ℝ) :
    ∃ p : MvPolynomial (Coordinates d V F) ℝ, eval x p ≠ 0 ∧
      ∀ y, eval y p ≠ 0 → (P.atCoordinates y).nullity ≤ (P.atCoordinates x).nullity := by
  have eq (y : Coordinates d V F → ℝ) :
      (P.coordinateOperator y).ker = (P.atCoordinates y).motions :=
    (P.atCoordinates y).constraints_ker
  have dim (y : Coordinates d V F → ℝ) :
      Module.finrank ℝ (P.coordinateOperator y).ker = (P.atCoordinates y).nullity := by
    rw [eq]; rfl
  simpa only [dim] using kernelMinor P.coordinateOperator x

theorem genericComponent_of_rigidClosure (k : ℕ)
    (dense : P.componentLocus = realZariskiClosure
      {x | (P.atCoordinates x).ConvexRealization ∧ (P.atCoordinates x).nullity = k}) :
    P.GenericComponentNullity k := by
  apply P.genericComponent_of_dense k dense
  · intro x hx
    rw [dense] at hx
    obtain ⟨p,hp,cert⟩ := P.nullityMinor x
    by_contra hn
    apply hp
    apply hx p
    intro y hy
    by_contra hpy
    exact hn (hy.2 ▸ cert y hpy)
  · intro x h
    rw [← h]
    exact P.nullityMinor x

/-- Euclidean approximation by rigid realizations suffices, even at points
belonging to several real algebraic components. -/
theorem genericComponent_of_approximation (k : ℕ)
    (approx : ∀ x, (P.atCoordinates x).ConvexRealization →
      ∀ U : Set (Coordinates d V F → ℝ), IsOpen U → x ∈ U →
        ∃ y ∈ U, (P.atCoordinates y).ConvexRealization ∧ (P.atCoordinates y).nullity = k) :
    P.GenericComponentNullity k := by
  apply P.genericComponent_of_rigidClosure
  apply Set.Subset.antisymm
  · intro z hz p hp
    apply hz p
    intro x hx
    by_contra hn
    obtain ⟨y,hy,hr⟩ := approx x hx {y | eval y p ≠ 0}
      (isOpen_ne_fun p.continuous_eval continuous_const) hn
    exact hy (hp y hr)
  · exact realClosure_mono (fun _ hx => hx.1)

end ProjectiveRigidity.Framework
