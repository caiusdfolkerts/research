module
public import Rigidity.Statements
public import Rigidity.Orbit
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open Set
variable {d : ℕ} {V F : Type*} [Fintype V] (P : Framework d V F)

theorem admissibleOpen : IsOpen {g | P.Admissible g} := by
  apply IsOpen.inter
  · exact isOpen_ne_fun continuous_id.matrix_det continuous_const
  · change IsOpen {g : HomMatrix d | ∀ i, 0 < P.denominator g i}
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    unfold denominator Matrix.mulVec dotProduct
    fun_prop

omit [Fintype V] in
theorem admissibleIdentity : P.Admissible 1 := by
  refine ⟨by simp, fun i => ?_⟩
  simp [denominator, homogeneous]

/-- The arbitrarily-near part of Theorem 1.1 follows from its polynomial
genericity conclusion, for the actual rigidity system in every dimension. -/
theorem orbitRigidNearIdentity (h : P.GenericOrbitRigidity)
    (U : Set (HomMatrix d)) (hU : IsOpen U) (h1 : (1 : HomMatrix d) ∈ U) :
    ∃ g ∈ U, P.Admissible g ∧ (P.projectiveImage g).nullity = (d+1).choose 2 := by
  obtain ⟨p,hp,cert⟩ := h
  have hw : ∃ w, MvPolynomial.eval w p ≠ 0 := by
    by_contra! hn
    exact hp (MvPolynomial.funext (by simpa using hn))
  obtain ⟨w,hw⟩ := hw
  let mat (v : Fin (d+1) × Fin (d+1) → ℝ) : HomMatrix d := fun i j => v (i,j)
  have hc : Continuous mat := continuous_pi fun i => continuous_pi fun j => continuous_apply (i,j)
  let e : Fin (d+1) × Fin (d+1) → ℝ := fun ij => (1 : HomMatrix d) ij.1 ij.2
  obtain ⟨x,hx,hpx⟩ := admissibleWitness p e w hw (mat ⁻¹' (U ∩ {g | P.Admissible g}))
    ((hU.inter P.admissibleOpen).preimage hc) ⟨h1,P.admissibleIdentity⟩
  exact ⟨mat x,hx.1,hx.2,cert _ hx.2 hpx⟩
end ProjectiveRigidity.Framework
