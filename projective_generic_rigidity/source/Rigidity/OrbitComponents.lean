module
public import Rigidity.Admissible
public import Rigidity.MotionRank

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace Topology
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

def coordinates : Coordinates d V F → ℝ
  | (.inl i,k) => P.p i k
  | (.inr f,k) => P.a f k

theorem image_identity (h : P.ConvexRealization) :
    P.projectiveImage 1 = P := by
  have unit (f : F) := (h.2.2.2.2.2.1 f).1
  simp [projectiveImage, denominator, homogeneous, unit]

theorem image_continuousAt (h : P.ConvexRealization) :
    ContinuousAt (fun g => (P.projectiveImage g).coordinates) 1 := by
  have inv : ContinuousAt (fun g : HomMatrix d => g⁻¹) 1 := by
    apply continuousAt_matrix_inv
    simp only [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  apply continuousAt_pi.mpr
  rintro ⟨i|f,k⟩
  · change ContinuousAt (fun g : HomMatrix d =>
      g.mulVec (P.homogeneous i) k.castSucc / P.denominator g i) 1
    have c (j : Fin (d+1)) : Continuous (fun g : HomMatrix d => g.mulVec (P.homogeneous i) j) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    exact (c k.castSucc).continuousAt.div (c (Fin.last d)).continuousAt
      (P.admissibleIdentity.2 i).ne'
  · let form : Fin (d+1) → ℝ :=
      Fin.snoc (fun j => P.a f j) (-⟪P.a f,P.p (P.root f)⟫)
    let n (g : HomMatrix d) : Space d :=
      WithLp.toLp 2 fun j => g⁻¹.transpose.mulVec form j.castSucc
    have nid : n 1 = P.a f := by ext; simp [n, form]
    have hn : ContinuousAt n 1 := by
      have c : Continuous (fun g : HomMatrix d => (WithLp.toLp 2 fun j : Fin d =>
          g.transpose.mulVec form j.castSucc : Space d)) := by
        unfold Matrix.mulVec dotProduct
        simp only [Matrix.transpose_apply]
        fun_prop
      exact c.continuousAt.comp inv
    have nz : ‖n 1‖ ≠ 0 := by rw [nid, (h.2.2.2.2.2.1 f).1]; exact one_ne_zero
    change ContinuousAt (fun g => ‖n g‖⁻¹ * n g k) 1
    exact (hn.norm.inv₀ nz).mul (by fun_prop)

theorem component_of_orbit [Fintype V] [Fintype F]
    (orbit : ∀ Q : Framework d V F, Q.ConvexRealization → Q.GenericOrbitRigidity)
    (preserve : ∀ Q : Framework d V F, Q.ConvexRealization →
      ∀ g, Q.Admissible g → (Q.projectiveImage g).ConvexRealization) :
    P.GenericComponentNullity ((d+1).choose 2) := by
  apply P.genericComponent_of_approximation
  intro x hx U hU hxu
  let Q := P.atCoordinates x
  have eq : Q.coordinates = x := by
    funext ij
    rcases ij with ⟨i|f,k⟩ <;> rfl
  have mem : (Q.projectiveImage 1).coordinates ∈ U := by
    rwa [Q.image_identity hx, eq]
  obtain ⟨W,hw,ho,h1⟩ := mem_nhds_iff.mp
    ((Q.image_continuousAt hx).preimage_mem_nhds (hU.mem_nhds mem))
  obtain ⟨g,hg,ha,hr⟩ := Q.orbitRigidNearIdentity (orbit Q hx) W ho h1
  refine ⟨(Q.projectiveImage g).coordinates, hw hg, ?_⟩
  have recover : P.atCoordinates (Q.projectiveImage g).coordinates = Q.projectiveImage g := rfl
  rw [recover]
  exact ⟨preserve Q hx g ha, hr⟩

end ProjectiveRigidity.Framework
