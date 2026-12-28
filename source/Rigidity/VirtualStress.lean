module
public import Rigidity.EdgeRotation
public import Rigidity.Equilibrium

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Matrix

/-- Boundary data of one polar facet. The normal of the adjacent facet along
side i is q i. Vertex i and its successor are the endpoints of that side. -/
structure PolarCycle (I : Type*) where
  next : Equiv.Perm I
  p : Vec3
  q : I → Vec3
  nonzero : p ⬝ᵥ p ≠ 0
  independent : ∀ i, (p ⨯₃ q i) ⬝ᵥ (p ⨯₃ q i) ≠ 0

namespace PolarCycle
variable {I : Type*} [Fintype I] (c : PolarCycle I)

structure Support where
  corner : I → Vec3
  center : ℝ
  adjacent : I → ℝ
  centerEq : ∀ i, c.p ⬝ᵥ corner i = center
  sideEq : ∀ i, c.q i ⬝ᵥ corner i = adjacent i ∧ c.q i ⬝ᵥ corner (c.next i) = adjacent i

/-- Signed virtual stress on a side. -/
def weight (h : c.Support) (i : I) : ℝ :=
  let n := c.p ⨯₃ c.q i
  ((h.corner (c.next i)-h.corner i) ⬝ᵥ n)/(n ⬝ᵥ n)

omit [Fintype I] in
theorem sideVector (h : c.Support) (i : I) :
    h.corner (c.next i)-h.corner i = c.weight h i • (c.p ⨯₃ c.q i) := by
  apply parallelAxis _ _ (c.independent i)
  simp [cross_cross_eq_smul_sub_smul, dotProduct_sub,h.centerEq,(h.sideEq i).1,(h.sideEq i).2]

def diagonal (h : c.Support) : ℝ := -(∑ i, c.weight h i * ((c.p ⬝ᵥ c.q i)/(c.p ⬝ᵥ c.p)))

theorem equilibrium (h : c.Support) :
    c.diagonal h • c.p + ∑ i, c.weight h i • c.q i = 0 :=
  virtualEquilibrium c.next c.p c.q h.corner (c.weight h) c.nonzero (c.sideVector h)

def action (h k : c.Support) : ℝ :=
  c.diagonal h*k.center + ∑ i, c.weight h i*k.adjacent i

/-- Polarization of the actual row with the computed weights and diagonal. -/
theorem action_comm (h k : c.Support) : c.action h k = c.action k h := by
  have expand (a b : c.Support) :
      c.action a b = ∑ i, c.weight a i * (b.adjacent i -
        ((c.p ⬝ᵥ c.q i)/(c.p ⬝ᵥ c.p))*b.center) := by
    simp only [action,diagonal,neg_mul,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,mul_assoc]
    abel
  rw [expand, expand]
  exact compatiblePolarization c.next c.p c.q h.corner k.corner (c.weight h) (c.weight k)
    h.adjacent k.adjacent h.center k.center c.nonzero (c.sideVector h) (c.sideVector k)
    h.centerEq k.centerEq h.sideEq k.sideEq

end PolarCycle
end ProjectiveRigidity
