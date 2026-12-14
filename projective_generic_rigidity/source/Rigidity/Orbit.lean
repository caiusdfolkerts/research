module
public import Rigidity.Generic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section
namespace ProjectiveRigidity
open Filter Set
open scoped Topology

/-- A determinant witness anywhere in parameter space yields admissible
witnesses in every open neighborhood of the identity (§7). Coordinates can
index all entries of the homogeneous projective matrix. -/
theorem admissibleWitness {I : Type*} (p : MvPolynomial I ℝ)
    (identity witness : I → ℝ) (hw : MvPolynomial.eval witness p ≠ 0)
    (U : Set (I → ℝ)) (hU : IsOpen U) (hi : identity ∈ U) :
    ∃ g ∈ U, MvPolynomial.eval g p ≠ 0 := by
  classical
  let path (t : ℝ) (i : I) := identity i + t * (witness i - identity i)
  let q := p.eval₂ Polynomial.C (fun i => Polynomial.C (identity i) +
    Polynomial.X * Polynomial.C (witness i-identity i))
  have evalPath (t : ℝ) : q.eval t = MvPolynomial.eval (path t) p := by
    change Polynomial.evalRingHom t _ = _
    rw [MvPolynomial.hom_eval₂]
    have comp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext; simp
    simp [path, comp, MvPolynomial.eval₂_id]
  have hq : q.eval 1 ≠ 0 := by simpa [evalPath, path] using hw
  have continuousPath : Continuous path := by unfold path; fun_prop
  have start : path 0 ∈ U := by simpa [path] using hi
  have nearby : ∀ᶠ t in 𝓝[≠] (0 : ℝ), path t ∈ U :=
    mem_nhdsWithin_of_mem_nhds ((hU.preimage continuousPath).mem_nhds start)
  obtain ⟨t, ht, good⟩ := (nearby.and (nearIdentityWitness q hq)).exists
  exact ⟨path t, ht, (evalPath t) ▸ good⟩
end ProjectiveRigidity
