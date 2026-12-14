module
public import Rigidity.SupportLift
public import Rigidity.RankOne
public import Rigidity.System

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.PolarBoundary
open Matrix
open scoped RealInnerProductSpace
variable {V F : Type*} [Fintype V] (P : PolarBoundary V F)

/-- The radial translation conclusion of (4.1) for the assembled virtual
stress system. Its only stress-theoretic input is the equality case for the
original polar Hessian; the virtual stress is constructed from compatibility. -/
theorem coneRepresentative
    (ones : P.Support) (hone : ∀ i, ones.value i = 1) (u : V → Space 3)
    (bar : ∀ i j, P.edge i j →
      ⟪WithLp.toLp 2 (P.p i) - WithLp.toLp 2 (P.p j), u i - u j⟫ = 0)
    (hCompat : ∀ f (l : P.labels f → ℝ), ∑ i, l i • P.p i.val = 0 →
      ∑ i, l i*⟪WithLp.toLp 2 (P.p i.val),u i.val⟫ = 0)
    (spectrum : ∀ z : V → ℝ, (∑ i, (∑ j, P.stress ones i j)*z i) = 0 →
      (∑ i, (∑ j, P.stress ones i j*z j)*z i) = 0 →
        ∃ t : Space 3, ∀ i, z i = ⟪WithLp.toLp 2 (P.p i),t⟫) :
    ∃ t : Space 3, (∀ i, ⟪WithLp.toLp 2 (P.p i),u i - t⟫ = 0) ∧
      ∀ i j, P.edge i j →
        ⟪WithLp.toLp 2 (P.p i) - WithLp.toLp 2 (P.p j),(u i-t)-(u j-t)⟫ = 0 := by
  obtain ⟨z,hz⟩ := P.liftSupport (fun i => ⟪WithLp.toLp 2 (P.p i),u i⟫) hCompat
  have eqm (a : P.Support) (i : V) :
      ∑ j, P.stress a i j • WithLp.toLp 2 (P.p j) = (0 : Space 3) := by
    apply (WithLp.linearEquiv 2 ℝ Vec3).injective
    simpa using P.equilibrium a i
  have supp (a : P.Support) (i j : V) (hne : i ≠ j) (he : P.stress a i j ≠ 0) :
      P.edge i j := by
    by_contra h
    exact he (P.off_edge a hne h)
  apply rankOneTranslation (fun i => WithLp.toLp 2 (P.p i)) u
    (P.stress ones) (P.stress z) P.edge bar (P.stress_symm ones) (P.stress_symm z)
    (eqm ones) (eqm z) (supp ones) (supp z) _ spectrum
  intro i
  simpa [hone,hz] using P.polarization z ones i

end ProjectiveRigidity.PolarBoundary
