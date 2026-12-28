module
public import Rigidity.Perturbation

@[expose] public section
namespace ProjectiveRigidity
open Filter Module
open scoped Topology

/-- Injectivity of the perturbed pencil follows from a separating stress for
each nonzero limiting flex. The codomain can have arbitrary dimension. -/
theorem stressPerturbation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E →L[ℝ] F)
    (stress : ∀ u, A u = 0 → u ≠ 0 →
      ∃ s : Dual ℝ F, (∀ w, s (A w) = 0) ∧ s (B u) < 0) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 → ∀ u, A u + t • B u = 0 → u = 0 := by
  apply singularBlockPerturbation A B
  rintro u hu ⟨w,hw⟩
  by_contra h
  obtain ⟨s,ann,neg⟩ := stress u hu h
  change A w = B u at hw
  exact neg.ne (hw ▸ ann w)
end ProjectiveRigidity
