module

public import HeineShephard.Curvature.CurvatureTrace
public import HeineShephard.Curvature.Moments

/-!
# The harmonic pairing formula for smooth averages

The curvature trace is diagonal in harmonic degree. Orthogonality
therefore transfers it from the support function to a test harmonic.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory MvPolynomial

variable {d l m : ℕ} {p q : MvPolynomial (Fin d) ℝ}

def TracePairing (p : MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ (l : ℕ) (q : MvPolynomial (Fin d) ℝ), q ∈ harmonicSubmodule (Fin d) ℝ l →
    (∫ u, sphereEval q u * traceValue p u ∂σ d) =
      (traceFactor d l : ℝ) * ∫ u, sphereEval q u * sphereEval p u ∂σ d

theorem TracePairing.harmonic (hp : p ∈ harmonicSubmodule (Fin d) ℝ m) :
    TracePairing p := by
  intro l q hq
  have he (u : Sphere d) :
      sphereEval q u * traceValue p u = (traceFactor d m : ℝ) * (sphereEval q u * sphereEval p u) := by
    rw [traceValue_harmonic hp, sphereEval_apply p, mul_left_comm]
  simp_rw [he]
  rw [integral_const_mul]
  by_cases h : l = m
  · rw [h]
  · rw [integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hq hp h, mul_zero, mul_zero]

theorem TracePairing.add (hp : TracePairing p) (hq : TracePairing q) :
    TracePairing (p + q) := by
  intro l r hr
  have he (u : Sphere d) : sphereEval (p + q) u = sphereEval p u + sphereEval q u := by
    rw [map_add, ContinuousMap.add_apply]
  simp_rw [he, traceValue_add, mul_add]
  rw [integral_add, integral_add, hp l r hr, hq l r hr, mul_add]
  all_goals exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

theorem TracePairing.sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ)
    (h : ∀ i ∈ s, TracePairing (f i)) : TracePairing (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact .harmonic ((harmonicSubmodule (Fin d) ℝ 0).zero_mem)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem one_harmonic (d : ℕ) :
    (1 : MvPolynomial (Fin d) ℝ) ∈ harmonicSubmodule (Fin d) ℝ 0 := by
  rw [harmonicSubmodule_eq_of_le_one (by decide : 0 ≤ 1)]
  exact isHomogeneous_one _ _

theorem Tables.Valid.tracePairing {B : Tables d} (hB : B.Valid) (K : EBody d) (k : ℕ) :
    TracePairing (B.fullCandidate K k) := by
  apply TracePairing.sum
  intro m _
  apply TracePairing.sum
  intro b _
  apply TracePairing.harmonic (m := m)
  rw [Tables.piece, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (cast_harmonic ((hB.basis m).harmonic b b.isLt))

end HeineShephard.Curvature
