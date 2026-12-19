module

public import HeineShephard.Certificates.Separation
public import Mathlib.Analysis.Convex.KreinMilman

/-!
# Extreme separating states

Each coordinate is bounded independently. Tychonoff compactness and the
Krein–Milman lemma applied to the face of minimizers give an extreme state
that still separates the polynomial.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Certificates

open MvPolynomial Set

variable {ι J : Type} [Fintype J]
variable {g : J → MvPolynomial ι ℚ} {p : MvPolynomial ι ℚ}

def states (g : J → MvPolynomial ι ℚ) : Set (MvPolynomial ι ℚ → ℝ) := {φ | State g φ}

theorem states_closed (g : J → MvPolynomial ι ℚ) : IsClosed (states g) := by
  have he : states g =
      {φ : MvPolynomial ι ℚ → ℝ | φ 1 = 1} ∩
      {φ | ∀ a b, φ (a + b) = φ a + φ b} ∩
      {φ | ∀ (r : ℚ) a, φ (C r * a) = (r : ℝ) * φ a} ∩
      {φ | ∀ a, ∀ _ : Represented g a, 0 ≤ φ a} := by
    ext φ
    exact ⟨fun h => ⟨⟨⟨h.one, h.add⟩, h.scale⟩, h.positive⟩,
      fun ⟨⟨⟨h, a⟩, b⟩, c⟩ => ⟨h, a, b, c⟩⟩
  rw [he]
  refine ((IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const) ?_).inter
    ?_).inter ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).add (continuous_apply b))
  · simp only [ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun a =>
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply a))
  · simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply a)

variable [Fintype ι]

theorem HasBall.states_compact (hg : HasBall g) : IsCompact (states g) := by
  choose N _hN hminus hplus using hg.orderBound
  have hc : IsCompact {φ : MvPolynomial ι ℚ → ℝ | ∀ a, φ a ∈ Icc (-(N a : ℝ)) (N a)} :=
    isCompact_pi_infinite (s := fun a => Icc (-(N a : ℝ)) (N a)) fun _ => isCompact_Icc
  refine hc.of_isClosed_subset (states_closed g) ?_
  intro φ hφ a
  change State g φ at hφ
  have hm := hφ.positive _ (hminus a)
  have hp := hφ.positive _ (hplus a)
  rw [hφ.sub, hφ.constant] at hm
  rw [hφ.add, hφ.constant] at hp
  exact ⟨by linarith, sub_nonneg.mp hm⟩

theorem HasBall.extreme_separator (hg : HasBall g) (hp : ¬Certified g p) :
    ∃ φ ∈ (states g).extremePoints ℝ, φ p ≤ 0 := by
  obtain ⟨φ, hφ, hle⟩ := hg.separate hp
  let l : (MvPolynomial ι ℚ → ℝ) →L[ℝ] ℝ := -ContinuousLinearMap.proj p
  have h : IsExposed ℝ (states g) {ψ ∈ states g | ∀ z ∈ states g, l z ≤ l ψ} :=
    fun _ => ⟨l, rfl⟩
  obtain ⟨z, hz, hmax⟩ := hg.states_compact.exists_isMaxOn ⟨φ, hφ⟩ l.continuous.continuousOn
  obtain ⟨ψ, hψ⟩ := (h.isCompact hg.states_compact).extremePoints_nonempty ⟨z, hz, hmax⟩
  refine ⟨ψ, h.isExtreme.extremePoints_subset_extremePoints hψ, ?_⟩
  have he : -φ p ≤ -ψ p := hψ.1.2 φ hφ
  exact (neg_le_neg_iff.mp he).trans hle

end HeineShephard.Certificates
