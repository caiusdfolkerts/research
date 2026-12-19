module

public import HeineShephard.Arithmetic.States
public import HeineShephard.Arithmetic.Rigidity

/-!
# Enforcing a signed Minkowski relation by finitely many mixed areas

Each equation is moved to the positive cone on both sides. Equal mixed
areas against the individual generators imply equality against both sums
and a positive-area anchor. Minkowski equality followed by cancellation
then gives the original signed equation for all directional widths.
-/

@[expose] public section
noncomputable section

open MatrixMortality.Undecidability VolumePolynomials VolumePolynomials.BodySupport

namespace HeineShephard.Arithmetic.Six

def pos (c : ℚ) : ℝ := max (c : ℝ) 0
def neg (c : ℚ) : ℝ := max (-(c : ℝ)) 0

theorem pos_nonneg (c : ℚ) : 0 ≤ pos c := le_max_right _ _
theorem neg_nonneg (c : ℚ) : 0 ≤ neg c := le_max_right _ _

theorem pos_sub_neg (c : ℚ) : pos c - neg c = (c : ℝ) := by
  unfold pos neg
  rcases _root_.le_total 0 (c : ℝ) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (_root_.neg_nonneg.mpr h), zero_sub, neg_neg]

def chunk (e : Program) (j : State) (Z : State → K2) (f : ℚ → ℝ) : K2 :=
  f (source e j) • seed + ∑ a, ∑ i, f (coeff e a j i) • image a (Z i)

def leftSum (e : Program) (j : State) (Z : State → K2) : K2 :=
  Z j + chunk e j Z neg

def rightSum (e : Program) (j : State) (Z : State → K2) : K2 :=
  chunk e j Z pos

def combination (e : Program) (j : State) (f : ℚ → ℝ)
    (a : ℝ) (b : Letter → State → ℝ) : ℝ :=
  f (source e j) * a + ∑ u, ∑ i, f (coeff e u j i) * b u i

theorem combination_iff (e : Program) (j : State) (x a : ℝ) (b : Letter → State → ℝ) :
    x + combination e j neg a b = combination e j pos a b ↔
      x = combination e j Rat.cast a b := by
  rw [← eq_sub_iff_add_eq, combination, combination, combination, add_sub_add_comm]
  simp only [← Finset.sum_sub_distrib, ← sub_mul, pos_sub_neg]

theorem chunk_support (e : Program) (j : State) (Z : State → K2)
    (f : ℚ → ℝ) (hf : ∀ c, 0 ≤ f c) (l : L2) :
    support (chunk e j Z f) l = combination e j f (|l (dir [])| / 2)
      (fun a i => support (Z i) (l.comp (branch a))) := by
  simp only [chunk, combination, MixedVolume.SeriesSupport.support_add,
    MixedVolume.SeriesSupport.support_smul _ _ (hf _), seed, support_bar,
    MixedVolume.SeriesSupport.support_sum, image, MixedVolume.SeriesSupport.support_map]

theorem chunk_breadth (e : Program) (j : State) (Z : State → K2)
    (f : ℚ → ℝ) (hf : ∀ c, 0 ≤ f c) (l : L2) :
    breadth (chunk e j Z f) l = combination e j f |l (dir [])|
      (fun a i => breadth (Z i) (l.comp (branch a))) := by
  simp only [chunk, combination, breadth_add, breadth_smul _ _ (hf _),
    seed_breadth, breadth_sum, image, breadth_map]

theorem chunk_polar (e : Program) (j : State) (Z : State → K2)
    (f : ℚ → ℝ) (hf : ∀ c, 0 ≤ f c) (U : K2) :
    polar (chunk e j Z f) U = combination e j f (polar seed U)
      (fun a i => polar (image a (Z i)) U) := by
  simp only [chunk, combination, polar_add_left, polar_smul_left _ _ (hf _), polar_sum_left]

def PolarTest (e : Program) (j : State) (Z : State → K2) (U : K2) : Prop :=
  polar (Z j) U = (source e j : ℝ) * polar seed U +
    ∑ a, ∑ i, (coeff e a j i : ℝ) * polar (image a (Z i)) U

theorem polarTest_iff (e : Program) (j : State) (Z : State → K2) (U : K2) :
    polar (leftSum e j Z) U = polar (rightSum e j Z) U ↔ PolarTest e j Z U := by
  rw [leftSum, rightSum, polar_add_left, chunk_polar _ _ _ _ neg_nonneg,
    chunk_polar _ _ _ _ pos_nonneg, combination_iff]
  rfl

theorem states_sum {e : Program} (he : ¬ CodeHalts e) (j : State) :
    leftSum e j (states e) = rightSum e j (states e) := by
  apply MixedVolume.SeriesSupport.ext
  intro l
  rw [leftSum, rightSum, MixedVolume.SeriesSupport.support_add,
    chunk_support _ _ _ _ neg_nonneg, chunk_support _ _ _ _ pos_nonneg, combination_iff]
  exact support_recurrence he j l

theorem states_test {e : Program} (he : ¬ CodeHalts e) (j : State) (U : K2) :
    PolarTest e j (states e) U :=
  (polarTest_iff _ _ _ _).mp (congrArg (fun K => polar K U) (states_sum he j))

theorem chunk_test {e : Program} {j : State} {Z : State → K2}
    (hs : PolarTest e j Z seed) (hi : ∀ a i, PolarTest e j Z (image a (Z i)))
    (f : ℚ → ℝ) (hf : ∀ c, 0 ≤ f c) :
    polar (leftSum e j Z) (chunk e j Z f) = polar (rightSum e j Z) (chunk e j Z f) := by
  have h₁ := (polarTest_iff _ _ _ _).mpr hs
  have h₂ (a : Letter) (i : State) := (polarTest_iff _ _ _ _).mpr (hi a i)
  simp only [chunk, polar_add_right, polar_sum_right, polar_smul_right _ _ (hf _), h₁, h₂]

theorem recurrence_of_tests {e : Program} {Z : State → K2}
    {k : State} (hk : 0 < area (Z k))
    (hs : ∀ j, PolarTest e j Z seed)
    (hi : ∀ j a i, PolarTest e j Z (image a (Z i)))
    (hz : ∀ j i, PolarTest e j Z (Z i)) :
    Recurrence e (fun j => breadth (Z j)) := by
  intro j l
  have h₁ : polar (leftSum e j Z) (leftSum e j Z) =
      polar (rightSum e j Z) (leftSum e j Z) := by
    have h := (polarTest_iff _ _ _ _).mpr (hz j j)
    exact (polar_add_right _ _ _).trans
      ((congrArg₂ (·+·) h (chunk_test (hs j) (hi j) neg neg_nonneg)).trans
        (polar_add_right _ _ _).symm)
  have h₂ := chunk_test (hs j) (hi j) pos pos_nonneg
  have h₃ := (polarTest_iff _ _ _ _).mpr (hz j k)
  obtain ⟨v,hv⟩ := polar_rigidity_anchor hk h₁ h₂ h₃
  have h : breadth (leftSum e j Z) l = breadth (rightSum e j Z) l := by
    rw [hv,breadth_translate]
  rw [leftSum, rightSum, breadth_add, chunk_breadth _ _ _ _ neg_nonneg,
    chunk_breadth _ _ _ _ pos_nonneg, combination_iff] at h
  exact h

end HeineShephard.Arithmetic.Six
