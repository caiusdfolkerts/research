module

public import HeineShephard.Certificates.Moments
public import HeineShephard.Certificates.Extreme

/-!
# Rational Positivstellensatz with a ball constraint

This is the form of Powers's theorem used for the finite levels in §4.3.
The proof stays in ℚ[X] throughout. An extreme state is multiplicative:
the centered multiplication operator gives two positive perturbations of
the state, which extremality forces to coincide. Evaluation at the resulting
real point finishes the separation argument.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Certificates

open MvPolynomial Set

variable {ι J : Type} [Fintype ι] [Fintype J]
  {g : J → MvPolynomial ι ℚ} {f p : MvPolynomial ι ℚ} {φ : MvPolynomial ι ℚ → ℝ}

/-- An affine perturbation that preserves the normalization at the unit. -/
def perturb (φ : MvPolynomial ι ℚ → ℝ) (f : MvPolynomial ι ℚ) (t : ℝ)
    (m : MvPolynomial ι ℚ) : ℝ :=
  φ m + t * (φ (f * m) - φ f * φ m)

theorem State.perturb_mem (h : State g φ) (hg : HasBall g)
    (hf : Represented g (1 - f ^ 2)) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    State g (perturb φ f t) where
  one := by simp [perturb, h.one]
  add a b := by
    simp only [perturb, mul_add, h.add]
    ring
  scale r a := by
    simp only [perturb, mul_left_comm f (C r), h.scale]
    ring
  positive m hm := by
    have h0 := h.positive _ hm
    have h1 : |φ f| ≤ 1 := by simpa [h.one] using h.mul_bound hg hf .one
    have h2 : |φ f * φ m| ≤ φ m := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left h0 h1
    have he : |t * (φ (f * m) - φ f * φ m)| ≤ φ m := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans ?_
      linarith [abs_sub (φ (f * m)) (φ f * φ m), h.mul_bound hg hf hm]
    unfold perturb
    linarith [(abs_le.mp he).1]

theorem extreme_mul_contraction (hg : HasBall g) (h : φ ∈ (states g).extremePoints ℝ)
    (hf : Represented g (1 - f ^ 2)) (m : MvPolynomial ι ℚ) :
    φ (f * m) = φ f * φ m := by
  have hs : State g φ := h.1
  have he : φ ∈ openSegment ℝ (perturb φ f (1 / 2)) (perturb φ f (-(1 / 2))) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, perturb]
    ring
  have hh := h.2 (hs.perturb_mem hg hf (t := 1 / 2) (by norm_num))
    (hs.perturb_mem hg hf (t := -(1 / 2)) (by norm_num)) he
  have hm := congrFun hh m
  unfold perturb at hm
  linarith

theorem extreme_mul (hg : HasBall g) (h : φ ∈ (states g).extremePoints ℝ)
    (a b : MvPolynomial ι ℚ) : φ (a * b) = φ a * φ b := by
  have hs : State g φ := h.1
  obtain ⟨c, hc, hcf⟩ := hg.contract a
  have hm := extreme_mul_contraction hg h hcf b
  rw [mul_assoc, hs.scale, hs.scale, mul_assoc] at hm
  exact mul_left_cancel₀ (Rat.cast_ne_zero.mpr hc.ne') hm

theorem extreme_eval (hg : HasBall g) (h : φ ∈ (states g).extremePoints ℝ)
    (a : MvPolynomial ι ℚ) :
    φ a = eval₂ (algebraMap ℚ ℝ) (fun i => φ (X i)) a := by
  have hs : State g φ := h.1
  change φ a = eval₂Hom _ _ a
  induction a using MvPolynomial.induction_on with
  | C c => rw [hs.constant, eval₂Hom_C]; rfl
  | add _ _ ha hb => rw [hs.add, map_add, ha, hb]
  | mul_X _ i ha => rw [extreme_mul hg h, map_mul, eval₂Hom_X', ha]

/-- Strict positivity on the real basic closed set is equivalent to the
existence of a rational polynomial identity with a positive rational margin.
This also covers the empty feasible set. -/
theorem certified_iff (hg : HasBall g) (p : MvPolynomial ι ℚ) :
    Certified g p ↔
      ∀ x : ι → ℝ, (∀ j, 0 ≤ eval₂ (algebraMap ℚ ℝ) x (g j)) →
        0 < eval₂ (algebraMap ℚ ℝ) x p := by
  refine ⟨Certified.sound, fun h => ?_⟩
  by_contra hp
  obtain ⟨φ, hφ, hle⟩ := hg.extreme_separator hp
  have hs : State g φ := hφ.1
  let x : ι → ℝ := fun i => φ (X i)
  have hx (j : J) : 0 ≤ eval₂ (algebraMap ℚ ℝ) x (g j) := by
    rw [← extreme_eval hg hφ]
    exact hs.positive _ (.generator j)
  rw [extreme_eval hg hφ] at hle
  exact (h x hx).not_ge hle

end HeineShephard.Certificates
