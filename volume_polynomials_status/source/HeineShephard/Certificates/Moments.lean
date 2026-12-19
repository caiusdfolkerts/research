module

public import HeineShephard.Certificates.Separation

/-!
# A moment estimate for positive functionals

The quadratic module need not be closed under multiplying two of its
members. Thus positivity of a functional on it does not immediately imply
positivity after multiplication by a bounded polynomial. For a contraction
f and any element m of the module, the sequence φ(f^(2n) m) is convex and
bounded above. Its first difference is therefore nonpositive. Completing
the square then gives |φ(f m)| ≤ φ(m).
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Certificates

open MvPolynomial

theorem first_diff_nonpos (a : ℕ → ℝ) (B : ℝ) (hb : ∀ n, a n ≤ B)
    (hc : ∀ n, a (n + 1) - a n ≤ a (n + 2) - a (n + 1)) :
    a 1 ≤ a 0 := by
  let d := a 1 - a 0
  have hd (n : ℕ) : d ≤ a (n + 1) - a n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hc n)
  have hl (n : ℕ) : a 0 + (n : ℝ) * d ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [hd n]
  by_contra! h
  have hpos : 0 < d := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - a 0) / d)
  linarith [(div_lt_iff₀ hpos).mp hn, hl n, hb n]

variable {ι J : Type} [Fintype J] {g : J → MvPolynomial ι ℚ}
  {f m : MvPolynomial ι ℚ} {φ : MvPolynomial ι ℚ → ℝ}

theorem State.powers_le_one (h : State g φ) (hf : Represented g (1 - f ^ 2)) (n : ℕ) :
    φ ((f ^ n) ^ 2) ≤ 1 := by
  induction n with
  | zero => simpa using h.one.le
  | succ n ih =>
    have hp := h.positive _ (hf.mul_sq (f ^ n))
    rw [mul_sub, mul_one, h.sub] at hp
    rw [pow_succ f n, mul_pow]
    exact (sub_nonneg.mp hp).trans ih

theorem State.moment_convex (h : State g φ) (hm : Represented g m)
    (f : MvPolynomial ι ℚ) (n : ℕ) :
    φ ((f ^ (n + 1)) ^ 2 * m) - φ ((f ^ n) ^ 2 * m) ≤
      φ ((f ^ (n + 2)) ^ 2 * m) - φ ((f ^ (n + 1)) ^ 2 * m) := by
  have hp := h.positive _ (hm.mul_sq (f ^ n * (1 - f ^ 2)))
  have he : (f ^ n * (1 - f ^ 2)) ^ 2 * m =
      ((f ^ (n + 2)) ^ 2 * m - (f ^ (n + 1)) ^ 2 * m) -
      ((f ^ (n + 1)) ^ 2 * m - (f ^ n) ^ 2 * m) := by
    rw [pow_add, pow_succ]
    ring
  rw [he, h.sub, h.sub, h.sub] at hp
  exact sub_nonneg.mp hp

variable [Fintype ι]

theorem State.moment_le (h : State g φ) (hg : HasBall g)
    (hf : Represented g (1 - f ^ 2)) (hm : Represented g m) :
    φ (f ^ 2 * m) ≤ φ m := by
  obtain ⟨B, hB, hb, _⟩ := hg.orderBound m
  have hbound (n : ℕ) : φ ((f ^ n) ^ 2 * m) ≤ (B : ℝ) := by
    have hp := h.positive _ (hb.mul_sq (f ^ n))
    rw [mul_sub, mul_comm _ (C B), h.sub, h.scale] at hp
    exact (sub_nonneg.mp hp).trans
      (mul_le_of_le_one_right (Rat.cast_nonneg.mpr hB.le) (h.powers_le_one hf n))
  simpa using first_diff_nonpos (fun n => φ ((f ^ n) ^ 2 * m)) B hbound (h.moment_convex hm f)

theorem State.mul_bound (h : State g φ) (hg : HasBall g)
    (hf : Represented g (1 - f ^ 2)) (hm : Represented g m) :
    |φ (f * m)| ≤ φ m := by
  have hle := h.moment_le hg hf hm
  have h₁ := h.positive _ (hm.mul_sq (1 + f))
  have h₂ := h.positive _ (hm.mul_sq (1 - f))
  rw [show (1 + f) ^ 2 * m = (m + f * m) + (f * m + f ^ 2 * m) by ring,
    h.add, h.add, h.add] at h₁
  rw [show (1 - f) ^ 2 * m = (m - f * m) - (f * m - f ^ 2 * m) by ring,
    h.sub, h.sub, h.sub] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every polynomial is a positive rational multiple of a contraction. -/
theorem HasBall.contract (hg : HasBall g) (f : MvPolynomial ι ℚ) :
    ∃ c : ℚ, 0 < c ∧ Represented g (1 - (C c * f) ^ 2) := by
  obtain ⟨N, hN, h⟩ := hg.squareBounded f
  have hpos : 0 < N + 1 := by positivity
  have hle : 0 ≤ 1 - (N + 1)⁻¹ ^ 2 * N := by
    rw [sub_nonneg, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith [sq_nonneg N]
  refine ⟨(N + 1)⁻¹, inv_pos.mpr hpos, ?_⟩
  convert (Represented.constant hle).add (h.scale (sq_nonneg ((N + 1)⁻¹))) using 1
  rw [map_sub, map_one, map_mul, map_pow]
  ring

end HeineShephard.Certificates
