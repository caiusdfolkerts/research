module

public import HeineShephard.Curvature.Minors
public import VolumePolynomials.Definitions
public import Mathlib.Tactic.DeriveFintype

/-!
# Finite polynomial generators

At level s, the only variables are the ordinary coefficient array together
with the finitely many moments of degree at most s, omitting degree one.
The constructor indices for k and j start at zero and use k+1 and j+1.
The final redundant ball constraint used for certificates is added separately.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial VolumePolynomials

variable {d n s : ℕ} {A S : Type} [CommRing A] [CommRing S] [Algebra ℚ A] [Algebra ℚ S]

def InSimplex (c : Coefficients n d) : Prop := (∀ a, 0 ≤ c a) ∧ ∑ a, c a = 1

namespace Tables

variable (B : Tables d)

/-- The variables of a finite level. -/
abbrev Var (n s : ℕ) := MultiIndex n d ⊕ (Fin n × ↥(B.active s))

/-- The infinite moment array, used when taking a compatible completion. -/
abbrev Moments (n : ℕ) := Fin n → B.Mode → ℝ

/-- Indices of the finite list of level inequalities. -/
inductive Test (n s : ℕ) where
  | coeff (a : MultiIndex n d)
  | sumLow
  | sumHigh
  | momentLow (i : Fin n) (a : ↥(B.active s))
  | momentHigh (i : Fin n) (a : ↥(B.active s))
  | supportLow (i : Fin n) (k j : Fin s)
  | supportHigh (i : Fin n) (k j : Fin s)
  | minor (i : Fin n) (k j : Fin s) (S : Finset (Fin d))
  | volume (k : Fin s) (a : MultiIndex n d)
  deriving Fintype

/-- The rational probe as a point over the evaluation ring. -/
def point (A : Type) [CommRing A] [Algebra ℚ A] (j : ℕ) : Fin d → A :=
  fun a => algebraMap ℚ A (B.probe j a)

/-- Every expression uses the sign convention g ≥ 0. -/
def test (c : MultiIndex n d → A) (y : Fin n → B.Mode → A) : B.Test n s → A
  | .coeff a => c a
  | .sumLow => (∑ a, c a) - 1
  | .sumHigh => 1 - ∑ a, c a
  | .momentLow i a => algebraMap ℚ A (B.bound a) + y i a
  | .momentHigh i a => algebraMap ℚ A (B.bound a) - y i a
  | .supportLow i k j => eval (B.point A (j.val + 1)) (B.candidate (y i) (k.val + 1))
  | .supportHigh i k j =>
      algebraMap ℚ A (radius d) - eval (B.point A (j.val + 1)) (B.candidate (y i) (k.val + 1))
  | .minor i k j S =>
      principalMinor (curvatureAt (B.candidate (y i) (k.val + 1)) (B.point A (j.val + 1))) S
  | .volume k a =>
      algebraMap ℚ A (tolerance d ^ 2 * B.errorSq (k.val + 1)) -
        (c a - predicted (fun i => B.candidate (y i) (k.val + 1)) (exponent a)) ^ 2

/-- Specialization in the coefficients and the moments. -/
theorem map_test (φ : A →+* S) (c : MultiIndex n d → A) (y : Fin n → B.Mode → A)
    (r : B.Test n s) :
    φ (B.test c y r) = B.test (φ ∘ c) (fun i => φ ∘ y i) r := by
  have hp (j : ℕ) : φ ∘ B.point A j = B.point S j := by
    funext a
    exact φ.map_rat_algebraMap _
  cases r <;> simp only [test, map_add, map_sub, map_one, map_pow, map_sum,
    RingHom.map_rat_algebraMap, map_principalMinor, map_curvatureAt, map_predicted,
    map_eval, map_candidate, hp, Function.comp_apply]


theorem test_congr {c : MultiIndex n d → A} {y z : Fin n → B.Mode → A}
    (h : ∀ i, ∀ a ∈ B.active s, y i a = z i a) (r : B.Test n s) :
    B.test c y r = B.test c z r := by
  have he (i : Fin n) (k : Fin s) :
      B.candidate (y i) (k.val + 1) = B.candidate (z i) (k.val + 1) :=
    B.candidate_congr fun a ha => h i a (B.active_mono k.isLt ha)
  cases r with
  | momentLow i a | momentHigh i a => simp only [test, h i a a.prop]
  | _ => simp only [test, he]

/-- The polynomial generator. The arbitrary zero extension is immaterial by test_congr. -/
def generator (r : B.Test n s) : MvPolynomial (B.Var n s) ℚ :=
  B.test (fun a => X (.inl a))
    (fun i a => if h : a ∈ B.active s then X (.inr (i, ⟨a, h⟩)) else 0) r

/-- Restriction to a finite level. -/
def restrict (s : ℕ) (c : MultiIndex n d → A) (y : Fin n → B.Mode → A) :
    B.Var n s → A :=
  Sum.elim c (fun ia => y ia.1 ia.2)

/-- Every generator evaluated on a restricted array gives the indicated
numerical test on that array. -/
theorem eval_generator (c : MultiIndex n d → A) (y : Fin n → B.Mode → A)
    (r : B.Test n s) :
    eval₂ (algebraMap ℚ A) (B.restrict s c y) (B.generator r) = B.test c y r := by
  change eval₂Hom _ _ _ = _
  unfold generator
  rw [B.map_test]
  have hc : (eval₂Hom (algebraMap ℚ A) (B.restrict s c y)) ∘
      (fun a => X (Sum.inl a)) = c := by
    funext a
    exact eval₂Hom_X' _ _ _
  rw [hc]
  apply B.test_congr
  intro i a ha
  simp only [Function.comp_apply, dite_eq_left ha, eval₂Hom_X']
  rfl

/-- An explicit finite-order system in terms of the real moments. -/
structure Passes (c : Coefficients n d) (y : B.Moments n) (s : ℕ) : Prop where
  simplex : InSimplex c
  moment : ∀ i, ∀ a ∈ B.active s, |y i a| ≤ (B.bound a : ℝ)
  support : ∀ i, ∀ k : ℕ, 0 < k → k ≤ s → ∀ j : ℕ, 0 < j → j ≤ s →
    let h := B.candidate (y i) k
    let u := B.point ℝ j
    0 ≤ eval u h ∧ eval u h ≤ (radius d : ℝ) ∧ (curvatureAt h u).PosSemidef
  volume : ∀ k : ℕ, 0 < k → k ≤ s → ∀ a : MultiIndex n d,
    (c a - predicted (fun i => B.candidate (y i) k) (exponent a)) ^ 2 ≤
      (tolerance d : ℝ) ^ 2 * (B.errorSq k : ℝ)

def Feasible (c : Coefficients n d) (s : ℕ) : Prop := ∃ y, B.Passes c y s

def Compatible (c : Coefficients n d) (y : B.Moments n) : Prop := ∀ s, B.Passes c y s

variable {B} {c : Coefficients n d} {y : B.Moments n}

theorem Passes.mono {r : ℕ} (h : B.Passes c y s) (hr : r ≤ s) : B.Passes c y r where
  simplex := h.simplex
  moment i a ha := h.moment i a (B.active_mono hr ha)
  support i k hk hkr j hj hjr := h.support i k hk (hkr.trans hr) j hj (hjr.trans hr)
  volume k hk hkr := h.volume k hk (hkr.trans hr)

theorem Feasible.mono {r : ℕ} (h : B.Feasible c s) (hr : r ≤ s) : B.Feasible c r := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz.mono hr⟩

theorem realAlg (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl

theorem passes_iff_tests :
    B.Passes c y s ↔ ∀ r : B.Test n s, 0 ≤ B.test c y r := by
  constructor
  · intro h r
    cases r with
    | coeff a => exact h.simplex.1 a
    | sumLow => exact sub_nonneg.mpr h.simplex.2.ge
    | sumHigh => exact sub_nonneg.mpr h.simplex.2.le
    | momentLow i a =>
      simp only [test, realAlg]
      rw [add_comm]
      exact neg_le_iff_add_nonneg.mp (abs_le.mp (h.moment i a a.prop)).1
    | momentHigh i a =>
      simp only [test, realAlg]
      exact sub_nonneg.mpr (abs_le.mp (h.moment i a a.prop)).2
    | supportLow i k j =>
      exact (h.support i _ (Nat.succ_pos _) k.isLt _ (Nat.succ_pos _) j.isLt).1
    | supportHigh i k j =>
      simp only [test, realAlg]
      exact sub_nonneg.mpr (h.support i _ (Nat.succ_pos _) k.isLt _ (Nat.succ_pos _) j.isLt).2.1
    | minor i k j S =>
      exact (curvatureAt_psd_iff _ _).mp
        (h.support i _ (Nat.succ_pos _) k.isLt _ (Nat.succ_pos _) j.isLt).2.2 S
    | volume k a =>
      simp only [test, realAlg, Rat.cast_mul, Rat.cast_pow]
      exact sub_nonneg.mpr (h.volume _ (Nat.succ_pos _) k.isLt a)
  intro h
  refine ⟨⟨fun a => h (.coeff a), ?_⟩, ?_, ?_, ?_⟩
  · exact le_antisymm (sub_nonneg.mp (h .sumHigh)) (sub_nonneg.mp (h .sumLow))
  · intro i a ha
    have h₁ := h (.momentLow i ⟨a, ha⟩)
    have h₂ := h (.momentHigh i ⟨a, ha⟩)
    simp only [test, realAlg] at h₁ h₂
    exact abs_le.mpr ⟨neg_le_iff_add_nonneg.mpr (by rwa [add_comm]), sub_nonneg.mp h₂⟩
  · rintro i (_ | k) hk hks (_ | j) hj hjs
    all_goals try omega
    have h₂ := h (.supportHigh i ⟨k, hks⟩ ⟨j, hjs⟩)
    simp only [test, realAlg] at h₂
    exact ⟨h (.supportLow i ⟨k, hks⟩ ⟨j, hjs⟩), sub_nonneg.mp h₂,
      (curvatureAt_psd_iff _ _).mpr fun S => h (.minor i ⟨k, hks⟩ ⟨j, hjs⟩ S)⟩
  · rintro (_ | k) hk hks a
    · omega
    have h₁ := h (.volume ⟨k, hks⟩ a)
    simp only [test, realAlg, Rat.cast_mul, Rat.cast_pow] at h₁
    exact sub_nonneg.mp h₁

end Tables
end HeineShephard.Curvature
