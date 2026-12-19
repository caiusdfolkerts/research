module

public import HeineShephard.Curvature.Level
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Data.Rat.Floor

/-!
# Projection to a finite semialgebraic system

Finite feasibility uses a real vector indexed by the disjoint union of the
coefficient and finite moment indices. The explicit squared-radius generator
is redundant and is included for the rational positivity theorem.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open VolumePolynomials MvPolynomial

variable {n d s : ℕ}

theorem InSimplex.coord_le_one {c : Coefficients n d} (hc : InSimplex c)
    (a : MultiIndex n d) : c a ≤ 1 :=
  (Finset.single_le_sum (s := Finset.univ) (fun i _ => hc.1 i) (Finset.mem_univ a)).trans_eq hc.2

namespace Tables

variable (B : Tables d)

/-- The coefficient coordinates of a finite assignment. -/
def coeffPart (w : B.Var n s → ℝ) : Coefficients n d := fun a => w (.inl a)

/-- Extend the supplied finite moment coordinates by zero. -/
def extend (w : B.Var n s → ℝ) : B.Moments n :=
  fun i a => if h : a ∈ B.active s then w (.inr (i, ⟨a, h⟩)) else 0

@[simp]
theorem restrict_extend (w : B.Var n s → ℝ) :
    B.restrict s (B.coeffPart w) (B.extend w) = w := by
  funext r
  rcases r with a | ⟨i, a⟩
  · rfl
  · simp [restrict, extend]

@[simp]
theorem coeffPart_restrict (c : Coefficients n d) (y : B.Moments n) :
    B.coeffPart (B.restrict s c y) = c := rfl

theorem passes_iff_generator {c : Coefficients n d} {y : B.Moments n} :
    B.Passes c y s ↔ ∀ r : B.Test n s,
      0 ≤ eval₂ (algebraMap ℚ ℝ) (B.restrict s c y) (B.generator r) := by
  simp only [passes_iff_tests, eval_generator]

theorem passes_extend_iff (w : B.Var n s → ℝ) :
    B.Passes (B.coeffPart w) (B.extend w) s ↔ ∀ r : B.Test n s,
      0 ≤ eval₂ (algebraMap ℚ ℝ) w (B.generator r) := by
  rw [passes_iff_generator, restrict_extend]

/-- Coordinate bounds used to compute the redundant ball generator. -/
def coordBound : B.Var n s → ℚ
  | .inl _ => 1
  | .inr (_, a) => B.bound a.val

/-- An integer strictly greater than the sum of squared coordinate bounds. -/
def cap (n s : ℕ) : ℕ := ⌈∑ r : B.Var n s, B.coordBound r ^ 2⌉₊ + 1

theorem sum_coordBound_lt (n s : ℕ) :
    (∑ r : B.Var n s, B.coordBound r ^ 2) < (B.cap n s : ℚ) := by
  unfold cap
  rw [Nat.cast_add, Nat.cast_one]
  exact (Nat.le_ceil _).trans_lt (lt_add_one _)

theorem sq_le_of_passes {c : Coefficients n d} {y : B.Moments n} (h : B.Passes c y s)
    (r : B.Var n s) :
    (B.restrict s c y r) ^ 2 ≤ (B.coordBound r : ℝ) ^ 2 := by
  rcases r with a | ⟨i, a⟩
  · simp only [restrict, Sum.elim_inl, coordBound, Rat.cast_one]
    exact pow_le_pow_left₀ (h.simplex.1 a) (h.simplex.coord_le_one a) _
  · change (y i a) ^ 2 ≤ (B.bound a : ℝ) ^ 2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.moment i a a.prop) 2

theorem sum_sq_lt_cap {c : Coefficients n d} {y : B.Moments n} (h : B.Passes c y s) :
    (∑ r, (B.restrict s c y r) ^ 2) < (B.cap n s : ℝ) := by
  apply lt_of_le_of_lt (Finset.sum_le_sum fun r _ => B.sq_le_of_passes h r)
  exact_mod_cast B.sum_coordBound_lt n s

/-- All level generators, with the distinguished label none for the ball. -/
def system (n s : ℕ) : Option (B.Test n s) → MvPolynomial (B.Var n s) ℚ
  | none => C (↑(B.cap n s) : ℚ) - ∑ i, (X i) ^ 2
  | some r => B.generator r

/-- Membership in the finite basic closed set cut out by the generators. -/
def Allowed (w : B.Var n s → ℝ) : Prop :=
  ∀ r, 0 ≤ eval₂ (algebraMap ℚ ℝ) w (B.system n s r)

theorem passes_iff_allowed {c : Coefficients n d} {y : B.Moments n} :
    B.Passes c y s ↔ B.Allowed (B.restrict s c y) := by
  rw [B.passes_iff_generator]
  constructor
  · intro h r
    cases r with
    | some r => exact h r
    | none =>
      change 0 ≤ eval₂Hom (algebraMap ℚ ℝ) (B.restrict s c y)
        (C (↑(B.cap n s) : ℚ) - ∑ i, (X i) ^ 2)
      rw [map_sub, map_sum, eval₂Hom_C, map_natCast]
      simp only [map_pow, eval₂Hom_X']
      exact sub_nonneg.mpr (B.sum_sq_lt_cap ((B.passes_iff_generator).mpr h)).le
  · exact fun h r => h (.some r)

theorem allowed_iff_passes_extend (w : B.Var n s → ℝ) :
    B.Allowed w ↔ B.Passes (B.coeffPart w) (B.extend w) s := by
  rw [passes_iff_allowed, restrict_extend]

theorem feasible_iff_finite (c : Coefficients n d) (s : ℕ) :
    B.Feasible c s ↔ ∃ w : B.Var n s → ℝ, B.coeffPart w = c ∧ B.Allowed w := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨B.restrict s c y, rfl, B.passes_iff_allowed.mp hy⟩
  · rintro ⟨w, rfl, hw⟩
    exact ⟨B.extend w, (B.allowed_iff_passes_extend w).mp hw⟩

theorem isClosed_allowed (n s : ℕ) :
    IsClosed {w : B.Var n s → ℝ | B.Allowed w} := by
  unfold Allowed
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro r
  apply isClosed_le continuous_const
  simp only [eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

theorem isCompact_allowed (n s : ℕ) :
    IsCompact {w : B.Var n s → ℝ | B.Allowed w} := by
  apply (isCompact_univ_pi fun r : B.Var n s =>
    isCompact_Icc (a := -(B.coordBound r : ℝ)) (b := (B.coordBound r : ℝ))).of_isClosed_subset
    (B.isClosed_allowed n s)
  intro w hw r _
  have h := (B.allowed_iff_passes_extend w).mp hw
  rcases r with a | ⟨i, a⟩
  · simp only [coordBound, Rat.cast_one, Set.mem_Icc]
    exact ⟨(neg_nonpos.mpr zero_le_one).trans (h.simplex.1 a), h.simplex.coord_le_one a⟩
  · have hp := abs_le.mp (h.moment i a a.prop)
    simpa only [extend, dite_eq_left a.prop, coordBound, Set.mem_Icc] using hp

theorem isCompact_feasible (n s : ℕ) :
    IsCompact {c : Coefficients n d | B.Feasible c s} := by
  have he : {c : Coefficients n d | B.Feasible c s} =
      B.coeffPart '' {w : B.Var n s → ℝ | B.Allowed w} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_image, B.feasible_iff_finite, and_comm]
  rw [he]
  apply (B.isCompact_allowed n s).image
  apply continuous_pi
  intro a
  exact continuous_apply (Sum.inl a : B.Var n s)

end Tables
end HeineShephard.Curvature
