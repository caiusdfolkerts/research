module

public import HeineShephard.Curvature.Generators

/-!
# Existence of a compatible array of moments

The finite levels impose no consistency on separately chosen witnesses.
We put their zero extensions in a common product of compact intervals and
take the intersection of the nested sets of admissible arrays. The same
compactness argument pushes strict positivity to a single finite level.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature.Tables

open VolumePolynomials MvPolynomial Set

variable {n d s : ℕ} (B : Tables d)

def box (n : ℕ) : Set (B.Moments n) :=
  Set.pi Set.univ fun _ => Set.pi Set.univ fun a => Set.Icc (-|(B.bound a : ℝ)|) |(B.bound a : ℝ)|

theorem isCompact_box (n : ℕ) : IsCompact (B.box n) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem continuous_restrict (c : Coefficients n d) (s : ℕ) :
    Continuous (B.restrict s c) := by
  apply continuous_pi
  intro r
  rcases r with a | ⟨i, a⟩
  · exact continuous_const
  · exact (continuous_apply a.val).comp (continuous_apply i)

theorem isClosed_passes (c : Coefficients n d) (s : ℕ) :
    IsClosed {y | B.Passes c y s} := by
  simp only [B.passes_iff_allowed]
  exact (B.isClosed_allowed n s).preimage (B.continuous_restrict c s)

theorem extend_mem_box (w : B.Var n s → ℝ) (hw : B.Allowed w) :
    B.extend w ∈ B.box n := by
  intro i _ a _
  rw [Set.mem_Icc, ← abs_le]
  by_cases ha : a ∈ B.active s
  · exact (((B.allowed_iff_passes_extend w).mp hw).moment i a ha).trans (le_abs_self _)
  · simp [extend, ha]

theorem feasible_iff_box (c : Coefficients n d) (s : ℕ) :
    B.Feasible c s ↔ (B.box n ∩ {y | B.Passes c y s}).Nonempty := by
  constructor
  · intro h
    obtain ⟨w, rfl, hw⟩ := (B.feasible_iff_finite c s).mp h
    exact ⟨_, B.extend_mem_box w hw, (B.allowed_iff_passes_extend w).mp hw⟩
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy⟩

/-- Every sequence of nonempty independent finite feasibility problems gives one
compatible full solution, with no hypothesis of compatible finite witnesses. -/
theorem all_feasible_iff_compatible (c : Coefficients n d) :
    (∀ s, B.Feasible c s) ↔ ∃ y, B.Compatible c y := by
  constructor
  · intro h
    let D := fun s => B.box n ∩ {y | B.Passes c y s}
    have hd (s : ℕ) : D (s + 1) ⊆ D s := fun _ hy => ⟨hy.1, hy.2.mono (Nat.le_succ s)⟩
    have hn (s : ℕ) : (D s).Nonempty := (B.feasible_iff_box c s).mp (h s)
    have hc (s : ℕ) : IsClosed (D s) := (B.isCompact_box n).isClosed.inter (B.isClosed_passes c s)
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      D hd hn ((B.isCompact_box n).inter_right (B.isClosed_passes c 0)) hc
    exact ⟨z, fun s => ((Set.mem_iInter.mp hz) s).2⟩
  · rintro ⟨y, hy⟩ s
    exact ⟨y, hy s⟩

/-- Compact descent of strict positivity. This is applied to a rational
polynomial, but no polynomial hypothesis is needed for this part. -/
theorem positive_iff_finite {p : Coefficients n d → ℝ} (hp : Continuous p) :
    (∀ c, (∀ s, B.Feasible c s) → 0 < p c) ↔
      ∃ s, ∀ c, B.Feasible c s → 0 < p c := by
  constructor
  · intro h
    by_contra! hbad
    let D := fun s => {c : Coefficients n d | B.Feasible c s} ∩ {c | p c ≤ 0}
    have hd (s : ℕ) : D (s + 1) ⊆ D s := fun _ hx => ⟨hx.1.mono (Nat.le_succ s), hx.2⟩
    have hn (s : ℕ) : (D s).Nonempty := hbad s
    have hc (s : ℕ) : IsCompact (D s) :=
      (B.isCompact_feasible n s).inter_right (isClosed_le hp continuous_const)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      D hd hn (hc 0) (fun s => (hc s).isClosed)
    exact (h x fun s => (Set.mem_iInter.mp hx s).1).not_ge (Set.mem_iInter.mp hx 0).2
  · rintro ⟨s, hs⟩ c hc
    exact hs c (hc s)

variable {B} {c : Coefficients n d} {y : B.Moments n}

theorem Compatible.simplex (h : B.Compatible c y) : InSimplex c := (h 0).simplex

theorem Compatible.moment (h : B.Compatible c y) (i : Fin n) (a : B.Mode) :
    |y i a| ≤ (B.bound a : ℝ) :=
  (h a.val.1).moment i a (B.mem_active.mpr le_rfl)

theorem Compatible.support (h : B.Compatible c y) (i : Fin n)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : 0 < j) :
    let p := B.candidate (y i) k
    let u := B.point ℝ j
    0 ≤ eval u p ∧ eval u p ≤ (radius d : ℝ) ∧ (curvatureAt p u).PosSemidef :=
  (h (max k j)).support i k hk (le_max_left _ _) j hj (le_max_right _ _)

theorem Compatible.volume (h : B.Compatible c y) (k : ℕ) (hk : 0 < k) (a : MultiIndex n d) :
    (c a - predicted (fun i => B.candidate (y i) k) (exponent a)) ^ 2 ≤
      (tolerance d : ℝ) ^ 2 * (B.errorSq k : ℝ) :=
  (h k).volume k hk le_rfl a

end HeineShephard.Curvature.Tables
