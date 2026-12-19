module

public import HeineShephard.Planar.MomentTails
public import HeineShephard.Scaling.Tail

/-! A common smoothing scale for two measures, chosen from a fixed finite family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real Scaling Spectral

/-- Energy retained after n probability convolutions, in units of the ambient energy e. -/
def retained (μ : Measure ℝ) (e : ℝ) (n : ℕ) := scalar (smoothMeasure μ n) / e

variable (μ ν : Measure ℝ) {e f : ℝ}

theorem retained_eq (he : 0 < e) (n : ℕ) :
    scalar (smoothMeasure μ n) = e * retained μ e n := by
  rw [retained,mul_div_cancel₀ _ he.ne']

theorem retained_zero (e : ℝ) : retained μ e 0 = scalar μ / e := rfl

theorem retained_nonneg (he : 0 < e) (n : ℕ) :
    0 ≤ retained μ e n := div_nonneg (scalar_nonneg _) he.le

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem retained_anti (he : 0 < e) : Antitone (retained μ e) :=
  fun _ _ h => div_le_div_of_nonneg_right (smooth_anti μ h) he.le

theorem retained_le_one (he : 0 < e) (h : scalar μ ≤ e) (n : ℕ) :
    retained μ e n ≤ 1 :=
  (retained_anti μ he (Nat.zero_le n)).trans ((div_le_one he).2 h)

/-- In this sequence, two profiles at scale j give a convolved energy at scale j+1. -/
def smoothingIndex : ℕ → ℕ
  | 0 => 0
  | j+1 => 2 * smoothingIndex j + 1

theorem common_scale (he : 0 < e) (hf : 0 < f) (h : scalar μ ≤ e) (g : scalar ν ≤ f)
    {δ : ℝ} {N : ℕ} (hN : 2 < (N:ℝ)*δ) :
    ∃ j < N, let n := smoothingIndex j
             retained μ e n - retained μ e (2*n+1) ≤ δ ∧
             retained ν f n - retained ν f (2*n+1) ≤ δ := by
  by_contra! hbad
  have aux (j : ℕ) (hj : j ≤ N) :
      retained μ e (smoothingIndex j) + retained ν f (smoothingIndex j) ≤ 2 - (j:ℝ)*δ := by
    induction j with
    | zero =>
      norm_num [smoothingIndex]
      linarith [retained_le_one μ he h 0,retained_le_one ν hf g 0]
    | succ j ih =>
      have hd := hbad j hj
      dsimp only at hd
      push Not at hd
      have hu := ih (by omega)
      have hm : smoothingIndex j ≤ 2 * smoothingIndex j + 1 := by omega
      rw [smoothingIndex,Nat.cast_succ]
      by_cases h' : retained μ e (smoothingIndex j) -
          retained μ e (2 * smoothingIndex j + 1) ≤ δ
      · linarith [hd h',retained_anti μ he hm]
      · linarith [retained_anti ν hf hm]
  linarith [aux N le_rfl,retained_nonneg μ he (smoothingIndex N),
    retained_nonneg ν hf (smoothingIndex N)]

def AllTails (a e L δ : ℝ) (N : ℕ) :=
  ∀ j < N, TailBound a e L δ (smoothingIndex j)

theorem allTails_eventually {a c δ : ℝ} (ha : 0 < a) (hc : a < c) (hd : 0 < δ)
    (N : ℕ) : ∀ᶠ L : ℝ in atTop, AllTails c (exp (-a*L)) L δ N := by
  have h : ∀ᶠ L : ℝ in atTop, ∀ j ∈ Finset.range N,
      TailBound c (exp (-a*L)) L δ (smoothingIndex j) :=
    (eventually_all_finset _).2 fun j _ => profile_tail_eventually ha hc hd (smoothingIndex j)
  simpa only [AllTails,Finset.mem_range] using h

end HeineShephard.Interaction
