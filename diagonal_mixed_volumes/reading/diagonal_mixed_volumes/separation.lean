module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Diagonal separation on a normalized coefficient cone

On the slice where the coordinates sum to one, a rank-one-over-diagonal
Rayleigh quotient with full numerator is the reciprocal of its diagonal
energy. Rational positive diagonal energies detect every point outside a
compact normalized locus, including points with some zero coordinates. -/

namespace Diagonal.Separation

variable {ι : Type*} [Fintype ι]

/-- The diagonal quadratic form with the indicated real weights. -/
def energy (w x : ι → ℝ) : ℝ := ∑ i, w i * (x i)^2

/-- Each positive rational diagonal energy is at least its infimum on the
locus. For a compact nonempty locus the infimum is attained. -/
def passes (S : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  ∀ w : ι → ℚ, (∀ i, 0 < w i) →
    ∃ y ∈ S, energy (fun i => (w i : ℝ)) y ≤ energy (fun i => (w i : ℝ)) x

private def sqError (x y : ι → ℝ) : ℝ := ∑ i, (y i - x i)^2

private lemma sqError_pos {x y : ι → ℝ} (h : y ≠ x) : 0 < sqError x y := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
    by_contra! h'
    exact h (funext h')
  have hle : (y i - x i)^2 ≤ sqError x y :=
    Finset.single_le_sum (f := fun j => (y j - x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)) hle

private lemma reciprocal_identity (b z : ι → ℝ) (hb : ∀ i, 0 < b i) :
    (∑ i, (z i - b i)^2 / b i) =
      energy (fun i => (b i)⁻¹) z - 2 * (∑ i, z i) + ∑ i, b i := by
  unfold energy
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [ne_of_gt (hb i)]
  ring

/-- A point passing every rational test can be approximated in squared
Euclidean distance at any prescribed tolerance. Upper rational rounding
keeps all reciprocal weights finite at zero coordinates. -/
private lemma approximate_of_passes {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (hp : passes S x) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ y ∈ S, sqError x y ≤ 6 * (Fintype.card ι : ℝ) * η := by
  classical
  have hchoice (i : ι) : ∃ q : ℚ, x i < (q : ℝ) ∧ (q : ℝ) < x i + η :=
    exists_rat_btwn (lt_add_of_pos_right _ hη)
  choose q hlo hhi using hchoice
  let b : ι → ℝ := fun i => (q i : ℝ)
  have hlo' (i) : x i ≤ b i := (hlo i).le
  have hhi' (i) : b i ≤ x i + η := (hhi i).le
  have hb (i) : 0 < b i := lt_of_le_of_lt (hx_nonneg i) (hlo i)
  have hx₁ (i) : x i ≤ 1 := by
    rw [← hx_sum]
    exact Finset.single_le_sum (f := x) (fun j _ => hx_nonneg j) (Finset.mem_univ i)
  have hb₂ (i) : b i ≤ 2 := by linarith [hhi' i, hx₁ i]
  obtain ⟨y, hy, henergy⟩ := hp (fun i => (q i)⁻¹) (by
    intro i
    apply inv_pos.mpr
    have h : (0 : ℝ) < (q i : ℝ) := hb i
    exact_mod_cast h)
  have henergy' : energy (fun i => (b i)⁻¹) y ≤ energy (fun i => (b i)⁻¹) x := by
    simpa [b] using henergy
  have hcompare : (∑ i, (y i - b i)^2 / b i) ≤ ∑ i, (x i - b i)^2 / b i := by
    rw [reciprocal_identity b y hb, reciprocal_identity b x hb, hS_sum y hy, hx_sum]
    linarith
  have hweight (i) : (x i - b i)^2 / b i ≤ η := by
    apply le_trans _ (show b i - x i ≤ η by linarith [hhi' i])
    apply (div_le_iff₀ (hb i)).2
    nlinarith [mul_nonneg (hx_nonneg i) (sub_nonneg.mpr (hlo' i))]
  have hbound : (∑ i, (y i - b i)^2 / b i) ≤ (Fintype.card ι : ℝ) * η := by
    calc
      _ ≤ ∑ i, (x i - b i)^2 / b i := hcompare
      _ ≤ ∑ _i : ι, η := Finset.sum_le_sum (fun i _ => hweight i)
      _ = _ := by simp
  have hxerr (i) : (x i - b i)^2 ≤ η := by
    have h₀ : 0 ≤ b i - x i := sub_nonneg.mpr (hlo' i)
    have h₁ : b i - x i ≤ η := by linarith [hhi' i]
    nlinarith [mul_nonneg h₀ (show 0 ≤ 1 - (b i - x i) by linarith)]
  have hyerr (i) : (y i - b i)^2 ≤ 2 * ((y i - b i)^2 / b i) := by
    have h₀ : 0 ≤ (y i - b i)^2 / b i := div_nonneg (sq_nonneg _) (hb i).le
    calc
      _ = ((y i - b i)^2 / b i) * b i := (div_mul_cancel₀ _ (ne_of_gt (hb i))).symm
      _ ≤ ((y i - b i)^2 / b i) * 2 := mul_le_mul_of_nonneg_left (hb₂ i) h₀
      _ = _ := mul_comm _ _
  refine ⟨y, hy, ?_⟩
  calc
    sqError x y ≤ ∑ i, (4 * ((y i - b i)^2 / b i) + 2 * η) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (y i - b i + (x i - b i)), hxerr i, hyerr i]
    _ = 4 * (∑ i, (y i - b i)^2 / b i) + (Fintype.card ι : ℝ) * (2 * η) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ _ := by linarith

/-- Rational diagonal energies characterize any compact locus of normalized
nonnegative arrays. The full numerator equals one on this slice. -/
theorem mem_iff_passes {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hcompact : IsCompact S) (_hS_nonneg : ∀ y ∈ S, ∀ i, 0 ≤ y i)
    (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    x ∈ S ↔ passes S x := by
  classical
  constructor
  · intro hx w _
    exact ⟨x, hx, le_rfl⟩
  · intro hp
    obtain ⟨y, hy, _⟩ := hp (fun _ => 1) (fun _ => by decide)
    have hcont : Continuous (sqError x) := by
      unfold sqError
      fun_prop
    obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn ⟨y, hy⟩ hcont.continuousOn
    by_contra hnot
    have hδ : 0 < sqError x z := sqError_pos (fun h => hnot (h ▸ hz))
    let N : ℝ := Fintype.card ι
    let η := min 1 (sqError x z / (12 * (N + 1)))
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hden : 0 < 12 * (N + 1) := by linarith
    have hη : 0 < η := lt_min (by norm_num) (div_pos hδ hden)
    have hη₁ : η ≤ 1 := min_le_left _ _
    have hsmall : η * (12 * (N + 1)) ≤ sqError x z :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    obtain ⟨v, hv, hdist⟩ := approximate_of_passes hS_sum hx_nonneg hx_sum hp hη hη₁
    have hlower : sqError x z ≤ sqError x v := hmin hv
    change sqError x v ≤ 6 * N * η at hdist
    nlinarith [mul_nonneg hN hη.le]

/-- A nonmember violates a homogeneous diagonal quadratic with positive
rational weights and coefficient. The inequality is valid on the entire
compact locus. -/
theorem exists_rational_diagonal_separator {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hcompact : IsCompact S) (hne : S.Nonempty)
    (hS_nonneg : ∀ y ∈ S, ∀ i, 0 ≤ y i) (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) (hout : x ∉ S) :
    ∃ (w : ι → ℚ) (c : ℚ), (∀ i, 0 < w i) ∧ 0 < c ∧
      (∀ y ∈ S, (∑ i, y i)^2 ≤ (c : ℝ) * energy (fun i => (w i : ℝ)) y) ∧
      (c : ℝ) * energy (fun i => (w i : ℝ)) x < (∑ i, x i)^2 := by
  classical
  have hn := (mem_iff_passes hcompact hS_nonneg hS_sum hx_nonneg hx_sum).not.mp hout
  unfold passes at hn
  push Not at hn
  obtain ⟨w, hw, hgap⟩ := hn
  let W : ι → ℝ := fun i => (w i : ℝ)
  have hc : Continuous (energy W) := by unfold energy; fun_prop
  obtain ⟨z, hz, hzmin⟩ := hcompact.exists_isMinOn hne hc.continuousOn
  obtain ⟨r, hrx, hrz⟩ : ∃ r : ℚ, energy W x < (r : ℝ) ∧ (r : ℝ) < energy W z :=
    exists_rat_btwn (hgap z hz)
  have hnonneg : 0 ≤ energy W x := by
    unfold energy
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (show 0 ≤ W i by dsimp [W]; exact_mod_cast (hw i).le) (sq_nonneg _)
  have hr : (0 : ℝ) < r := lt_of_le_of_lt hnonneg hrx
  have hrq : 0 < r := by exact_mod_cast hr
  refine ⟨w, r⁻¹, hw, inv_pos.mpr hrq, ?_, ?_⟩
  · intro y hy
    rw [hS_sum y hy, one_pow, Rat.cast_inv, inv_mul_eq_div]
    exact (one_le_div hr).mpr (hrz.le.trans (hzmin hy))
  · rw [hx_sum, one_pow, Rat.cast_inv, inv_mul_eq_div]
    exact (div_lt_one hr).mpr hrx

/-- On the nonnegative unit-sum slice, positive rational full-numerator
diagonal inequalities valid throughout a compact nonempty set cut out that
set exactly. -/
theorem mem_iff_diagonal_inequalities {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hcompact : IsCompact S) (hne : S.Nonempty)
    (hS_nonneg : ∀ y ∈ S, ∀ i, 0 ≤ y i) (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    x ∈ S ↔ ∀ (w : ι → ℚ) (c : ℚ), (∀ i, 0 < w i) → 0 < c →
      (∀ y ∈ S, (∑ i, y i)^2 ≤ (c : ℝ) * energy (fun i => (w i : ℝ)) y) →
      (∑ i, x i)^2 ≤ (c : ℝ) * energy (fun i => (w i : ℝ)) x := by
  constructor
  · exact fun hx _ _ _ _ h => h x hx
  · intro h
    by_contra hout
    obtain ⟨w, c, hw, hc, hvalid, hfail⟩ :=
      exists_rational_diagonal_separator hcompact hne hS_nonneg hS_sum hx_nonneg hx_sum hout
    exact hfail.not_ge (h w c hw hc hvalid)

end Diagonal.Separation
