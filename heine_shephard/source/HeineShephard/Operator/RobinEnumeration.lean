module

public import HeineShephard.Operator.RobinFrequencies
public import HeineShephard.Operator.RobinFourier

/-!
# Successive eigenvalues of the comparison compression

All eigenvalues are enumerated exactly once, and the mode in each
eigenspace is unique up to a nonzero scalar almost everywhere.
The fixed-index asymptotic uses the same half-length r as Lemma 5.6.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HeineShephard.Spectral.Robin

def eigenvalues (r s : ℝ) := {t | ∃ f, Eigen r s t f}

variable {r s t : ℝ} {j : ℕ} {f : ℝ → ℝ}

theorem frequency_mode (hr : 0 < r) (hs : 0 < s) (hj : 0 < j) :
    Eigen r s (level r s j) (mode r s (frequency r s j)) :=
  mode_eigen hs hr (frequency_pos hr hs hj) (frequency_sin hr hs j)

theorem Eigen.enumerate (he : Eigen r s t f) (hr : 0 < r) (hs : 0 < s) :
    ∃ j : ℕ, 0 < j ∧ t = level r s j ∧
      ∃ c : ℝ, c ≠ 0 ∧ f =ᵐ[volume] c • mode r s (frequency r s j) := by
  obtain ⟨k,hk,h,ht,hf⟩ := he.is_mode hs
  obtain ⟨j,hj,rfl⟩ := frequency_of_sin hr hs hk h
  exact ⟨j,hj,ht,hf⟩

theorem eigenvalue_iff (hr : 0 < r) (hs : 0 < s) :
    t ∈ eigenvalues r s ↔ ∃! j : ℕ, 0 < j ∧ t = level r s j := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨j,hj,he,_⟩ := hf.enumerate hr hs
    exact ⟨j,⟨hj,he⟩,fun _ h => (level_strictMono hr hs).injective (h.2.symm.trans he)⟩
  rintro ⟨j,⟨hj,rfl⟩,_⟩
  exact ⟨_,frequency_mode hr hs hj⟩

theorem simple (hr : 0 < r) (hs : 0 < s) (he : Eigen r s (level r s j) f) :
    ∃ c : ℝ, c ≠ 0 ∧ f =ᵐ[volume] c • mode r s (frequency r s j) := by
  obtain ⟨i,_,hi,h⟩ := he.enumerate hr hs
  rwa [(level_strictMono hr hs).injective hi]

theorem first_two (hr : 0 < r) (hs : 0 < s) :
    IsLeast (eigenvalues r s) (level r s 1) ∧
      IsLeast (eigenvalues r s ∩ Ioi (level r s 1)) (level r s 2) := by
  have hm := level_strictMono hr hs
  constructor
  · refine ⟨⟨_,frequency_mode hr hs zero_lt_one⟩,?_⟩
    intro a ha
    obtain ⟨i,⟨hi,rfl⟩,-⟩ := (eigenvalue_iff hr hs).mp ha
    exact hm.monotone hi
  refine ⟨⟨⟨_,frequency_mode hr hs (by decide)⟩,hm (by decide)⟩,?_⟩
  rintro a ⟨ha,hb⟩
  obtain ⟨i,⟨_,rfl⟩,-⟩ := (eigenvalue_iff hr hs).mp ha
  exact hm.monotone (hm.lt_iff_lt.mp hb)

theorem frequency_limit (hs : 0 < s) (j : ℕ) :
    Tendsto (fun r => frequency r s j) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => (j:ℝ)*π/2/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr using frequency_nonneg hr hs j
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  apply (le_div_iff₀ hr).mpr
  have h := arctan_nonneg.mpr (mul_nonneg hs.le (frequency_nonneg hr hs j))
  linarith [frequency_eq hr hs j]

theorem scaled_frequency_limit (hs : 0 < s) (j : ℕ) :
    Tendsto (fun r => r * frequency r s j) atTop (𝓝 ((j:ℝ)*π/2)) := by
  have ht := continuous_arctan.continuousAt.tendsto.comp ((frequency_limit hs j).const_mul s)
  have h := (tendsto_const_nhds (x := (j:ℝ)*π/2)).sub ht
  rw [mul_zero,arctan_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact sub_eq_iff_eq_add.mpr (frequency_eq hr hs j).symm

theorem scaled_level_limit (hs : 0 < s) (j : ℕ) :
    Tendsto (fun r => r^2 * level r s j) atTop (𝓝 (((j:ℝ)*π/2)^2)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    (((frequency_limit hs j).pow 2).const_mul (s^2))
  have ht := ((scaled_frequency_limit hs j).pow 2).div h (by norm_num)
  simpa only [Pi.div_def,mul_pow,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,div_one,
    mul_div_assoc,level,symbolValue] using ht

end HeineShephard.Spectral.Robin
