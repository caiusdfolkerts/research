module

public import Diagonal.Geometry.Core
public import Diagonal.Separation

@[expose] public section

/-!
# Sharp quadratic inequalities for the mixed volumes of actual convex bodies

The constant is an extremum over the section of the geometric realization cone.
The proof of sufficiency uses only the full numerator, via rational diagonal
separation. The arbitrary numerators give the remaining sharp inequalities.
-/

open Set VolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

open Diagonal.Separation (energy)

/-- The selected numerator is written in raw mixed entries, without multinomial factors. -/
def ratio {ι : Type*} [Fintype ι] (J : Finset ι) (w v : ι → ℝ) : ℝ :=
  (∑ i ∈ J, v i)^2 / energy w v

def sharpConstant (n d : ℕ) (J : Finset (MultiIndex n d)) (w : Coefficients n d) : ℝ :=
  sSup (ratio J w '' mixedSlice n d)

theorem energy_pos {ι : Type*} [Fintype ι] {w v : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hv : v ≠ 0) : 0 < energy w v := by
  classical
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

theorem ne_zero_of_sum_one {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hs : ∑ i, x i = 1) : x ≠ 0 := by
  rintro rfl
  simp at hs

theorem continuousOn_ratio {n d : ℕ} (J : Finset (MultiIndex n d)) {w : Coefficients n d}
    (hw : ∀ α, 0 < w α) : ContinuousOn (ratio J w) (mixedSlice n d) := by
  apply ContinuousOn.div
  · exact (show Continuous (fun v : Coefficients n d => (∑ i ∈ J, v i)^2) by
      fun_prop).continuousOn
  · exact (show Continuous (energy w) by unfold energy; fun_prop).continuousOn
  · intro y hy
    exact (energy_pos hw (ne_zero_of_sum_one (mixedSlice_sum hy))).ne'

/-- The supremum defining every sharp constant is realized by a geometric array. -/
theorem sharpConstant_attained (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ α, 0 < w α) :
    ∃ z ∈ mixedSlice n d, sharpConstant n d J w = ratio J w z ∧
      ∀ y ∈ mixedSlice n d, ratio J w y ≤ ratio J w z :=
  (isCompact_mixedSlice n d hd).exists_sSup_image_eq_and_ge
    (mixedSlice_nonempty n d hn hd) (continuousOn_ratio J hw)

theorem energy_smul {ι : Type*} [Fintype ι] (w v : ι → ℝ) (a : ℝ) :
    energy w (a • v) = a^2 * energy w v := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem ratio_smul {ι : Type*} [Fintype ι] (J : Finset ι) (w v : ι → ℝ)
    {a : ℝ} (ha : a ≠ 0) : ratio J w (a • v) = ratio J w v := by
  simp only [ratio, energy_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ha)

/-- For strictly positive weights the genuine geometric arrays satisfy the sharp inequality. -/
theorem sharp_inequality {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {v : Coefficients n d} (hv : v ∈ mixedLocus n d) (J : Finset (MultiIndex n d))
    {w : Coefficients n d} (hw : ∀ α, 0 < w α) :
    (∑ α ∈ J, v α)^2 ≤ sharpConstant n d J w * energy w v := by
  by_cases hv0 : v = 0
  · simp [hv0, energy]
  have hs := sum_pos_of_nonzero (mixedLocus_nonneg hv) hv0
  have hnorm := normalized_mem_mixedSlice hd hv hs
  obtain ⟨z, _, hval, hmax⟩ := sharpConstant_attained n d hn hd J hw
  have hle := hmax _ hnorm
  rw [ratio_smul J w v (inv_ne_zero hs.ne'), ← hval] at hle
  exact (div_le_iff₀ (energy_pos hw hv0)).mp hle

private theorem normalized_passes_of_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {v : Coefficients n d} (hv : v ≠ 0) (hs : 0 < ∑ α, v α)
    (h : ∀ w : MultiIndex n d → ℚ, (∀ α, 0 < w α) →
      (∑ α, v α)^2 ≤ sharpConstant n d Finset.univ (fun α => (w α : ℝ)) *
        energy (fun α => (w α : ℝ)) v) :
    Diagonal.Separation.passes (mixedSlice n d) ((∑ α, v α)⁻¹ • v) := by
  intro w hw
  let W : Coefficients n d := fun α => (w α : ℝ)
  have hW (α) : 0 < W α := by
    change (0 : ℝ) < (w α : ℝ)
    exact_mod_cast hw α
  let x := (∑ α, v α)⁻¹ • v
  have hxsum : ∑ α, x α = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
  have hxpos := energy_pos hW (ne_zero_of_sum_one hxsum)
  obtain ⟨z, hz, hval, _⟩ := sharpConstant_attained n d hn hd Finset.univ hW
  have hzsum := mixedSlice_sum hz
  have hzpos := energy_pos hW (ne_zero_of_sum_one hzsum)
  have hle : ratio Finset.univ W v ≤ sharpConstant n d Finset.univ W :=
    (div_le_iff₀ (energy_pos hW hv)).mpr (h w hw)
  have hratio : ratio Finset.univ W x ≤ ratio Finset.univ W z := by
    rw [show ratio Finset.univ W x = ratio Finset.univ W v from
      ratio_smul _ _ _ (inv_ne_zero hs.ne'), ← hval]
    exact hle
  simp only [ratio, hxsum, hzsum, one_pow] at hratio
  exact ⟨z, hz, (one_div_le_one_div hxpos hzpos).mp hratio⟩

/-- The full numerator alone suffices. This statement includes arrays on every coordinate
face and the zero array, with its point-body realization. -/
theorem mixedLocus_iff_full_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    v ∈ mixedLocus n d ↔ (∀ α, 0 ≤ v α) ∧
      ∀ w : MultiIndex n d → ℚ, (∀ α, 0 < w α) →
        (∑ α, v α)^2 ≤ sharpConstant n d Finset.univ (fun α => (w α : ℝ)) *
          energy (fun α => (w α : ℝ)) v := by
  constructor
  · intro hv
    exact ⟨mixedLocus_nonneg hv, fun w hw =>
      sharp_inequality hn hd hv Finset.univ (fun α => by exact_mod_cast hw α)⟩
  · rintro ⟨hpos, hall⟩
    by_cases hz : v = 0
    · simpa [hz] using zero_mem_mixedLocus n d hd
    have hs := sum_pos_of_nonzero hpos hz
    have hp := normalized_passes_of_sharp hn hd hz hs hall
    have HX : (∑ α, v α)⁻¹ • v ∈ mixedSlice n d := by
      apply (Diagonal.Separation.mem_iff_passes (isCompact_mixedSlice n d hd)
        (fun _ hy => mixedSlice_nonneg hy) (fun _ hy => mixedSlice_sum hy) ?_ ?_).mpr hp
      · intro α
        exact mul_nonneg (inv_nonneg.mpr hs.le) (hpos α)
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    have hv := smul_mem_mixedLocus hd HX.1 hs.le
    simpa only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] using hv

/-- Finite subsets and positive rational diagonal weights characterize the literal volume
polynomial of a common tuple of compact convex bodies, in every positive dimension. -/
theorem realizes_iff_sharp_diagonals {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    (∃ K : Fin n → Body d, Realizes K (ordinary v)) ↔ (∀ α, 0 ≤ v α) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ α, 0 < w α) →
        (∑ α ∈ J, v α)^2 ≤ sharpConstant n d J (fun α => (w α : ℝ)) *
          energy (fun α => (w α : ℝ)) v := by
  change v ∈ mixedLocus n d ↔ _
  constructor
  · intro hv
    exact ⟨mixedLocus_nonneg hv, fun J w hw =>
      sharp_inequality hn hd hv J (fun α => by exact_mod_cast hw α)⟩
  · rintro ⟨hpos, h⟩
    exact (mixedLocus_iff_full_sharp hn hd v).mpr ⟨hpos, h Finset.univ⟩

end Diagonal.Geometry
