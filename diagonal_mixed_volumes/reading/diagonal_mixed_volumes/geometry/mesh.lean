module

public import Diagonal.Geometry.GridCoordinates
public import Diagonal.Geometry.GridSection

@[expose] public section

/-! # The finite lattice error bound for the actual sharp constants

The grid comprises tuples of hulls of nonempty subsets of the lattice box.
Zero arrays are omitted on normalization. Both sides of the bracket converge
without nesting the grids.
-/

open Set Filter VolumePolynomials
open scoped BigOperators Topology

noncomputable section

namespace Diagonal.Geometry

theorem positive_labels_index_nonempty (n d : ℕ) (hn : 0 < n) :
    Nonempty (MultiIndex n d) := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let f : Fin n → Fin (d+1) := fun j => if i = j then ⟨d, Nat.lt_succ_self _⟩ else 0
  refine ⟨⟨f, ?_⟩⟩
  have he (j) : (f j : ℕ) = if i = j then d else 0 := by
    by_cases h : i = j <;> simp [f, h]
  simp [he]

theorem sharpConstant_eq_ordinaryBest {n d : ℕ} (hd : 0 < d)
    (J : Finset (MultiIndex n d)) (w : Coefficients n d) :
    sharpConstant n d J w =
      GridBounds.best (meshWeight w) (meshNumerator J) (ordinarySlice n d) := by
  unfold sharpConstant GridBounds.best
  congr 1
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    let c := ordinary v
    have hc : c ∈ VolumeLocus n d := hv.1
    have hc0 : c ≠ 0 := by
      intro h
      apply ne_zero_of_sum_one (mixedSlice_sum hv)
      funext i
      have hh := congrFun h i
      change (multiplicity i : ℝ) * v i = 0 at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (multiplicity_pos i).ne')
    have hs := sum_pos_of_nonzero (volumeLocus_coefficients_nonnegative hc) hc0
    refine ⟨(∑ i, c i)⁻¹ • c, ⟨smul_mem_volumeLocus hd hc (inv_nonneg.mpr hs.le), ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    · rw [ordinaryRayRatio_smul _ _ c (inv_ne_zero hs.ne')]
      exact ratio_ordinary J w v
  · rintro ⟨p, hp, rfl⟩
    let v := fromOrdinary p
    have hvp : ordinary v = p := ordinary_fromOrdinary p
    have hv : v ∈ mixedLocus n d := by
      change ordinary v ∈ VolumeLocus n d
      rw [hvp]
      exact hp.1
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, ordinary_zero] at hvp
      exact ne_zero_of_sum_one hp.2 hvp.symm
    have hs := sum_pos_of_nonzero (mixedLocus_nonneg hv) hv0
    refine ⟨_, normalized_mem_mixedSlice hd hv hs, ?_⟩
    rw [ratio_smul J w v (inv_ne_zero hs.ne'), ← ratio_ordinary, hvp]

/-- Maximum on the ordinary normalized arrays of nonzero grid tuples, with the
numerator and denominator of the raw mixed-volume test. -/
def gridConstant (n d m : ℕ) (J : Finset (MultiIndex n d)) (w : Coefficients n d) : ℝ :=
  GridBounds.best (meshWeight w) (meshNumerator J) (ordinaryGridSlice n d m)

def upperGridConstant {n d : ℕ} (hn : 0 < n) (m : ℕ) (J : Finset (MultiIndex n d))
    (w : Coefficients n d) : ℝ :=
  letI := positive_labels_index_nonempty n d hn
  (1 + (GridBounds.errorCoefficient (meshWeight w) : ℝ) * (meshRho n d m - 1))^2 *
    gridConstant n d m J w

theorem geometric_grid_bracket {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ i, 0 < w i) :
    gridConstant n d m J w ≤ sharpConstant n d J w ∧
      sharpConstant n d J w ≤ upperGridConstant hn m J w := by
  let _ := positive_labels_index_nonempty n d hn
  rw [sharpConstant_eq_ordinaryBest hd]
  exact ordinary_grid_bracket hn hd hm (meshWeight_pos hw) (meshNumerator_nonneg J)

theorem geometric_grid_limits {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ i, 0 < w i) :
    Tendsto (fun m => gridConstant n d (m+1) J w) atTop (𝓝 (sharpConstant n d J w)) ∧
    Tendsto (fun m => upperGridConstant hn (m+1) J w) atTop (𝓝 (sharpConstant n d J w)) := by
  let _ := positive_labels_index_nonempty n d hn
  rw [sharpConstant_eq_ordinaryBest hd]
  simpa only [upperGridConstant, gridConstant, meshRho, GridBounds.meshInflation,
    Nat.cast_add, Nat.cast_one] using
    ordinary_grid_limits hn hd (meshWeight_pos hw) (meshNumerator_nonneg J)

/-- Every nonrealizable nonnegative array fails a positive-mesh upper test:
the finite-grid replacement of the sharp constant preserves completeness. -/
theorem realizes_iff_upper_grid_tests {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    (∃ K : Fin n → Body d, Realizes K (ordinary v)) ↔ (∀ i, 0 ≤ v i) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ i, 0 < w i) →
        ∀ m : ℕ, (∑ i ∈ J, v i)^2 ≤ upperGridConstant hn (m+1) J (fun i => (w i : ℝ)) *
          Separation.energy (fun i => (w i : ℝ)) v := by
  rw [realizes_iff_sharp_diagonals hn hd]
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun J w hw m => ?_⟩
    have hw' (i) : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    have he : 0 ≤ Separation.energy (fun i => (w i : ℝ)) v :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw' i).le (sq_nonneg _)
    exact (ht J w hw).trans (mul_le_mul_of_nonneg_right
      (geometric_grid_bracket hn hd (Nat.succ_pos m) J hw').2 he)
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun J w hw => ?_⟩
    have hw' (i) : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    exact ge_of_tendsto' ((geometric_grid_limits hn hd J hw').2.mul_const _) (ht J w hw)

end Diagonal.Geometry
