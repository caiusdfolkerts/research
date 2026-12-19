module

public import HeineShephard.Operator.RobinTransfer

/-!
# Enumeration of the Robin frequencies

Index j starts at one. The auxiliary index zero gives frequency zero,
which does not give a nonzero eigenfunction.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HeineShephard.Spectral.Robin

def frequency (r s : ℝ) (j : ℕ) := Function.invFun (angle r s) (j * π / 2)

def level (r s : ℝ) (j : ℕ) := symbolValue s (frequency r s j)

variable {r s k t : ℝ} {j : ℕ}

theorem angle_mono (hr : 0 < r) (hs : 0 < s) : StrictMono (angle r s) :=
  fun _ _ h => add_lt_add (mul_lt_mul_of_pos_left h hr)
    (arctan_strictMono (mul_lt_mul_of_pos_left h hs))

theorem frequency_eq (hr : 0 < r) (hs : 0 < s) (j : ℕ) :
    r * frequency r s j + arctan (s * frequency r s j) = (j:ℝ) * π / 2 := by
  let y := (j:ℝ) * π / 2
  have hy : 0 ≤ y := by unfold y; positivity
  have hc : Continuous (angle r s) := by unfold angle; fun_prop
  have hb : y ∈ Icc (angle r s 0) (angle r s (y/r)) := by
    constructor
    · simpa [angle] using hy
    · rw [angle,mul_div_cancel₀ _ hr.ne']
      exact le_add_of_nonneg_right (arctan_nonneg.mpr (by positivity))
  obtain ⟨k,_,hk⟩ := intermediate_value_Icc (div_nonneg hy hr.le) hc.continuousOn hb
  exact Function.invFun_eq (f := angle r s) ⟨k,hk⟩

theorem frequency_unique (hr : 0 < r) (hs : 0 < s) (j : ℕ) :
    r*k + arctan (s*k) = (j:ℝ)*π/2 ↔ k = frequency r s j :=
  ⟨fun h => (angle_mono hr hs).injective (h.trans (frequency_eq hr hs j).symm),
    fun h => h.symm ▸ frequency_eq hr hs j⟩

theorem frequency_strictMono (hr : 0 < r) (hs : 0 < s) : StrictMono (frequency r s) := by
  intro i j hij
  apply (angle_mono hr hs).lt_iff_lt.mp
  unfold angle
  rw [frequency_eq hr hs,frequency_eq hr hs]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) pi_pos) zero_lt_two

theorem frequency_zero (hr : 0 < r) (hs : 0 < s) : frequency r s 0 = 0 := by
  symm
  rw [← frequency_unique hr hs]
  simp

theorem frequency_pos (hr : 0 < r) (hs : 0 < s) (hj : 0 < j) : 0 < frequency r s j :=
  (frequency_zero hr hs).symm.trans_lt (frequency_strictMono hr hs hj)

theorem frequency_nonneg (hr : 0 < r) (hs : 0 < s) (j : ℕ) : 0 ≤ frequency r s j :=
  (frequency_zero hr hs).symm.trans_le ((frequency_strictMono hr hs).monotone (Nat.zero_le j))

theorem frequency_bounds (hr : 0 < r) (hs : 0 < s) (hj : 0 < j) :
    ((j:ℝ)-1)*π/(2*r) < frequency r s j ∧ frequency r s j < (j:ℝ)*π/(2*r) := by
  have he := frequency_eq hr hs j
  have hp := mul_pos hs (frequency_pos hr hs hj)
  rw [div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor
  · linarith [arctan_lt_pi_div_two (s * frequency r s j)]
  · linarith [arctan_pos.mpr hp]

theorem frequency_sin (hr : 0 < r) (hs : 0 < s) (j : ℕ) :
    sin (2 * angle r s (frequency r s j)) = 0 := by
  rw [angle,frequency_eq hr hs,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact sin_nat_mul_pi j

theorem frequency_of_sin (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
    (h : sin (2 * angle r s k) = 0) : ∃ j : ℕ, 0 < j ∧ k = frequency r s j := by
  obtain ⟨z,hz⟩ := sin_eq_zero_iff.mp h
  have h₀ : 0 < angle r s k := add_pos (mul_pos hr hk) (arctan_pos.mpr (mul_pos hs hk))
  have hz' : 0 < (z:ℝ) := pos_of_mul_pos_left (hz.symm ▸ mul_pos zero_lt_two h₀) pi_pos.le
  have hz₀ : 0 < z := by exact_mod_cast hz'
  refine ⟨z.toNat,by omega,(frequency_unique hr hs _).mp ?_⟩
  rw [show (z.toNat:ℝ) = z by exact_mod_cast Int.toNat_of_nonneg hz₀.le,hz]
  unfold angle
  ring

theorem symbol_mono (s : ℝ) : StrictMonoOn (symbolValue s) (Ici 0) := by
  intro x hx y _ hxy
  have h := pow_lt_pow_left₀ hxy (mem_Ici.mp hx) (by norm_num : (2:ℕ) ≠ 0)
  rw [symbolValue,symbolValue,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem level_strictMono (hr : 0 < r) (hs : 0 < s) : StrictMono (level r s) :=
  fun i j hij => symbol_mono s (frequency_nonneg hr hs i) (frequency_nonneg hr hs j)
    (frequency_strictMono hr hs hij)

end HeineShephard.Spectral.Robin
