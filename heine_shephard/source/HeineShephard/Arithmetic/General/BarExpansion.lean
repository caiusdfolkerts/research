module

public import HeineShephard.Arithmetic.General.PrintedEquations

/-!
# Passing from finite zonogons to the word series in mixed area

For each finite subset of words, the omitted generators are controlled
by the omitted vertical mass times a fixed unit square. Monotonicity and
linearity give a two-sided estimate for the mixed area against any body.
-/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.BodySupport MixedVolume Filter Topology

namespace HeineShephard.Arithmetic.General.Printed

variable {s m : ℕ}

def square : K2 := bar (1,0) + bar (0,1)

theorem support_square (w : Word s) (l : L2) :
    support (bar (dir w)) l ≤ support square l := by
  have h : dir w = slope w • ((1,0) : P2) + ((0,1) : P2) := by ext <;> simp [dir]
  have h' : 0 ≤ slope w := (one_div_pos.mpr (r_pos s)).le.trans (slope_bounds _).1
  rw [h,square,SeriesSupport.support_add,support_bar,support_bar,support_bar,
    map_add,map_smul,smul_eq_mul]
  apply le_trans (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2))
  rw [add_div,abs_mul,abs_of_nonneg h']
  exact add_le_add
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (slope_bounds _).2)
      (by norm_num)) le_rfl

variable (e : Program s m) [Proper e]

def part (i : State m) (A : Finset (Word s)) : K2 :=
  ∑ w ∈ A, atom e i w • bar (dir w)

def remainder (i : State m) (A : Finset (Word s)) : ℝ :=
  (∑' w, atom e i w) - ∑ w ∈ A, atom e i w

theorem remainder_nonneg (h : StrictRow e) (i : State m) (A : Finset (Word s)) :
    0 ≤ remainder e i A :=
  sub_nonneg.mpr ((atom_summable e i).sum_le_tsum A (fun w _ => atom_nonneg e h i w))

theorem remainder_tendsto (i : State m) : Tendsto (remainder e i) atTop (𝓝 0) := by
  have hs : Tendsto (fun A : Finset (Word s) => ∑ w ∈ A, atom e i w) atTop
      (𝓝 (∑' w, atom e i w)) := (atom_summable e i).hasSum
  unfold remainder
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' w, atom e i w)).sub hs

theorem segment_sum (h : StrictRow e) (i : State m) (l : L2) :
    HasSum (fun w => atom e i w * support (bar (dir w)) l) (support (K e i) l) := by
  rw [K_eq e h,SeriesSupport.support_smul _ _ (Rat.cast_pos.mpr (factor_pos e)).le]
  apply (support_sum e i l).congr_fun
  intro w
  rw [support_bar]
  ring

omit [Proper e] in
theorem part_support (h : StrictRow e) (i : State m) (A : Finset (Word s)) (l : L2) :
    support (part e i A) l = ∑ w ∈ A, atom e i w * support (bar (dir w)) l := by
  simp only [part,SeriesSupport.support_sum,SeriesSupport.support_smul _ _ (atom_nonneg e h i _)]

theorem part_lower (h : StrictRow e) (i : State m) (A : Finset (Word s)) :
    (part e i A : Set P2) ⊆ K e i := by
  intro x hx
  apply (mem_iff_le_support _).mpr
  intro l
  apply (le_support _ l hx).trans
  rw [part_support e h,← (segment_sum e h i l).tsum_eq]
  apply (segment_sum e h i l).summable.sum_le_tsum
  intro w _
  rw [support_bar]
  exact mul_nonneg (atom_nonneg e h i w) (by positivity)

theorem part_upper (h : StrictRow e) (i : State m) (A : Finset (Word s)) :
    (K e i : Set P2) ⊆ (part e i A + remainder e i A • square : K2) := by
  intro x hx
  apply (mem_iff_le_support _).mpr
  intro l
  apply (le_support _ l hx).trans
  rw [SeriesSupport.support_add,part_support e h,
    SeriesSupport.support_smul _ _ (remainder_nonneg e h i A)]
  have hs := ((atom_summable e i).hasSum.mul_right
    (support square l)).sub (segment_sum e h i l)
  have hh := hs.summable.sum_le_tsum A (fun w _ =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (support_square w l) (atom_nonneg e h i w)))
  rw [hs.tsum_eq,Finset.sum_sub_distrib,← Finset.sum_mul] at hh
  rw [remainder,sub_mul]
  linarith

theorem polar_expansion (h : StrictRow e) (i : State m) (L : K2) :
    HasSum (fun w => atom e i w * polar (bar (dir w)) L) (polar (K e i) L) := by
  have hs : Tendsto (fun A => polar (K e i) L - remainder e i A * polar square L)
      atTop (𝓝 (polar (K e i) L)) := by
    simpa using (tendsto_const_nhds (x := polar (K e i) L)).sub
      ((remainder_tendsto e i).mul_const (polar square L))
  have hp (A : Finset (Word s)) :
      polar (part e i A) L = ∑ w ∈ A, atom e i w * polar (bar (dir w)) L := by
    simp only [part,polar_sum_left,polar_smul_left _ _ (atom_nonneg e h i _)]
  change Tendsto (fun A : Finset (Word s) =>
    ∑ w ∈ A, atom e i w * polar (bar (dir w)) L) atTop (𝓝 (polar (K e i) L))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hs tendsto_const_nhds ?_ ?_
  · intro A
    have hu := polar_mono_left (part_upper e h i A) L
    rw [polar_add_left,hp,polar_smul_left _ _ (remainder_nonneg e h i A)] at hu
    exact sub_le_iff_le_add.mpr hu
  · intro A
    exact (hp A).symm.le.trans (polar_mono_left (part_lower e h i A) L)

end HeineShephard.Arithmetic.General.Printed
