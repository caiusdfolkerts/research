module

public import HeineShephard.Arithmetic.General.Virtual

/-! # The simultaneous positive and negative parts of the linear substitution -/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.BodySupport MixedVolume
open HeineShephard.Arithmetic.Six (pos neg pos_nonneg neg_nonneg pos_sub_neg)

namespace HeineShephard.Arithmetic.General.Virtual

variable {s m : ℕ} (e : Program s m) [Proper e]

def combine (j : State m) (f : ℚ → ℝ) : K2 :=
  ∑ i, f (basis e i j) • unsigned e i

def states (j : State m) : V := ⟨combine e j pos, combine e j neg⟩

theorem linear_apply (j : State m) (g : K2 → ℝ)
    (hg : ∀ (f : ℚ → ℝ), (∀ x, 0 ≤ f x) →
      g (combine e j f) = ∑ i, f (basis e i j) * g (unsigned e i)) :
    g (states e j).P - g (states e j).N =
      ∑ i, (basis e i j : ℝ) * g (unsigned e i) := by
  rw [states]
  dsimp only
  simp only [hg _ pos_nonneg,hg _ neg_nonneg,← Finset.sum_sub_distrib,← sub_mul,pos_sub_neg]

theorem states_support (j : State m) (l : L2) :
    support (states e j).P l - support (states e j).N l = series e j l / 2 := by
  rw [← support_linear]
  apply linear_apply e j (fun K => support K l)
  intro f hf
  simp only [combine, SeriesSupport.support_sum, SeriesSupport.support_smul _ _ (hf _)]

theorem states_breadth (j : State m) (l : L2) :
    breadth (states e j) l = series e j l := by
  rw [breadth,Arithmetic.breadth,Arithmetic.breadth,add_sub_add_comm,
    states_support,states_support,series_even]
  ring

theorem states_recurrence (j : State m) (l : L2) :
    breadth (states e j) l = (source e j : ℝ) * |l (dir ([] : Word s))| +
      ∑ a, ∑ i, (coeff e a j i : ℝ) * breadth (states e i) (l.comp (branch a)) := by
  simp only [states_breadth]
  exact series_recurrence e j l

theorem combine_cone (j : State m) (f : ℚ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    General.Cone s (combine e j f) := by
  unfold General.Cone General.W Arithmetic.ht combine
  simp only [breadth_sum,breadth_smul _ _ (hf _),← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add]
  exact (congrArg (fun z => f (basis e i j) * z) (unsigned_cone e i)).trans
    (mul_left_comm _ _ _)

theorem states_cone (j : State m) : Cone s (states e j) :=
  ⟨combine_cone e j _ pos_nonneg,combine_cone e j _ neg_nonneg⟩

theorem retained {j : State m} (hj : j ≠ pivot e) :
    states e j = ⟨unsigned e j,0⟩ := by
  have hP : combine e j pos = unsigned e j := by
    rw [combine,Finset.sum_eq_single j]
    · simp [basis,hj,pos]
    · intro i _ hi
      simp [basis,hj,Matrix.one_apply,hi,pos]
    · simp
  have hN : combine e j neg = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = j <;> simp [basis,hj,Matrix.one_apply,hi,neg]
  rw [states,hP,hN]

theorem retained_polar {j : State m} (hj : j ≠ pivot e) :
    0 < polar (states e j) (states e j) := by
  rw [retained e hj]
  simpa [polar,polar_self] using mul_pos (show (0:ℝ) < 2 by norm_num) (unsigned_area e j)

theorem retained_ht {j : State m} (hj : j ≠ pivot e) : 0 < ht (states e j) := by
  rw [retained e hj,ht_sub]
  have hz : Arithmetic.ht 0 = 0 :=
    le_antisymm (by simpa [Arithmetic.ht] using breadth_bound (0:K2) yAxis) (ht_nonneg _)
  simpa [hz] using unsigned_height e j

end HeineShephard.Arithmetic.General.Virtual
