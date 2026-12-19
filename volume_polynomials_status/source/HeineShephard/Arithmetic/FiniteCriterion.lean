module

public import HeineShephard.Arithmetic.Validation

/-!
# Finite planar characterization of nonhalting

The primitive-recursive validation predicate involves only rational
numbers. The remaining existential condition is geometric, involving
six unspecified compact convex planar sets and their four linear images.
-/

@[expose] public section
noncomputable section
open MatrixMortality.Undecidability

namespace HeineShephard.Arithmetic.Six

variable {e : Program} {Z : State → K2}

private theorem cast_eq (a b : ℚ) : a = b ↔ (a : ℝ) = b :=
  Rat.cast_injective.eq_iff.symm

theorem MixedData.seed_test (h : MixedData e Z) (i : State) :
    seedQ e i = source e i * 0 + ∑ a, ∑ k, coeff e a i k * seedImageQ e a k ↔
      PolarTest e i Z seed := by
  have hs (a : Letter) (k : State) :
      (seedImageQ e a k : ℝ) = polar (image a (Z k)) seed :=
    (h.seedImage _ _).trans (polar_comm _ _)
  rw [cast_eq, PolarTest, polar_comm (Z i) seed, seed_zero]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_zero, h.seed, hs]

theorem MixedData.image_test (h : MixedData e Z) (i : State) (b : Letter) (j : State) :
    crossQ e i b j = source e i * seedImageQ e b j +
      ∑ a, ∑ k, coeff e a i k * doubleQ e a k b j ↔
      PolarTest e i Z (image b (Z j)) := by
  rw [cast_eq, PolarTest]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, h.cross, h.seedImage, h.double]

theorem MixedData.state_test (h : MixedData e Z) (i j : State) :
    areaQ e i j = source e i * seedQ e j + ∑ a, ∑ k, coeff e a i k * crossQ e j a k ↔
      PolarTest e i Z (Z j) := by
  have hs (a : Letter) (k : State) :
      (crossQ e j a k : ℝ) = polar (image a (Z k)) (Z j) :=
    (h.cross _ _ _).trans (polar_comm _ _)
  rw [cast_eq, PolarTest]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, h.area, h.seed, hs]

theorem valid_of_nonhalting (he : ¬ CodeHalts e) : Valid e := by
  have h := states_mixed he
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply Rat.cast_pos (K := ℝ) |>.mp
    rw [h.area, polar_self]
    exact mul_pos (by norm_num) (retained_area he anchor_ne)
  · apply Rat.cast_pos (K := ℝ) |>.mp
    rw [h.h]
    exact retained_ht he anchor_ne
  · intro i
    rw [cast_eq, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, h.w, h.w, h.h]
    exact h.cone i
  · intro i
    rw [cast_eq, Rat.cast_div, Rat.cast_ofNat, Rat.cast_add, h.w, h.h, h.m, M]
  · intro i j
    rw [cast_eq, h.area, h.area, polar_comm]
  · exact fun i => (h.seed_test i).mpr (states_test he _ _)
  · exact fun i b j => (h.image_test i b j).mpr (states_test he _ _)
  · exact fun i j => (h.state_test i j).mpr (states_test he _ _)

theorem nonhalting_of_mixed (hv : Valid e) (h : MixedData e Z) : ¬ CodeHalts e := by
  obtain ⟨hp,-,-,-,-,hs,hi,hz⟩ := hv
  have ha : 0 < area (Z anchor) := by
    have h' : 0 < (areaQ e anchor anchor : ℝ) := Rat.cast_pos.mpr hp
    rw [h.area, polar_self] at h'
    linarith
  exact nonhalting_of_recurrence (recurrence_of_tests ha
    (fun i => (h.seed_test i).mp (hs i))
    (fun i b j => (h.image_test i b j).mp (hi i b j))
    (fun i j => (h.state_test i j).mp (hz i j)))

theorem planar_criterion (e : Program) :
    Valid e ∧ (∃ Z : State → K2, MixedData e Z) ↔ ¬ CodeHalts e :=
  ⟨fun ⟨hv, _, h⟩ => nonhalting_of_mixed hv h,
    fun he => ⟨valid_of_nonhalting he, states e, states_mixed he⟩⟩

theorem linear_of_known (hv : Valid e)
    (hh : ∀ i, (heightQ e i : ℝ) = ht (Z i))
    (hw : ∀ a i, (widthQ e a i : ℝ) = W (Z i) a) :
    LinearData e Z := by
  obtain ⟨-,-,hc,hm,-⟩ := hv
  refine ⟨?_,hh,?_,hw⟩
  · intro i
    have h := (cast_eq _ _).mp (hc i)
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, hw, hw, hh] at h
    exact h
  · intro i
    rw [hm, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, hw, hh, M]

end HeineShephard.Arithmetic.Six
