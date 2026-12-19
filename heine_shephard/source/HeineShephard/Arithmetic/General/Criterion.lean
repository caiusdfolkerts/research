module

public import HeineShephard.Arithmetic.General.Validation

/-! # Finite planar characterization of emptiness under the prefix promise -/

@[expose] public section
noncomputable section


namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

variable {e : Program s m} {Z : State m → K2}

private theorem cast_eq (a b : ℚ) : a = b ↔ (a : ℝ) = b :=
  Rat.cast_injective.eq_iff.symm

theorem MixedData.seed_test (h : MixedData e Z) (i : State m) :
    seedQ e i = source e i * 0 + ∑ a, ∑ k, coeff e a i k * seedImageQ e a k ↔
      PolarTest e i Z (seed s) := by
  have hs (a : Letter s) (k : State m) :
      (seedImageQ e a k : ℝ) = polar (image a (Z k)) (seed s) :=
    (h.seedImage _ _).trans (polar_comm _ _)
  rw [cast_eq, PolarTest, polar_comm (Z i) (seed s), seed_zero]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_zero, h.seed, hs]

theorem MixedData.image_test (h : MixedData e Z) (i : State m) (b : Letter s) (j : State m) :
    crossQ e i b j = source e i * seedImageQ e b j +
      ∑ a, ∑ k, coeff e a i k * doubleQ e a k b j ↔
      PolarTest e i Z (image b (Z j)) := by
  rw [cast_eq, PolarTest]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, h.cross, h.seedImage, h.double]

theorem MixedData.state_test (h : MixedData e Z) (i j : State m) :
    areaQ e i j = source e i * seedQ e j + ∑ a, ∑ k, coeff e a i k * crossQ e j a k ↔
      PolarTest e i Z (Z j) := by
  have hs (a : Letter s) (k : State m) :
      (crossQ e j a k : ℝ) = polar (image a (Z k)) (Z j) :=
    (h.cross _ _ _).trans (polar_comm _ _)
  rw [cast_eq, PolarTest]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, h.area, h.seed, hs]

theorem valid_of_empty [Proper e] (he : Empty e) : Valid e := by
  have h := states_mixed he
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply Rat.cast_pos (K := ℝ) |>.mp
    rw [h.area, polar_self]
    exact mul_pos (by norm_num) (retained_area he (anchor_ne e))
  · apply Rat.cast_pos (K := ℝ) |>.mp
    rw [h.h]
    exact retained_ht he (anchor_ne e)
  · intro i
    rw [cast_eq, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, rQ_cast, Rat.cast_one, h.w, h.w, h.h]
    exact h.cone i
  · intro i
    rw [cast_eq, Rat.cast_div, rQ_cast, Rat.cast_add, h.w, h.h, h.moment, M]
  · intro i j
    rw [cast_eq, h.area, h.area, polar_comm]
  · exact fun i => (h.seed_test i).mpr (states_test he _ _)
  · exact fun i b j => (h.image_test i b j).mpr (states_test he _ _)
  · exact fun i j => (h.state_test i j).mpr (states_test he _ _)

theorem empty_of_mixed [Proper e] (hv : Valid e) (h : MixedData e Z) : Empty e := by
  obtain ⟨hp,-,-,-,-,hs,hi,hz⟩ := hv
  have ha : 0 < area (Z (anchor e)) := by
    have h' : 0 < (areaQ e (anchor e) (anchor e) : ℝ) := Rat.cast_pos.mpr hp
    rw [h.area, polar_self] at h'
    linarith
  exact empty_of_recurrence (recurrence_of_tests ha
    (fun i => (h.seed_test i).mp (hs i))
    (fun i b j => (h.image_test i b j).mp (hi i b j))
    (fun i j => (h.state_test i j).mp (hz i j)))

theorem planar_criterion (e : Program s m) [Proper e] :
    Valid e ∧ (∃ Z : State m → K2, MixedData e Z) ↔ Empty e :=
  ⟨fun ⟨hv, _, h⟩ => empty_of_mixed hv h,
    fun he => ⟨valid_of_empty he, states e, states_mixed he⟩⟩

theorem linear_of_known (hv : Valid e)
    (hh : ∀ i, (heightQ e i : ℝ) = ht (Z i))
    (hw : ∀ a i, (widthQ e a i : ℝ) = W (Z i) a) :
    LinearData e Z := by
  obtain ⟨-,-,hc,hm,-⟩ := hv
  refine ⟨?_,hh,?_,hw⟩
  · intro i
    have h := (cast_eq _ _).mp (hc i)
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, rQ_cast, Rat.cast_one, hw, hw, hh] at h
    exact h
  · intro i
    rw [hm, Rat.cast_div, Rat.cast_add, rQ_cast, hw, hh, M]

end HeineShephard.Arithmetic.General
