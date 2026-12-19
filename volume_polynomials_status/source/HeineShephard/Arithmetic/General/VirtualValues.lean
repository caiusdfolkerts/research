module

public import HeineShephard.Arithmetic.General.VirtualData

/-! # The signed mixed areas satisfy the rational system unconditionally -/

@[expose] public section
noncomputable section
open Matrix MixedVolume MixedVolume.RationalSystems

namespace HeineShephard.Arithmetic.General.Virtual

variable {s m : ℕ}

variable {e : Program s m} {Z : State m → V}

theorem LinearData.seed (h : LinearData e Z) (j : State m) :
    (seedQ e j : ℝ) = polar (Virtual.seed s) (Z j) := by
  rw [seedQ, Rat.cast_div, rQ_cast, h.w, seed_polar]

theorem LinearData.seedImage (h : LinearData e Z) (b : Letter s) (j : State m) :
    (seedImageQ e b j : ℝ) = polar (Virtual.seed s) (image b (Z j)) := by
  rw [seedImageQ, Rat.cast_div, rQ_cast, seed_polar,
    widthImage_eq _ _ _ (h.cone j) (h.h j) (h.moment j) (h.w _ j)]

theorem LinearData.ordered (h : LinearData e Z) {a b : Letter s}
    (hab : a < b) (i j : State m) :
    (orderedQ e a i b j : ℝ) = polar (image a (Z i)) (image b (Z j)) := by
  simp only [orderedQ, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, qQ_cast,
    number_cast, h.h, h.moment, polar_ordered hab (h.cone i) (h.cone j)]

theorem LinearData.outside (h : LinearData e Z) (a : Letter s) (i : State m)
    (b : Letter s) (j : State m) :
    polar (image a (Z i)) (image b (Z j)) = (outsideQ e a i b j : ℝ) +
      if a = b then q s * polar (Z i) (Z j) else 0 := by
  rcases lt_trichotomy a b with hab|hab|hab
  · simp only [outsideQ, ite_eq_right hab.ne, ite_eq_left hab, h.ordered hab, add_zero]
  · subst b
    simp [outsideQ, polar_same]
  · rw [polar_comm]
    simp only [outsideQ, ite_eq_right hab.ne', ite_eq_right (not_lt.mpr hab.le),
      h.ordered hab, add_zero]

theorem states_cross (e : Program s m) [Proper e] (i : State m) (b : Letter s) (j : State m) :
    polar (states e i) (image b (states e j)) = (crossSource e i b j : ℝ) +
      ∑ k, (crossFactor e b i k : ℝ) * polar (states e k) (states e j) := by
  have h := states_test e i (image b (states e j))
  unfold PolarTest at h
  have hs := states_linear e
  rw [h]
  simp only [hs.outside, crossSource, crossFactor, Rat.cast_add, Rat.cast_mul,
    qQ_cast, Rat.cast_sum, hs.seedImage, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, add_assoc]
  simp only [mul_assoc, mul_left_comm (q s)]

theorem areaMatrix_action (e : Program s m) (i j : State m) (f : Pair m → ℝ) :
    (∑ q, (areaMatrix e (i,j) q : ℝ) * f q) =
      ∑ b, ∑ l, (coeff e b j l : ℝ) * ∑ k, (crossFactor e b i k : ℝ) * f (k,l) := by
  simp only [areaMatrix, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

theorem areaQ_eq (e : Program s m) [Proper e] (i j : State m) :
    (areaQ e i j : ℝ) = polar (states e i) (states e j) := by
  let f : Pair m → ℝ := fun p => polar (states e p.1) (states e p.2)
  have hf : f = castVector (areaSource e) + castMatrix (areaMatrix e) *ᵥ f := by
    funext p
    rcases p with ⟨u,v⟩
    change polar (states e u) (states e v) = (areaSource e (u,v) : ℝ) +
      ∑ q, (areaMatrix e (u,v) q : ℝ) * f q
    have h := states_test e v (states e u)
    unfold PolarTest at h
    have h₁ (b : Letter s) (l : State m) :
        polar (image b (states e l)) (states e u) =
          (crossSource e u b l : ℝ) + ∑ k, (crossFactor e b u k : ℝ) * f (k,l) :=
      (polar_comm _ _).trans (states_cross e _ _ _)
    rw [polar_comm, h, areaMatrix_action]
    simp only [h₁, areaSource, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
      (states_linear e).seed, mul_add, Finset.sum_add_distrib, add_assoc]
  exact (congrFun (real_solution_is_rational _ _ (1/2) (by norm_num) (by norm_num)
    (areaRow_bound e) f hf) (i,j)).symm

theorem crossQ_eq (e : Program s m) [Proper e] (i : State m) (b : Letter s) (j : State m) :
    (crossQ e i b j : ℝ) = polar (states e i) (image b (states e j)) := by
  simp only [crossQ, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, areaQ_eq e, states_cross e]

structure MixedData (e : Program s m) (Z : State m → V) : Prop extends LinearData e Z where
  area : ∀ i j, (areaQ e i j : ℝ) = polar (Z i) (Z j)
  cross : ∀ i b j, (crossQ e i b j : ℝ) = polar (Z i) (image b (Z j))

theorem states_mixed (e : Program s m) [Proper e] : MixedData e (states e) :=
  ⟨states_linear e, areaQ_eq e, crossQ_eq e⟩

theorem MixedData.double (h : MixedData e Z) (a : Letter s) (i : State m)
    (b : Letter s) (j : State m) :
    (doubleQ e a i b j : ℝ) = polar (image a (Z i)) (image b (Z j)) := by
  rw [doubleQ, Rat.cast_add, h.outside]
  split <;> simp [h.area]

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

theorem valid (e : Program s m) [Proper e] : Valid e := by
  have h := states_mixed e
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply Rat.cast_pos (K := ℝ) |>.mp
    rw [h.area]
    exact retained_polar e (anchor_ne e)
  · apply Rat.cast_pos (K := ℝ) |>.mp
    rw [h.h]
    exact retained_ht e (anchor_ne e)
  · intro i
    rw [cast_eq, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, rQ_cast, Rat.cast_one, h.w, h.w, h.h]
    exact cone_eq (h.cone i)
  · intro i
    rw [cast_eq, Rat.cast_div, rQ_cast, Rat.cast_add, h.w, h.h, h.moment, M]
  · intro i j
    rw [cast_eq, h.area, h.area, polar_comm]
  · exact fun i => (h.seed_test i).mpr (states_test e _ _)
  · exact fun i b j => (h.image_test i b j).mpr (states_test e _ _)
  · exact fun i j => (h.state_test i j).mpr (states_test e _ _)

end HeineShephard.Arithmetic.General.Virtual
