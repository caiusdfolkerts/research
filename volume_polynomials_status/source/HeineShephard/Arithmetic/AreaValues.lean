module

public import HeineShephard.Arithmetic.AreaData

/-! Exact evaluation of the rational mixed-area system on the
nonhalting instances, and its geometric interpretation on arbitrary
states satisfying the linear identities. -/

@[expose] public section
noncomputable section

open Matrix MatrixMortality.Undecidability MixedVolume MixedVolume.RationalSystems

namespace HeineShephard.Arithmetic.Six

variable {e : Program} {Z : State → K2}

theorem LinearData.seed (h : LinearData e Z) (j : State) :
    (seedQ e j : ℝ) = polar Six.seed (Z j) := by
  rw [seedQ, Rat.cast_div, Rat.cast_ofNat, h.w, seed_polar]

theorem LinearData.seedImage (h : LinearData e Z) (b : Letter) (j : State) :
    (seedImageQ e b j : ℝ) = polar Six.seed (image b (Z j)) := by
  rw [seedImageQ, Rat.cast_div, Rat.cast_ofNat, seed_polar,
    widthImage_eq _ _ _ (h.cone j) (h.h j) (h.m j) (h.w _ j)]

theorem LinearData.ordered (h : LinearData e Z) {a b : Letter}
    (hab : a < b) (i j : State) :
    (orderedQ e a i b j : ℝ) = polar (image a (Z i)) (image b (Z j)) := by
  simp only [orderedQ, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat,
    number_cast, h.h, h.m, polar_ordered hab (h.cone i) (h.cone j)]

theorem LinearData.outside (h : LinearData e Z) (a : Letter) (i : State)
    (b : Letter) (j : State) :
    polar (image a (Z i)) (image b (Z j)) = (outsideQ e a i b j : ℝ) +
      if a = b then 5 * polar (Z i) (Z j) else 0 := by
  rcases lt_trichotomy a b with hab|hab|hab
  · simp only [outsideQ, ite_eq_right hab.ne, ite_eq_left hab, h.ordered hab, add_zero]
  · subst b
    simp [outsideQ, polar_same]
  · rw [polar_comm]
    simp only [outsideQ, ite_eq_right hab.ne', ite_eq_right (not_lt.mpr hab.le),
      h.ordered hab, add_zero]

theorem states_cross (he : ¬ CodeHalts e) (i : State) (b : Letter) (j : State) :
    polar (states e i) (image b (states e j)) = (crossSource e i b j : ℝ) +
      ∑ k, (crossFactor e b i k : ℝ) * polar (states e k) (states e j) := by
  have h := states_test he i (image b (states e j))
  unfold PolarTest at h
  have hs := states_linear he
  rw [h]
  simp only [hs.outside, crossSource, crossFactor, Rat.cast_add, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_sum, hs.seedImage, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, add_assoc]
  simp only [mul_assoc, mul_left_comm (5:ℝ)]

theorem areaMatrix_action (e : Program) (i j : State) (f : Pair → ℝ) :
    (∑ q, (areaMatrix e (i,j) q : ℝ) * f q) =
      ∑ b, ∑ l, (coeff e b j l : ℝ) * ∑ k, (crossFactor e b i k : ℝ) * f (k,l) := by
  simp only [areaMatrix, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

theorem areaQ_eq (he : ¬ CodeHalts e) (i j : State) :
    (areaQ e i j : ℝ) = polar (states e i) (states e j) := by
  let f : Pair → ℝ := fun p => polar (states e p.1) (states e p.2)
  have hf : f = castVector (areaSource e) + castMatrix (areaMatrix e) *ᵥ f := by
    funext p
    rcases p with ⟨u,v⟩
    change polar (states e u) (states e v) = (areaSource e (u,v) : ℝ) +
      ∑ q, (areaMatrix e (u,v) q : ℝ) * f q
    have h := states_test he v (states e u)
    unfold PolarTest at h
    have h₁ (b : Letter) (l : State) :
        polar (image b (states e l)) (states e u) =
          (crossSource e u b l : ℝ) + ∑ k, (crossFactor e b u k : ℝ) * f (k,l) :=
      (polar_comm _ _).trans (states_cross he _ _ _)
    rw [polar_comm, h, areaMatrix_action]
    simp only [h₁, areaSource, Rat.cast_add, Rat.cast_mul, Rat.cast_sum,
      (states_linear he).seed, mul_add, Finset.sum_add_distrib, add_assoc]
  exact (congrFun (real_solution_is_rational _ _ (1/2) (by norm_num) (by norm_num)
    (areaRow_bound e) f hf) (i,j)).symm

theorem crossQ_eq (he : ¬ CodeHalts e) (i : State) (b : Letter) (j : State) :
    (crossQ e i b j : ℝ) = polar (states e i) (image b (states e j)) := by
  simp only [crossQ, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, areaQ_eq he, states_cross he]

structure MixedData (e : Program) (Z : State → K2) : Prop extends LinearData e Z where
  area : ∀ i j, (areaQ e i j : ℝ) = polar (Z i) (Z j)
  cross : ∀ i b j, (crossQ e i b j : ℝ) = polar (Z i) (image b (Z j))

theorem states_mixed (he : ¬ CodeHalts e) : MixedData e (states e) :=
  ⟨states_linear he, areaQ_eq he, crossQ_eq he⟩

theorem MixedData.double (h : MixedData e Z) (a : Letter) (i : State)
    (b : Letter) (j : State) :
    (doubleQ e a i b j : ℝ) = polar (image a (Z i)) (image b (Z j)) := by
  rw [doubleQ, Rat.cast_add, h.outside]
  split <;> simp [h.area]

end HeineShephard.Arithmetic.Six
