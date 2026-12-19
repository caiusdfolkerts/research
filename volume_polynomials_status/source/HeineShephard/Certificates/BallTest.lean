module

public import HeineShephard.Certificates.Balls
public import VolumePolynomials.MainQuadraticCharacterization

/-!
# A complete finite test for the family of disjoint closed balls

The rational nets approximate the bounded realization locus. That locus
also contains all sorts of unnormalized vectors. A second rejection test
therefore compares the coefficient sum with one. Compactness gives one
scale at which every net point fails at least one of the two tests.
-/

@[expose] public section

namespace HeineShephard

open VolumePolynomials QuadraticSeparation RationalCoefficientNets Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {n d : ℕ}

theorem total_distance (x y : QuadraticSeparation.Space ι) :
    |total x - total y| ≤ Fintype.card ι * dist x y := by
  rw [total, total, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, dist x y := Finset.sum_le_sum fun i _ => by
      rw [← Real.dist_eq]
      exact PiLp.dist_apply_le x y i
    _ = _ := by simp

/-- Test purely in rational arithmetic. Both inequalities are strict. -/
def MissesSlice (a : ι → ℚ) (r ε : ℚ) (q : ι → ℚ) : Prop :=
  (r + ε) ^ 2 < ∑ i, (a i - q i) ^ 2 ∨
    Fintype.card ι * ε < |(∑ i, q i) - 1|

theorem missesSlice_iff (a : ι → ℚ) {r ε : ℚ} (hr : 0 < r) (hε : 0 ≤ ε) (q : ι → ℚ) :
    MissesSlice a r ε q ↔
      (r : ℝ) + ε < dist (ofRat a) (ofRat q) ∨
      Fintype.card ι * (ε : ℝ) < |total (ofRat q) - 1| := by
  apply or_congr
  · have h : (0 : ℝ) ≤ (r : ℝ) + ε := by positivity
    rw [← sq_lt_sq₀ h dist_nonneg, dist_ofRat_sq]
    exact_mod_cast Iff.rfl
  · simp only [total, ofRat_apply]
    exact_mod_cast Iff.rfl

theorem passes_slice_iff (M : Model ι) (hcompact : IsCompact M.target)
    (a : ι → ℚ) {r : ℚ} (hr : 0 < r) :
    (∀ x ∈ M.target, total x = 1 → (r : ℝ) < dist x (ofRat a)) ↔
      ∃ k, ∀ q ∈ M.net k, MissesSlice a r (M.error k) q := by
  constructor
  · intro h
    let D := fun x => max (dist x (ofRat a) - (r : ℝ)) |total x - 1|
    have hc : Continuous D := by
      unfold D total
      fun_prop
    have hpos (x) (hx : x ∈ M.target) : 0 < D x := by
      by_cases he : total x = 1
      · exact lt_max_of_lt_left (sub_pos.mpr (h x hx he))
      · exact lt_max_of_lt_right (abs_pos.mpr (sub_ne_zero.mpr he))
    by_cases hne : M.target.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn hne hc.continuousOn
      have ht : Tendsto (fun k => (2 * (Fintype.card ι : ℝ) + 2) * (M.error k : ℝ))
          atTop (𝓝 0) := by simpa using M.error_tendsto.const_mul (2 * (Fintype.card ι : ℝ) + 2)
      obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (hpos x hx))).exists
      refine ⟨k, fun q hq => (missesSlice_iff a hr (M.error_nonneg k) q).mpr ?_⟩
      obtain ⟨y, hy, hqy⟩ := M.net_near k q hq
      have he : 0 ≤ (M.error k : ℝ) := Rat.cast_nonneg.mpr (M.error_nonneg k)
      have hxy : D x ≤ D y := hmin hy
      have hdist := dist_triangle (ofRat a) (ofRat q) y
      rw [dist_comm (ofRat a) y] at hdist
      have hsum := (total_distance (ofRat q) y).trans
        (mul_le_mul_of_nonneg_left hqy (Nat.cast_nonneg _))
      have hprod : 0 ≤ (Fintype.card ι : ℝ) * (M.error k : ℝ) := by positivity
      by_contra! hbad
      obtain ⟨hb, hc'⟩ := hbad
      have hbox : D y ≤ (2 * (Fintype.card ι : ℝ) + 2) * (M.error k : ℝ) := by
        exact max_le (by linarith) (abs_le.mpr
          ⟨by linarith [(abs_le.mp hc').1, (abs_le.mp hsum).2],
           by linarith [(abs_le.mp hc').2, (abs_le.mp hsum).1]⟩)
      exact hk.not_ge (hxy.trans hbox)
    · refine ⟨0, fun q hq => ?_⟩
      obtain ⟨x, hx, _⟩ := M.net_near 0 q hq
      exact (hne ⟨x, hx⟩).elim
  · rintro ⟨k, hk⟩ x hx hsum
    obtain ⟨q, hq, hxq⟩ := M.covers k x hx
    rw [dist_comm] at hxq
    rcases (missesSlice_iff a hr (M.error_nonneg k) q).mp (hk q hq) with h | h
    · have ht := dist_triangle (ofRat a) x (ofRat q)
      rw [dist_comm (ofRat a) x, dist_comm x (ofRat q)] at ht
      linarith
    · rw [← hsum] at h
      exact (h.not_ge ((total_distance (ofRat q) x).trans
        (mul_le_mul_of_nonneg_left hxq (Nat.cast_nonneg _)))).elim

/-- A single rational test at a finite net scale characterizes each member
of B, including balls disjoint from the slice but meeting the larger cone. -/
theorem exteriorBall_iff_finite (hd : 0 < d) (a : Center n d) (r : ℚ) :
    ExteriorBall a r ↔ 0 < r ∧
      ∃ k, ∀ q ∈ coefficientNet n d d k, MissesSlice a r (netError n d d k) q := by
  rw [exteriorBall_iff]
  refine and_congr_right fun hr => ?_
  refine Iff.trans ?_ (passes_slice_iff (model n d d) (isCompact_boundedTarget n d d) a hr)
  constructor
  · rintro h _ ⟨c, hc, rfl⟩ hs
    exact h c ⟨boundedVolumeLocus_subset _ _ _ hc, hs⟩
  · intro h c hc
    have hs : 0 < ∑ i, c i := by rw [hc.2]; exact zero_lt_one
    have hb := normalized_mem_explicit_boundedLocus hd hc.1 hs
    rw [hc.2, inv_one, one_smul] at hb
    exact h (WithLp.toLp 2 c) ⟨c, hb, rfl⟩ hc.2

end HeineShephard
