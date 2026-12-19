module

public import HeineShephard.Arithmetic.Stationary
public import HeineShephard.Arithmetic.PathLength

/-! Following a direction of nonpositive second variation until a
weight vanishes. This finite construction replaces a compactness
argument over probability laws on all of the integers. -/

@[expose] public section
noncomputable section

open Finset
namespace HeineShephard.Arithmetic.Shear

variable {n : ℕ} {u v s : Vertices} {r l : ℝ}

theorem hit_boundary (hu : Path n u) (hp : ∀ j < n, 0 < step u j)
    (hv : EndsZero n v) (hd : ∃ j < n, step v j < 0) :
    ∃ t : ℝ, 0 < t ∧ Path n (vary u v t) ∧ ∃ j < n, step (vary u v t) j = 0 := by
  let D := (range n).filter fun j => step v j < 0
  let f (j : ℕ) := step u j / (-step v j)
  have hD : D.Nonempty := by
    obtain ⟨j,hj,hj'⟩ := hd
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hj'⟩⟩
  obtain ⟨k,hk,hm⟩ := exists_min_image D f hD
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
  have hkn := mem_range.mp h₁
  have ht : 0 < f k := div_pos (hp _ hkn) (neg_pos.mpr h₂)
  refine ⟨f k,ht,hu.vary hv ?_,k,hkn,?_⟩
  · intro j hj
    rcases lt_or_ge (step v j) 0 with h|h
    · have h' := (le_div_iff₀ (neg_pos.mpr h)).mp
        (hm j (mem_filter.mpr ⟨mem_range.mpr hj,h⟩))
      linarith
    · exact add_nonneg (hp _ hj).le (mul_nonneg ht.le h)
  · rw [step_vary]
    have h' : f k * (-step v k) = step u k :=
      div_mul_cancel₀ _ (neg_pos.mpr h₂).ne'
    linarith

theorem Mode.falls (hs : Mode n r s) (hn : 2 ≤ n) :
    ∃ j < n, step s j < 0 := by
  refine ⟨n-1,by omega,?_⟩
  rw [step,Nat.sub_add_cancel (by omega : 1 ≤ n), hs.1.2]
  exact sub_neg.mpr (hs.2.1 _ (by omega) (by omega))

theorem Mode.rises (hs : Mode n r s) (hn : 2 ≤ n) :
    ∃ j < n, step (-s) j < 0 := by
  refine ⟨0,by omega,?_⟩
  rw [step_neg,step,hs.1.1,sub_zero]
  exact neg_neg_of_pos (hs.2.1 _ (by omega) (by omega))

theorem Mode.norm_pos (hs : Mode n r s) (hn : 2 ≤ n) : 0 < normSq n s := by
  apply sum_pos' (fun i _ => sq_nonneg _)
  exact ⟨1,mem_range.mpr (by omega),sq_pos_of_pos (hs.2.1 1 (by omega) (by omega))⟩

theorem shorten_by_mode (hu : Path (n+1) u) (hn : 2 ≤ n+1)
    (hs : Mode (n+1) r s) (hr : r ≤ l) (hl : 0 ≤ l) :
    ∃ x, Path n x ∧ score n l x ≤ score (n+1) l u := by
  have short {w : Vertices} (hw : Path (n+1) w) (hc : score (n+1) l w ≤ score (n+1) l u)
      (hz : ∃ k < n+1, step w k = 0) :
      ∃ x, Path n x ∧ score n l x ≤ score (n+1) l u := by
    obtain ⟨k,hk,h₀⟩ := hz
    exact ⟨_,hw.skip (Nat.le_of_lt_succ hk) h₀,(hw.shorten (Nat.le_of_lt_succ hk) h₀ hl).trans hc⟩
  by_cases hp : ∀ j < n+1, 0 < step u j
  · have hq : quad (n+1) l s ≤ 0 := by
      rw [hs.quad_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (normSq_nonneg _ _)
    have hdir : ∃ v, EndsZero (n+1) v ∧ (∃ j < n+1, step v j < 0) ∧
        quad (n+1) l v ≤ 0 ∧ firstVariation (n+1) l u v ≤ 0 := by
      rcases le_total (firstVariation (n+1) l u s) 0 with h|h
      · exact ⟨s,hs.1,hs.falls hn,hq,h⟩
      · exact ⟨-s,hs.1.neg,hs.rises hn,by simpa using hq,by simpa using h⟩
    obtain ⟨v,hv,hd,hQ,hF⟩ := hdir
    obtain ⟨t,ht,hp',hz⟩ := hit_boundary hu hp hv hd
    refine short hp' ?_ hz
    rw [score_vary]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hF,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hQ]
  · push Not at hp
    obtain ⟨j,hj,hj'⟩ := hp
    exact short hu le_rfl ⟨j,hj,le_antisymm hj' (hu.inc _ hj)⟩

/-- At a zero mode, moving in at least one of its two directions
changes the area while retaining the same price. -/
theorem area_not_unique (hu : Path n u) (hn : 2 ≤ n) (hp : ∀ j < n, 0 < step u j)
    (hs : Mode n l s) (hst : Stationary n l u) :
    ∃ x, Path n x ∧ score n l x = score n l u ∧ massArea n x ≠ massArea n u := by
  obtain ⟨t,ht,ht',-⟩ := hit_boundary hu hp hs.1 (hs.falls hn)
  obtain ⟨w,hw,hw',-⟩ := hit_boundary hu hp hs.1.neg (hs.rises hn)
  have hq : quad n l s = 0 := by rw [hs.quad_eq,sub_self,zero_mul]
  have hq' : quad n l (-s) = 0 := by rw [quad_neg,hq]
  by_cases h : massArea n (vary u s t) = massArea n u
  · refine ⟨_,hw',by simp only [score_vary,hst.first hs.1.neg,hq',mul_zero,add_zero],?_⟩
    intro h'
    rw [massArea_vary] at h
    rw [massArea_vary,areaVariation_neg,normSq_neg] at h'
    have hp' : 0 < normSq n s := hs.norm_pos hn
    have h₁ : 0 < t*areaVariation n u s := by
      linarith [mul_pos (sq_pos_of_pos ht) hp']
    have h₂ : 0 < w*(-areaVariation n u s) := by
      linarith [mul_pos (sq_pos_of_pos hw) hp']
    linarith [pos_of_mul_pos_right h₁ ht.le, pos_of_mul_pos_right h₂ hw.le]
  · exact ⟨_,ht',by simp only [score_vary,hst.first hs.1,hq,mul_zero,add_zero],h⟩

end HeineShephard.Arithmetic.Shear
