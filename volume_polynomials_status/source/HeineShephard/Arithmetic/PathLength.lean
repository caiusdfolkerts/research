module

public import HeineShephard.Arithmetic.Path

/-! Shortening paths at zero increments and adjoining zero increments. -/

@[expose] public section
noncomputable section
open Finset

namespace HeineShephard.Arithmetic.Shear

def skipAt (u : Vertices) (k : ℕ) : Vertices :=
  fun i => if i < k then u i else u (i+1)

theorem sum_skip (f : Vertices) {n k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ range (n+1), f i) = (∑ i ∈ range n, skipAt f k i) + f k := by
  induction n with
  | zero =>
    have hk' : k = 0 := by omega
    simp [hk']
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : k = n+1
    · subst k
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [skipAt,ite_eq_left (mem_range.mp hi)]
    rw [ih (by omega),sum_range_succ (f := skipAt f k)]
    simp only [skipAt, ite_eq_right (show ¬ n < k by omega)]
    ring

theorem step_skip {u : Vertices} {k : ℕ} (h : step u k = 0) (i : ℕ) :
    step (skipAt u k) i = skipAt (step u) k i := by
  have he : u (k+1) = u k := sub_eq_zero.mp h
  by_cases hi : i < k
  · rcases lt_or_eq_of_le (show i+1 ≤ k from hi) with h'|h'
    · simp [skipAt, step, hi, h']
    · change i + 1 = k at h'
      simp [skipAt, step, hi, h', he]
  · simp [skipAt, step, hi, show ¬ i+1 < k by omega]

variable {u : Vertices} {n k : ℕ}

theorem Path.skip (hu : Path (n+1) u) (hk : k ≤ n) (h : step u k = 0) :
    Path n (skipAt u k) := by
  constructor
  · rw [skipAt]
    split
    · exact hu.start
    · rename_i h'
      have hk₀ : k = 0 := by omega
      subst k
      exact (sub_eq_zero.mp h).trans hu.start
  · rw [skipAt,ite_eq_right (not_lt.mpr hk)]
    exact hu.finish
  · intro i hi
    rw [step_skip h,skipAt]
    split
    · exact hu.inc _ (by omega)
    · exact hu.inc _ (by omega)

theorem score_sum (n : ℕ) (l : ℝ) (u : Vertices) :
    score n l u = ∑ j ∈ range n, ((step u j)^2/2 + l*(u j*(1-u j))) := by
  rw [score,kinetic,massArea,sum_add_distrib,mul_sum]
  simp only [div_eq_mul_inv,sum_mul]

theorem Path.shorten (hu : Path (n+1) u) (hk : k ≤ n) (h : step u k = 0)
    {l : ℝ} (hl : 0 ≤ l) :
    score n l (skipAt u k) ≤ score (n+1) l u := by
  let f (j : ℕ) := (step u j)^2/2 + l*(u j*(1-u j))
  rw [score_sum, score_sum, sum_skip f hk]
  apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ f k from add_nonneg
    (by positivity) (mul_nonneg hl (mul_nonneg (hu.bounds (by omega)).1
      (sub_nonneg.mpr (hu.bounds (by omega)).2)))))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [step_skip h]
  simp only [skipAt,f]
  split <;> rfl

theorem Path.extend_one (hu : Path n u) (l : ℝ) :
    ∃ v : Vertices, Path (n+1) v ∧ score (n+1) l v = score n l u := by
  let v : Vertices := fun j => if j ≤ n then u j else 1
  have he (j : ℕ) (hj : j ≤ n) : v j = u j := ite_eq_left hj
  have hstep (j : ℕ) (hj : j < n) : step v j = step u j := by
    rw [step, he _ hj, he _ hj.le, step]
  have hz : step v n = 0 := by simp [step,v,hu.finish]
  refine ⟨v, ⟨(he _ (Nat.zero_le n)).trans hu.start, by simp [v], ?_⟩, ?_⟩
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · rw [hstep _ h]
      exact hu.inc _ h
    · rw [h,hz]
  · rw [score_sum,score_sum,sum_range_succ,hz,he _ le_rfl,hu.finish]
    norm_num
    apply sum_congr rfl
    intro j hj
    rw [hstep _ (mem_range.mp hj), he _ (mem_range.mp hj).le]

theorem Path.extend (hu : Path n u) {m : ℕ} (hle : n ≤ m) (l : ℝ) :
    ∃ v : Vertices, Path m v ∧ score m l v = score n l u := by
  induction m, hle using Nat.le_induction with
  | base => exact ⟨u,hu,rfl⟩
  | succ m _ ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨v,hv,he'⟩ := hw.extend_one l
    exact ⟨v,hv,he'.trans he⟩

end HeineShephard.Arithmetic.Shear
