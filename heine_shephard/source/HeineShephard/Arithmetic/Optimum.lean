module

public import HeineShephard.Arithmetic.Cuts

/-! Minimization over paths of arbitrary finite length and a uniform
lower bound on the area in the interval used for the shear section. -/

@[expose] public section
noncomputable section
open Finset

namespace HeineShephard.Arithmetic.Shear

structure Optimal (n : ℕ) (l : ℝ) (u : Vertices) : Prop extends Path n u where
  lower : ∀ (m : ℕ) (x : Vertices), Path m x → score n l u ≤ score m l x

variable {n : ℕ} {u : Vertices} {l : ℝ}

theorem Stationary.optimal (hu : Stationary n l u) (hp : Path n u)
    (hn : 2 ≤ n) (hlo : cut (n+1) ≤ l) (hhi : l ≤ cut n) : Optimal n l u := by
  have hl := (cut_pos (Nat.succ_pos n)).le.trans hlo
  refine ⟨hp,?_⟩
  intro m x hx
  induction m generalizing x with
  | zero => exact (lt_irrefl _ hx.pos).elim
  | succ m ih =>
    rcases le_or_gt (m+1) n with h|h
    · obtain ⟨y,hy,he⟩ := hx.extend h l
      rw [← he]
      exact hu.minimum hp (sine_mode hn) hhi hy
    · have hm : 2 ≤ m+1 := by omega
      have hc : cut (m+1) ≤ l := (cut_le (Nat.succ_pos n) h).trans hlo
      obtain ⟨y,hy,he⟩ := shorten_by_mode hx hm (sine_mode hm) hc hl
      exact (ih _ hy).trans he

def baseline : Vertices
  | 0 => 0
  | 1 => 1/6
  | 2 => 1/2
  | 3 => 5/6
  | _ => 1

theorem baseline_path : Path 4 baseline := by
  refine ⟨rfl,rfl,?_⟩
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> norm_num [step,baseline]

theorem baseline_stationary : Stationary 4 (1/4) baseline := by
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl|rfl|rfl <;> norm_num [step,baseline]

theorem baseline_optimal : Optimal 4 (1/4) baseline :=
  baseline_stationary.optimal baseline_path (by norm_num) cut_five.le cut_four.le

theorem baseline_area : massArea 4 baseline = 19/36 := by
  norm_num [massArea,sum_range_succ,baseline]

theorem Optimal.area (h : Optimal n l u) (hl : l < 1/4) : 19/36 ≤ massArea n u := by
  have h₁ := h.lower 4 baseline baseline_path
  have h₂ := baseline_optimal.lower n u h.toPath
  simp only [score,baseline_area] at h₁ h₂
  by_contra! h'
  linarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr h')]

theorem Optimal.large (h : Optimal n l u) (hl : l < 1/4) : 1/2 < massArea n u := by
  linarith [h.area hl]

theorem Optimal.of_same_score (h : Optimal n l u)
    {m : ℕ} {v : Vertices} (hv : Path m v) (he : score m l v = score n l u) :
    Optimal m l v :=
  ⟨hv,fun k x hx => he.trans_le (h.lower k x hx)⟩

end HeineShephard.Arithmetic.Shear
