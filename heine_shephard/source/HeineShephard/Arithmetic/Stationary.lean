module

public import HeineShephard.Arithmetic.Path

/-! First variation, the boundary formula, and a discrete
sum-of-squares inequality. -/

@[expose] public section
noncomputable section

open Finset
namespace HeineShephard.Arithmetic.Shear

def Stationary (n : ℕ) (l : ℝ) (u : Vertices) : Prop :=
  ∀ j, j+1 < n → step u j - step u (j+1) = l * (2*u (j+1)-1)

def Mode (n : ℕ) (l : ℝ) (s : Vertices) : Prop :=
  EndsZero n s ∧ (∀ j, 0 < j → j < n → 0 < s j) ∧
    (∀ j, j+1 < n → step s j - step s (j+1) = 2*l*s (j+1))

variable {n : ℕ} {l : ℝ} {u s v : Vertices}

theorem Stationary.first (hu : Stationary n l u) (hv : EndsZero n v) :
    firstVariation n l u v = 0 := by
  cases n with
  | zero => simp [firstVariation, areaVariation]
  | succ n =>
    rw [firstVariation, sum_steps_parts, hv.1,hv.2,areaVariation,sum_range_succ'
      (f := fun j => (1-2*u j)*v j)]
    simp only [mul_zero,sub_zero,zero_add,hv.1,add_zero,mul_sum,← sum_add_distrib]
    apply sum_eq_zero
    intro j hj
    rw [hu j (by simpa using mem_range.mp hj)]
    ring

theorem Stationary.value (hu : Stationary (n+1) l u) (hp : Path (n+1) u) :
    score (n+1) l u = ((n : ℝ) * l + step u 0 + step u n) / 4 := by
  let v : Vertices := fun j => u j - 1/2
  have h := sum_steps_parts n u v
  have he (i : ℕ) : step v i = step u i := by unfold step v; ring
  simp only [he,v,hp.start,hp.finish] at h
  have hi : (∑ j ∈ range n, (step u j - step u (j+1)) * (u (j+1)-1/2)) =
      (n:ℝ) * l / 2 - 2*l * massArea (n+1) u := by
    rw [massArea,sum_range_succ',hp.start]
    have ht : (n:ℝ) * l / 2 = ∑ _j ∈ range n, l/2 := by
      rw [sum_const,card_range,nsmul_eq_mul]; ring
    rw [ht,zero_mul,add_zero,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    rw [hu j (by simpa using mem_range.mp hj)]
    ring
  rw [hi] at h
  rw [score, kinetic]
  simp only [sq]
  linarith

theorem Mode.pairing (hs : Mode n l s) (hv : EndsZero n v) :
    (∑ j ∈ range n, step s j * step v j) = 2*l * (∑ j ∈ range n, s j * v j) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_steps_parts, hv.1,hv.2,sum_range_succ' (f := fun j => s j * v j)]
    simp only [mul_zero,sub_zero,zero_add,hv.1,add_zero,mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hs.2.2 j (by simpa using mem_range.mp hj)]
    ring

theorem Mode.quad_eq (hs : Mode n l s) (w : ℝ) :
    quad n w s = (l-w) * normSq n s := by
  have h := hs.pairing hs.1
  rw [quad,kinetic,normSq]
  simp only [sq]
  linarith

theorem picone_step {x y a b : ℝ}
    (hx : 0 < x ∨ (x = 0 ∧ a = 0)) (hy : 0 < y ∨ (y = 0 ∧ b = 0)) :
    (y-x)*(b^2/y - a^2/x) ≤ (b-a)^2 := by
  rcases hx with hx|⟨rfl,rfl⟩ <;> rcases hy with hy|⟨rfl,rfl⟩
  · field_simp
    nlinarith [sq_nonneg (a*y-b*x)]
  · field_simp
    ring_nf; exact le_rfl
  · field_simp
    ring_nf; exact le_rfl
  · simp

theorem Mode.picone (hs : Mode n l s) (hv : EndsZero n v) :
    2*l * normSq n v ≤ kinetic n v := by
  have hx (j : ℕ) (hj : j ≤ n) : 0 < s j ∨ (s j = 0 ∧ v j = 0) := by
    by_cases h : j = 0
    · subst j
      exact Or.inr ⟨hs.1.1,hv.1⟩
    by_cases h' : j = n
    · subst j
      exact Or.inr ⟨hs.1.2,hv.2⟩
    exact Or.inl (hs.2.1 j (by omega) (by omega))
  let w : Vertices := fun j => v j ^ 2 / s j
  have hw : EndsZero n w := by simp [EndsZero,w,hv.1,hv.2]
  have he : normSq n v = ∑ j ∈ range n, s j * w j := by
    apply sum_congr rfl
    intro j hj
    rcases hx j (mem_range.mp hj).le with h|h
    · unfold w
      field_simp
    · rw [h.1, h.2]
      simp
  rw [he, ← hs.pairing hw]
  apply sum_le_sum
  intro j hj
  exact picone_step (hx j (mem_range.mp hj).le) (hx (j+1) (mem_range.mp hj))

theorem Mode.psd (hs : Mode n l s) (hv : EndsZero n v) {w : ℝ} (hw : w ≤ l) :
    0 ≤ quad n w v := by
  rw [quad]
  linarith [hs.picone hv,mul_le_mul_of_nonneg_right hw (normSq_nonneg n v)]

theorem Stationary.minimum (hu : Stationary n l u) (hp : Path n u)
    {r : ℝ} (hs : Mode n r s) (hl : l ≤ r) (hv : Path n v) :
    score n l u ≤ score n l v := by
  let w : Vertices := fun j => v j - u j
  have hw : EndsZero n w := by simp [EndsZero,w,hp.start,hp.finish,hv.start,hv.finish]
  have he : vary u w 1 = v := by
    funext j
    simp [vary,w]
  rw [← he,score_vary,hu.first hw,mul_zero,add_zero,one_pow,one_mul]
  exact le_add_of_nonneg_right (hs.psd hw hl)

end HeineShephard.Arithmetic.Shear
