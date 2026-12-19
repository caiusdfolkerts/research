module

public import HeineShephard.Arithmetic.Shift

/-! Conversion between a symmetric trilinear table and ordinary
coefficient arrays, including the multiplicities of repeated indices. -/

@[expose] public section
noncomputable section
open VolumePolynomials

namespace HeineShephard.Arithmetic

abbrev Table (ι R : Type*) := ι → ι → ι → R

structure TableSymm {ι R : Type*} (T : Table ι R) : Prop where
  swap : ∀ i j k, T i j k = T j i k
  flip : ∀ i j k, T i j k = T i k j

variable {ι R : Type*} {n : ℕ}

/-- Count the appearances of each variable in one ordered triple. -/
def counts (p : Fin 3 → Fin n) : MultiIndex n 3 :=
  ⟨fun i => ⟨(if p 0 = i then 1 else 0) + (if p 1 = i then 1 else 0) +
    (if p 2 = i then 1 else 0), by split_ifs <;> omega⟩,
   by simp only [Finset.sum_add_distrib]; simp⟩

theorem counts_apply (p : Fin 3 → Fin n) (i : Fin n) :
    ((counts p).1 i : ℕ) = (if p 0 = i then 1 else 0) +
      (if p 1 = i then 1 else 0) + (if p 2 = i then 1 else 0) := rfl

theorem counts_prod (p : Fin 3 → Fin n) (t : Fin n → ℝ) :
    (∏ i, t i ^ ((counts p).1 i : ℕ)) = ∏ j, t (p j) := by
  have h (j : Fin 3) : (∏ i, t i ^ (if p j = i then 1 else 0 : ℕ)) = t (p j) := by
    rw [Finset.prod_eq_single (p j)]
    · simp
    · intro i _ h
      simp [Ne.symm h]
    · simp
  simp only [counts_apply, pow_add, Finset.prod_mul_distrib, h, Fin.prod_univ_three]

theorem TableSymm.counts_eq {T : Table ι R} (h : TableSymm T) (u : Fin n ≃ ι)
    {p q : Fin 3 → Fin n} (hp : counts p = counts q) :
    T (u (p 0)) (u (p 1)) (u (p 2)) = T (u (q 0)) (u (q 1)) (u (q 2)) := by
  let occ (x i : Fin n) : ℕ := if x = i then 1 else 0
  have he (i : Fin n) :
      occ (p 0) i + occ (p 1) i + occ (p 2) i =
      occ (q 0) i + occ (q 1) i + occ (q 2) i :=
    congrArg (fun α : MultiIndex n 3 => (α.1 i : ℕ)) hp
  have single {x y : Fin n} (hs : ∀ i, occ x i = occ y i) : x = y := by
    by_contra hn
    have h' := hs x
    simp [occ, Ne.symm hn] at h'
  have pair {x y v w : Fin n} (z : ι)
      (hs : ∀ i, occ x i + occ y i = occ v i + occ w i) :
      T z (u x) (u y) = T z (u v) (u w) := by
    have ht : x = v ∨ x = w := by
      by_contra! hn
      have h' := hs x
      simp [occ, hn.1.symm, hn.2.symm] at h'
    rcases ht with rfl|rfl
    · rw [show y = w from single (fun i => by have := hs i; omega)]
    · rw [show y = v from single (fun i => by have := hs i; omega), h.flip]
  have h₀ : p 0 = q 0 ∨ p 0 = q 1 ∨ p 0 = q 2 := by
    by_contra! hn
    have h' := he (p 0)
    simp [occ, hn.1.symm, hn.2.1.symm, hn.2.2.symm] at h'
  rcases h₀ with h₀|h₀|h₀
  · rw [h₀]
    apply pair
    intro i
    have hh := he i
    rw [h₀] at hh
    omega
  · rw [h.swap (u (q 0)), h₀]
    apply pair
    intro i
    have hh := he i
    rw [h₀] at hh
    omega
  · rw [h.flip (u (q 0)), h.swap (u (q 0)), h₀]
    apply pair
    intro i
    have hh := he i
    rw [h₀] at hh
    omega

def cubic [Field R] (u : Fin n ≃ ι) (T : Table ι R) (α : MultiIndex n 3) : R :=
  ∑ p : Fin 3 → Fin n, if counts p = α then T (u (p 0)) (u (p 1)) (u (p 2)) / 6 else 0

theorem evaluate_cubic (u : Fin n ≃ ι) (T : Table ι ℝ) (t : Fin n → ℝ) :
    evaluate (cubic u T) t =
      ∑ p : Fin 3 → Fin n, (∏ j, t (p j)) * (T (u (p 0)) (u (p 1)) (u (p 2)) / 6) := by
  simp only [evaluate, cubic, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, counts_prod, mul_comm]

theorem cubic_support [Field R] {u : Fin n ≃ ι} {T : Table ι R} {α : MultiIndex n 3}
    (h : cubic u T α ≠ 0) :
    ∃ p : Fin 3 → Fin n, counts p = α ∧ T (u (p 0)) (u (p 1)) (u (p 2)) ≠ 0 := by
  by_contra! hn
  apply h
  apply Finset.sum_eq_zero
  intro p _
  split
  · rw [hn p ‹_›, zero_div]
  · rfl

theorem cubic_squarefree [Field R] {u : Fin n ≃ ι} {T : Table ι R} (h : TableSymm T)
    {i : ι} (hi : ∀ j, T i i j = 0) : SquarefreeAt (u.symm i) (cubic u T) := by
  intro α hα
  obtain ⟨p, rfl, hp⟩ := cubic_support hα
  have hn (j : Fin 3) : p j = u.symm i → u (p j) = i :=
    fun hj => by rw [hj, u.apply_symm_apply]
  have h₀ : p 0 = u.symm i → p 1 ≠ u.symm i := fun h₁ h₂ =>
    hp (by rw [hn 0 h₁, hn 1 h₂, hi])
  have h₁ : p 0 = u.symm i → p 2 ≠ u.symm i := fun h₁ h₂ =>
    hp (by rw [hn 0 h₁, hn 2 h₂, h.flip, hi])
  have h₂ : p 1 = u.symm i → p 2 ≠ u.symm i := fun h₁ h₂ =>
    hp (by rw [hn 1 h₁, hn 2 h₂, h.swap, h.flip, hi])
  rw [counts_apply]
  split_ifs <;> omega

def multiplicity (p : Fin 3 → Fin n) : ℝ :=
  ∑ q : Fin 3 → Fin n, if counts q = counts p then (1:ℝ) else 0

theorem multiplicity_pos (p : Fin 3 → Fin n) : 0 < multiplicity p := by
  apply Finset.sum_pos'
  · intro q _
    split <;> norm_num
  · exact ⟨p, Finset.mem_univ _, by simp⟩

theorem cubic_counts {T : Table ι ℝ} (h : TableSymm T) (u : Fin n ≃ ι) (p : Fin 3 → Fin n) :
    cubic u T (counts p) = multiplicity p * (T (u (p 0)) (u (p 1)) (u (p 2)) / 6) := by
  rw [multiplicity, Finset.sum_mul, cubic]
  apply Finset.sum_congr rfl
  intro q _
  split
  · rw [h.counts_eq u ‹_›, one_mul]
  · rw [zero_mul]

theorem cubic_injective {T U : Table ι ℝ} (u : Fin n ≃ ι)
    (hT : TableSymm T) (hU : TableSymm U) (h : cubic u T = cubic u U) : T = U := by
  funext i j k
  let p := ![u.symm i, u.symm j, u.symm k]
  have he := congrFun h (counts p)
  rw [cubic_counts hT, cubic_counts hU] at he
  have hs := mul_left_cancel₀ (multiplicity_pos p).ne' he
  simpa [p] using (div_left_inj₀ (by norm_num : (6:ℝ) ≠ 0)).mp hs

end HeineShephard.Arithmetic
