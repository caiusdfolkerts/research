module

public import HeineShephard.Planar.NullFrame

/-! # Interpolation between two null directions

In the coordinates of `NullFrame`, the normalized null curve is
(1, x, x²/2). Two points of this curve and the distinguished vertical
null vector give a three-segment realization of every vector above
their chord.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {n : ℕ} {B : Mat n}

theorem interpolate {l r h d : ℝ} (hh : 0 ≤ h) (hl : l*h ≤ d) (hr : d ≤ r*h) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = h ∧ l*p + r*q = d := by
  rcases lt_or_ge l r with hlt | hle
  · have hpos := sub_pos.mpr hlt
    refine ⟨(r*h-d)/(r-l), (d-l*h)/(r-l), div_nonneg (sub_nonneg.mpr hr) hpos.le,
      div_nonneg (sub_nonneg.mpr hl) hpos.le, ?_, ?_⟩ <;> field_simp <;> ring
  · exact ⟨h,0,hh,le_rfl,add_zero _, by linarith [mul_le_mul_of_nonneg_right hle hh]⟩

theorem chord_realize (h z d : Vec n) (l r : ℝ)
    (he : ∀ i j, B i j = h i * z j + z i * h j - d i * d j)
    (hh : ∀ i, 0 ≤ h i) (hl : ∀ i, l*h i ≤ d i) (hr : ∀ i, d i ≤ r*h i)
    (hc : ∀ i, 0 ≤ 2*z i - (l+r)*d i + l*r*h i) : Realized B := by
  choose p q hp hq hs hd using fun i => interpolate (hh i) (hl i) (hr i)
  let w (i : Fin n) := z i - ((l+r)*d i - l*r*h i)/2
  let t := (r-l)^2/2
  have ht : 0 ≤ t := by unfold t; positivity
  let A : Mat 3 := !![0,1,1;1,0,t;1,t,0]
  have hA : Realized A := by
    apply hollow_small _ _ _ le_rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A, ht]
    · intro i
      fin_cases i <;> rfl
  apply hA.of_gram (fun i => ![w i,p i,q i])
  · intro i j
    fin_cases j
    · change 0 ≤ w i
      unfold w
      linarith only [hc i]
    · exact hp _
    · exact hq _
  · intro i j
    rw [pairing_sum, he]
    simp [Fin.sum_univ_three, A, w, t, ← hs i, ← hs j, ← hd i, ← hd j]
    ring

variable {A : Mat 4} {s : Fin 4}

theorem chord_bound (hb : A.IsSymm) (hn : Nonnegative A) (ht : Triangle A)
    (hs : A s s = 0) (z d : Vec 4)
    (he : ∀ i j, A i j = A s i * z j + z i * A s j - d i * d j)
    (a b : Fin 4) (ha : 0 < A s a) (hb' : 0 < A s b)
    (l r : ℝ) (hl : d a = l*A s a) (hr : d b = r*A s b) (hlt : l < r) (i : Fin 4) :
    0 ≤ 2*z i - (l+r)*d i + l*r*A s i := by
  have has : a ≠ s := fun hh => ha.ne (hs.symm.trans (congrArg (A s) hh.symm))
  have hbs : b ≠ s := fun hh => hb'.ne (hs.symm.trans (congrArg (A s) hh.symm))
  have hab : a ≠ b := by
    rintro rfl
    exact hlt.ne (mul_right_cancel₀ ha.ne' (hl.symm.trans hr))
  have htri : A s i * A a b ≤ A s a * A i b + A s b * A i a := by
    by_cases hsi : s = i
    · subst i
      rw [hs,zero_mul]
      exact add_nonneg (mul_nonneg ha.le hb'.le) (mul_nonneg hb'.le ha.le)
    by_cases hia : i = a
    · subst i
      exact le_add_of_nonneg_right (mul_nonneg hb'.le (hn _ _))
    by_cases hib : i = b
    · subst i
      rw [symm_entry hb b a]
      exact le_add_of_nonneg_left (mul_nonneg ha.le (hn _ _))
    exact ht.distinct hb hsi (Ne.symm has) (Ne.symm hbs) hia hib hab
  rw [he a b, he i b, he i a, hl, hr] at htri
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hb')
  linarith only [htri]

end HeineShephard.Planar
