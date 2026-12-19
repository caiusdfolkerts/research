module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Ordered Gram data and weighted states

We use the two chains of §3.1, with the upper chain already reversed and
complemented. A state carries **half** the slope gap. Consequently no
normalization of total weight is needed in the intermediate representation.
The final conversion normalizes the weights and rescales the states together.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace HeineShephard.Planar

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Number of slots for the two chains in Theorem 3.2. -/
def N (n : ℕ) : ℕ := (n + 1).choose 2 + n - 1

/-- Number of common oriented edge directions in Theorem 3.2. -/
def R (r : ℕ) : ℕ := (r + 2).choose 2

theorem N_add_two {n : ℕ} (hn : 0 < n) : N n + 2 = R n := by
  unfold N R
  rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
  simp only [Nat.succ_eq_add_one, show (1 : ℕ) + 1 = 2 from rfl]
  omega

theorem R_mono : Monotone R := by
  intro i j h
  exact Nat.choose_le_choose 2 (Nat.add_le_add_right h 2)

theorem N_mono : Monotone N := by
  intro i j h
  unfold N
  exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.choose_le_choose 2 (Nat.add_le_add_right h 1)) h) 1

theorem N_pos {n : ℕ} (hn : 0 < n) : 0 < N n := by
  exact lt_of_lt_of_le (show 0 < N 1 by decide) (N_mono hn)

/-- The ordered Gram system (3.2)–(3.3), including the row box, normalization,
the two consecutive blocks (possibly empty), and the scalar mean equation. -/
def OrderedGram {n : ℕ} (B : Mat n) : Prop :=
  ∃ split : Fin (N n + 1), ∃ m : Vec n, ∃ h : Vec (N n), ∃ v : Fin (N n) → Vec n,
    ∃ δ : ℝ,
    (∀ i, 0 ≤ m i) ∧ (∀ k, 0 ≤ h k) ∧ -1 ≤ δ ∧ δ ≤ 1 ∧
    (∑ k, h k ^ 2) = 1 ∧
    (∀ k i, -h k * m i ≤ v k i ∧ v k i ≤ h k * m i) ∧
    (∀ k l : Fin (N n), k < l → (k.val < split.val ↔ l.val < split.val) →
      ∀ i, h l * v k i ≤ h k * v l i) ∧
    (∀ i j, 4 * B i j = m i * m j - ∑ k, v k i * v k j) ∧
    (∀ i, (∑ k, h k * v k i) = δ * m i)

variable {n k : ℕ} {B : Mat n}

/-- Twice the symmetric polarization of H_m(z). -/
def H (m z : Vec n) (i j : Fin n) : ℝ :=
  z i * (m j - z j) + z j * (m i - z i)

/-- Unnormalized positive states with a single split. -/
structure States (B : Mat n) (k : ℕ) where
  m : Vec n
  z : Fin k → Vec n
  w : Vec k
  c : ℝ
  split : ℕ
  split_le : split ≤ k
  nonneg : ∀ i, 0 ≤ m i
  pos : ∀ u, 0 < w u
  box : ∀ u i, 0 ≤ z u i ∧ z u i ≤ m i
  inc : ∀ u v : Fin k, u < v → (u.val < split ↔ v.val < split) → ∀ i, z u i ≤ z v i
  mean : ∀ i, (∑ u, w u * z u i) = c * m i
  energy : ∀ i j, 2 * B i j = ∑ u, w u * H m (z u) i j

theorem H_symm (m z : Vec n) (i j : Fin n) : H m z i j = H m z j i := add_comm _ _

theorem States.symm (D : States B k) (i j : Fin n) : B i j = B j i := by
  have hi := D.energy i j
  simp_rw [H_symm D.m _ i j] at hi
  linarith [D.energy j i]

theorem States.entry_nonneg (D : States B k) (i j : Fin n) : 0 ≤ B i j := by
  have hs : 0 ≤ 2 * B i j := by
    rw [D.energy]
    exact sum_nonneg fun u _ => mul_nonneg (D.pos u).le (add_nonneg
      (mul_nonneg (D.box u i).1 (sub_nonneg.mpr (D.box u j).2))
      (mul_nonneg (D.box u j).1 (sub_nonneg.mpr (D.box u i).2)))
  linarith

theorem States.exists_width (D : States B k) (hne : B ≠ 0) : ∃ i, 0 < D.m i := by
  by_contra! h
  apply hne
  ext i j
  have hm (i : Fin n) : D.m i = 0 := le_antisymm (h i) (D.nonneg i)
  have hz (u : Fin k) (i : Fin n) : D.z u i = 0 :=
    le_antisymm ((D.box u i).2.trans (h i)) (D.box u i).1
  simpa [H, hm, hz] using D.energy i j

theorem States.exists_slot (D : States B k) (hne : B ≠ 0) : 0 < k := by
  by_contra! h
  have : k = 0 := by omega
  subst k
  apply hne
  ext i j
  simpa using D.energy i j

theorem States.mean_bounds (D : States B k) (hne : B ≠ 0) :
    0 ≤ D.c ∧ D.c ≤ ∑ u, D.w u := by
  obtain ⟨i, hi⟩ := D.exists_width hne
  constructor
  · apply nonneg_of_mul_nonneg_left _ hi
    rw [← D.mean]
    exact sum_nonneg fun u _ => mul_nonneg (D.pos u).le (D.box u i).1
  · apply le_of_mul_le_mul_right _ hi
    rw [← D.mean, Finset.sum_mul]
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (D.box u i).2 (D.pos u).le

/-- Intersecting a split with an increasing subsequence yields a split. -/
theorem split_subsequence {l k : ℕ} (split : ℕ) (e : Fin l ↪o Fin k) :
    ∃ d ≤ l, ∀ u : Fin l, u.val < d ↔ (e u).val < split := by
  let S := univ.filter (fun u : Fin l => split ≤ (e u).val)
  by_cases hs : S.Nonempty
  · let b := S.min' hs
    have hb : split ≤ (e b).val := (mem_filter.mp (S.min'_mem hs)).2
    refine ⟨b.val, b.isLt.le, fun u => ?_⟩
    constructor
    · intro hu
      by_contra! h
      have := S.min'_le u (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (not_le_of_gt (show u < b from hu)) this
    · intro h
      exact (show u < b from e.lt_iff_lt.mp (Fin.mk_lt_mk.mpr (lt_of_lt_of_le h hb)))
  · refine ⟨l, le_rfl, fun u => iff_of_true u.isLt ?_⟩
    by_contra! h
    exact hs ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩

/-- Restrict to the strictly positive entries before renumbering the states.
The zero entries of the original Gram system do not constrain the order. -/
theorem states_of_nonnegative (m : Vec n) (z : Fin k → Vec n) (w : Vec k)
    (c : ℝ) (split : ℕ)
    (hm : ∀ i, 0 ≤ m i) (hw : ∀ u, 0 ≤ w u)
    (hbox : ∀ u, 0 < w u → ∀ i, 0 ≤ z u i ∧ z u i ≤ m i)
    (hinc : ∀ u v : Fin k, 0 < w u → 0 < w v → u < v →
      (u.val < split ↔ v.val < split) → ∀ i, z u i ≤ z v i)
    (hmean : ∀ i, (∑ u, w u * z u i) = c * m i)
    (henergy : ∀ i j, 2 * B i j = ∑ u, w u * H m (z u) i j) :
    Nonempty (States B (univ.filter (fun u => 0 < w u)).card) := by
  let S := univ.filter (fun u => 0 < w u)
  let e := S.orderEmbOfFin rfl
  obtain ⟨d, hd, hd'⟩ := split_subsequence split e
  have hp (t : Fin S.card) : 0 < w (e t) :=
    (mem_filter.mp (S.orderEmbOfFin_mem rfl t)).2
  have hsum (f : Fin k → ℝ) : ∑ t, w (e t) * f (e t) = ∑ u, w u * f u := by
    calc
      _ = ∑ u ∈ S, w u * f u := by
        simpa only [e, S.map_orderEmbOfFin_univ rfl, RelEmbedding.coe_toEmbedding] using
          (sum_map univ e.toEmbedding (fun u => w u * f u)).symm
      _ = _ := by
        apply sum_subset (subset_univ _)
        intro u _ hu
        have hw0 : w u = 0 := le_antisymm (not_lt.mp
          (fun h => hu (mem_filter.mpr ⟨mem_univ _, h⟩))) (hw u)
        rw [hw0, zero_mul]
  refine ⟨⟨m, fun t => z (e t), fun t => w (e t), c, d, hd, hm, hp,
    fun t => hbox (e t) (hp t), ?_, ?_, ?_⟩⟩
  · intro t u htu hs i
    exact hinc (e t) (e u) (hp t) (hp u) (e.strictMono htu)
      ((hd' t).symm.trans (hs.trans (hd' u))) i
  · intro i
    exact (hsum (fun u => z u i)).trans (hmean i)
  · intro i j
    exact (henergy i j).trans (hsum (fun u => H m (z u) i j)).symm

/-- Recover the increasing chains directly from (3.2)–(3.3). -/
theorem OrderedGram.states (hg : OrderedGram B) :
    ∃ k ≤ N n, Nonempty (States B k) := by
  obtain ⟨split, m, h, v, δ, hm, hh, _, _, hnorm, hbox, hord, hgram, hmean⟩ := hg
  let z (u : Fin (N n)) (i : Fin n) := (m i + v u i / h u) / 2
  have hz (u : Fin (N n)) (i : Fin n) : h u * z u i = (h u * m i + v u i) / 2 := by
    by_cases hu : h u = 0
    · have hv := hbox u i
      simp only [hu, neg_zero, zero_mul] at hv
      simp [hu, le_antisymm hv.2 hv.1]
    · unfold z
      field_simp
  refine ⟨(univ.filter (fun u => 0 < h u ^ 2)).card,
    (card_filter_le _ _).trans (by simp), ?_⟩
  apply states_of_nonnegative m z (fun u => h u ^ 2) ((1 + δ) / 2) split.val hm
    (fun u => sq_nonneg _)
  · intro u hu i
    have hu' : 0 < h u := (hh u).lt_of_ne (by
      intro he
      simp [← he] at hu)
    constructor
    · apply nonneg_of_mul_nonneg_right _ hu'
      rw [hz]
      linarith [(hbox u i).1]
    · apply le_of_mul_le_mul_left _ hu'
      rw [hz]
      linarith [(hbox u i).2]
  · intro u t hu ht hut hs i
    have hu' : 0 < h u := (hh u).lt_of_ne (by intro he; simp [← he] at hu)
    have ht' : 0 < h t := (hh t).lt_of_ne (by intro he; simp [← he] at ht)
    apply le_of_mul_le_mul_left _ (mul_pos hu' ht')
    calc
      _ = h t * (h u * z u i) := by ring
      _ ≤ h u * (h t * z t i) := by rw [hz, hz]; linarith [hord u t hut hs i]
      _ = _ := by ring
  · intro i
    calc
      _ = ∑ u, (h u ^ 2 * m i + h u * v u i) / 2 := by
        apply sum_congr rfl
        intro u _
        rw [pow_two, mul_assoc, hz]
        ring
      _ = _ := by simp_rw [div_eq_mul_inv]; rw [← sum_mul, sum_add_distrib, ← sum_mul, hnorm, hmean]; ring
  · intro i j
    calc
      _ = (∑ u, (h u ^ 2 * (m i * m j) - v u i * v u j)) / 2 := by
        rw [sum_sub_distrib, ← sum_mul, hnorm]
        linarith [hgram i j]
      _ = _ := by
        rw [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro u _
        have h1 : v u i = 2 * h u * z u i - h u * m i := by linarith [hz u i]
        have h2 : v u j = 2 * h u * z u j - h u * m j := by linarith [hz u j]
        rw [h1, h2]
        unfold H
        ring

theorem orderedGram_zero (hn : 0 < n) : OrderedGram (0 : Mat n) := by
  let u : Fin (N n) := ⟨0, N_pos hn⟩
  refine ⟨0, 0, fun t => if t = u then 1 else 0, 0, 0, by simp, ?_,
    by norm_num, by norm_num, ?_, by simp, by simp, by simp, by simp⟩
  · intro t
    by_cases ht : t = u <;> simp [ht]
  · simp

/-- Pad a solution indexed by a shorter initial segment with zero columns. -/
theorem orderedGram_pad (hk : k ≤ N n) (split : ℕ) (hs : split ≤ k)
    (m : Vec n) (h : Vec k) (v : Fin k → Vec n) (δ : ℝ)
    (hm : ∀ i, 0 ≤ m i) (hh : ∀ u, 0 ≤ h u)
    (hlo : -1 ≤ δ) (hhi : δ ≤ 1) (hnorm : (∑ u, h u ^ 2) = 1)
    (hbox : ∀ u i, -h u * m i ≤ v u i ∧ v u i ≤ h u * m i)
    (hord : ∀ u t : Fin k, u < t → (u.val < split ↔ t.val < split) →
      ∀ i, h t * v u i ≤ h u * v t i)
    (hgram : ∀ i j, 4 * B i j = m i * m j - ∑ u, v u i * v u j)
    (hmean : ∀ i, (∑ u, h u * v u i) = δ * m i) :
    OrderedGram B := by
  let a : Vec (N n) := fun u => if hu : u.val < k then h ⟨u, hu⟩ else 0
  let z : Fin (N n) → Vec n := fun u => if hu : u.val < k then v ⟨u, hu⟩ else 0
  have sums (f : ℝ → Vec n → ℝ) (hzero : f 0 0 = 0) :
      (∑ u, f (a u) (z u)) = ∑ u, f (h u) (v u) := by
    symm
    apply Fintype.sum_of_injective (Fin.castLE hk) (Fin.castLE_injective hk)
    · intro u hu
      have hnot : ¬u.val < k := fun h' => hu ⟨⟨u.val, h'⟩, rfl⟩
      simp [a, z, hnot, hzero]
    · intro u
      simp [a, z, u.isLt]
  refine ⟨⟨split, Nat.lt_succ_of_le (hs.trans hk)⟩, m, a, z, δ, hm, ?_, hlo, hhi,
    (sums (fun x _ => x ^ 2) (by simp)).trans hnorm, ?_, ?_, ?_, ?_⟩
  · intro u
    unfold a
    split
    · apply hh
    · exact le_rfl
  · intro u i
    by_cases hu : u.val < k
    · simpa only [a, z, dite_eq_left hu] using hbox ⟨u, hu⟩ i
    · simp [a, z, hu]
  · intro u t hut hsplit i
    by_cases ht : t.val < k
    · have hu := lt_trans (show u.val < t.val from hut) ht
      simpa only [a, z, dite_eq_left ht, dite_eq_left hu] using
        hord ⟨u, hu⟩ ⟨t, ht⟩ hut hsplit i
    · simp [a, z, ht]
  · intro i j
    rw [sums (fun _ p => p i * p j) (by simp), hgram]
  · intro i
    exact (sums (fun x p => x * p i) (by simp)).trans (hmean i)

/-- The normalization of (3.6) followed by the change of variables in (3.3).
The scale of the states is multiplied by the square root of the total weight. -/
theorem States.orderedGram (D : States B k) (hn : 0 < n) (hk : k ≤ N n) :
    OrderedGram B := by
  by_cases hne : B = 0
  · rw [hne]
    exact orderedGram_zero hn
  let W := ∑ u, D.w u
  let L := Real.sqrt W
  have hW : 0 < W := sum_pos (fun u _ => D.pos u)
    ⟨⟨0, D.exists_slot hne⟩, mem_univ _⟩
  have hL : 0 < L := Real.sqrt_pos.mpr hW
  have hL2 : L ^ 2 = W := Real.sq_sqrt hW.le
  let a (u : Fin k) := Real.sqrt (D.w u)
  have ha (u : Fin k) : 0 ≤ a u := Real.sqrt_nonneg _
  have ha2 (u : Fin k) : a u ^ 2 = D.w u := Real.sq_sqrt (D.pos u).le
  obtain ⟨hlo, hhi⟩ := D.mean_bounds hne
  change D.c ≤ W at hhi
  apply orderedGram_pad hk D.split D.split_le (fun i => L * D.m i)
    (fun u => a u / L) (fun u i => a u * (2 * D.z u i - D.m i))
    ((2 * D.c - W) / W) (fun i => mul_nonneg hL.le (D.nonneg i))
    (fun u => div_nonneg (ha u) hL.le)
  · rw [le_div_iff₀ hW]
    linarith
  · rw [div_le_iff₀ hW]
    linarith
  · simp_rw [div_pow, hL2, ha2, div_eq_mul_inv]
    rw [← sum_mul]
    exact mul_inv_cancel₀ hW.ne'
  · intro u i
    rw [neg_mul, div_mul_eq_mul_div, ← mul_assoc, mul_assoc (a u) L,
      mul_left_comm (a u) L, mul_div_cancel_left₀ _ hL.ne']
    constructor
    · rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [(D.box u i).1]) (ha u)
    · exact mul_le_mul_of_nonneg_left (by linarith [(D.box u i).2]) (ha u)
  · intro u t hut hs i
    calc
      _ = a u * a t / L * (2 * D.z u i - D.m i) := by ring
      _ ≤ a u * a t / L * (2 * D.z t i - D.m i) :=
        mul_le_mul_of_nonneg_left (by linarith [D.inc u t hut hs i])
          (div_nonneg (mul_nonneg (ha u) (ha t)) hL.le)
      _ = _ := by ring
  · intro i j
    have hv : (∑ u, a u * (2 * D.z u i - D.m i) * (a u * (2 * D.z u j - D.m j))) =
        W * (D.m i * D.m j) - 2 * (2 * B i j) := by
      rw [D.energy, mul_sum, show W = ∑ u, D.w u from rfl, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      rw [← ha2]
      unfold H
      ring
    rw [hv, ← hL2]
    ring
  · intro i
    calc
      _ = (2 * (∑ u, D.w u * D.z u i) - (∑ u, D.w u) * D.m i) / L := by
        rw [mul_sum, sum_mul, ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro u _
        rw [← ha2]
        ring
      _ = (2 * D.c - W) / W * (L * D.m i) := by
        rw [D.mean, show (∑ u, D.w u) = W from rfl, ← hL2]
        field_simp

end HeineShephard.Planar
