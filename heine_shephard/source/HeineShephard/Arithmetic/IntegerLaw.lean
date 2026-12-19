module

public import HeineShephard.Arithmetic.Value
public import HeineShephard.Arithmetic.Support

/-!
# Arbitrary probability weights on the integers

Finite truncations give the lower bound after normalization. If the
bound is attained, deleting a single site and keeping one cross term
bounds the distance from that site to a fixed atom. In particular
every minimizer has finite support, with no initial support condition.
-/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology

namespace HeineShephard.Arithmetic.Shear

def integerTerm (l : ℝ) (p : ℤ → ℝ) (x : ℤ × ℤ) :=
  p x.1 * p x.2 * ((if x.1 = x.2 then 1 else 0) + l * |(x.1:ℝ) - x.2|) / 2

/-- The sum is over all ordered pairs of integers. A nonsummable
nonnegative series has no finite value in this relation. -/
structure IntegerValue (l : ℝ) (p : ℤ → ℝ) (z : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  mass : HasSum p 1
  value : HasSum (integerTerm l p) z

variable {l z : ℝ} {p : ℤ → ℝ}

theorem tent_int (i j : ℤ) : tent ((i:ℝ)-j) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · simp [he,tent]
  have h : 1 ≤ |(i:ℝ)-j| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr he)
  rw [tent,ite_eq_right he,max_eq_right (by linarith)]

theorem integerTerm_nonneg (hl : 0 ≤ l) (hp : ∀ i, 0 ≤ p i) (x : ℤ × ℤ) :
    0 ≤ integerTerm l p x := by
  unfold integerTerm
  split <;> have := hp x.1 <;> have := hp x.2 <;> positivity

theorem integerTerm_finite (hl : 0 < l) (hp : ∀ i, 0 ≤ p i) (s : Finset ℤ) :
    g l * (∑ i ∈ s, p i)^2 ≤ ∑ x ∈ s ×ˢ s, integerTerm l p x := by
  let b := ∑ i ∈ s, p i
  have hb : 0 ≤ b := sum_nonneg (fun i _ => hp i)
  rcases hb.eq_or_lt with he|h
  · rw [show ∑ i ∈ s, p i = 0 from he.symm]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact sum_nonneg fun i _ => integerTerm_nonneg hl.le hp i
  let w : s → ℝ := fun i => p i / b
  have hw : Law w := by
    refine ⟨fun i => div_nonneg (hp _) hb,?_⟩
    unfold w
    rw [← sum_div,← sum_subtype s (fun _ => Iff.rfl) p]
    exact div_self h.ne'
  obtain ⟨m,u,ho⟩ := exists_optimal hl
  have hv := ho.integer_bound hw (fun i => i.val)
  rw [← ho.value hl] at hv
  let t : s → ℝ := fun i => (i.val:ℝ)
  have ha : g l ≤ (collision w t + l * energy w t) / 2 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact hv
  apply (mul_le_mul_of_nonneg_right ha (sq_nonneg b)).trans
  apply le_of_eq
  rw [sum_product,sum_subtype s (fun _ => Iff.rfl)]
  unfold collision energy spacing
  simp only [mul_sum,← sum_add_distrib,sum_div,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_subtype s (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro j hj
  simp only [w,t,integerTerm,tent_int]
  field_simp

theorem IntegerValue.partial (h : IntegerValue l p z) (hl : 0 < l) (s : Finset (ℤ × ℤ)) :
    ∑ x ∈ s, integerTerm l p x ≤ z :=
  (h.value.summable.sum_le_tsum s (fun i _ => integerTerm_nonneg hl.le h.nonneg i)).trans_eq
    h.value.tsum_eq

theorem IntegerValue.lower (h : IntegerValue l p z) (hl : 0 < l) : g l ≤ z := by
  have ht : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, p i) atTop (𝓝 1) := h.mass
  have hu := (tendsto_const_nhds (x := g l)).mul (ht.pow 2)
  rw [one_pow,mul_one] at hu
  exact le_of_tendsto hu (Eventually.of_forall fun s =>
    (integerTerm_finite hl h.nonneg s).trans (h.partial hl _))

theorem IntegerValue.delete_atom (h : IntegerValue l p z) (hl : 0 < l) (i j : ℤ) :
    integerTerm l p (i,j) + g l * (1 - p i)^2 ≤ z := by
  have ht : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, p k) atTop (𝓝 1) := h.mass
  apply le_of_tendsto (tendsto_const_nhds.add
    (tendsto_const_nhds.mul ((ht.sub_const (p i)).pow 2)))
  filter_upwards [eventually_ge_atTop ({i} : Finset ℤ)] with s hs
  have hi : i ∈ s := singleton_subset_iff.mp hs
  have hh := h.partial hl (insert (i,j) (s.erase i ×ˢ s.erase i))
  rw [sum_insert (by simp)] at hh
  rw [← sum_erase_add s p hi,add_sub_cancel_right]
  exact (add_le_add_right (integerTerm_finite hl h.nonneg (s.erase i)) _).trans hh

theorem IntegerValue.finite (h : IntegerValue l p (g l)) (hl : 0 < l) :
    (Function.support p).Finite := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! h'
    have he : p = 0 := funext fun i => (h' i).antisymm (h.nonneg i)
    have hv := h.mass
    rw [he] at hv
    exact one_ne_zero (hv.unique hasSum_zero)
  have hg : 0 ≤ g l := by simpa using h.partial hl ∅
  have hpos := mul_pos hl hj
  obtain ⟨N,hN⟩ := exists_nat_gt (4*g l / (l*p j))
  apply (Set.finite_Icc (j - N) (j + N)).subset
  intro i hi
  have hp := (h.nonneg i).lt_of_ne (Ne.symm hi)
  have hdist : |(i:ℝ)-j| ≤ 4*g l / (l*p j) := by
    rw [le_div_iff₀ hpos]
    apply (mul_le_mul_iff_right₀ hp).mp
    have ht := h.delete_atom hl i j
    simp only [integerTerm] at ht
    split at ht <;> linarith [mul_nonneg hg (sq_nonneg (p i)),mul_pos hp hj]
  have hq := abs_le.mp (hdist.trans hN.le)
  constructor
  · exact_mod_cast (show (j:ℝ) - N ≤ i by linarith)
  exact_mod_cast (show (i:ℝ) ≤ j + N by linarith)

def intBlock (a : ℤ) (n : ℕ) (i : Fin n) := a + (i.val:ℤ)

theorem intBlock_injective (a : ℤ) (n : ℕ) : Function.Injective (intBlock a n) := by
  intro i j h
  unfold intBlock at h
  omega

variable {a : ℤ} {n : ℕ}

theorem supported_on_intBlock (hp : (Function.support p).Finite) :
    ∃ a : ℤ, ∃ n : ℕ, ∀ j ∉ Set.range (intBlock a n), p j = 0 := by
  obtain ⟨a,b,h⟩ := bddBelow_bddAbove_iff_subset_Icc.mp ⟨hp.bddBelow,hp.bddAbove⟩
  refine ⟨a,(b-a).toNat+1,?_⟩
  intro j hj
  by_contra he
  obtain ⟨h₁,h₂⟩ := h he
  exact hj ⟨⟨(j-a).toNat,by omega⟩,by simp [intBlock,Int.toNat_of_nonneg (sub_nonneg.mpr h₁)]⟩

theorem block_sum (hw : Law (p ∘ intBlock a n)) (l : ℝ) :
    (∑ x : Fin n × Fin n, integerTerm l p (Prod.map (intBlock a n) (intBlock a n) x)) =
      score n l (cumulative (p ∘ intBlock a n) Fin.val) := by
  let w := p ∘ intBlock a n
  let t := fun i : Fin n => (i.val:ℝ)
  have he (i j : Fin n) :
      integerTerm l p (intBlock a n i,intBlock a n j) =
      (w i*w j * tent (t i - t j) + l * (w i*w j * |t i - t j|)) / 2 := by
    have hc : (intBlock a n i:ℝ) - intBlock a n j = t i - t j := by
      simp [intBlock,t]
    rw [← hc,integerTerm]
    simp only [tent_int,w,Function.comp_apply]
    ring
  rw [Fintype.sum_prod_type]
  calc
    _ = (collision w t + l * energy w t) / 2 := by
      simp only [Prod.map_apply,he,collision,energy,spacing,mul_sum,← sum_add_distrib,sum_div]
    _ = _ := by
      rw [collision_nat w (fun i => i.isLt),energy_nat hw (fun i => i.isLt),score]
      unfold w
      ring

theorem integerValue_block (hs : ∀ j ∉ Set.range (intBlock a n), p j = 0) :
    IntegerValue l p z ↔ Law (p ∘ intBlock a n) ∧
      z = score n l (cumulative (p ∘ intBlock a n) Fin.val) := by
  have hi := intBlock_injective a n
  have hp (x : ℤ × ℤ) (hx : x ∉ Set.range (Prod.map (intBlock a n) (intBlock a n))) :
      integerTerm l p x = 0 := by
    by_cases h₁ : x.1 ∈ Set.range (intBlock a n)
    · have h₂ : x.2 ∉ Set.range (intBlock a n) := by
        rintro ⟨j,hj⟩
        obtain ⟨i,hi⟩ := h₁
        exact hx ⟨(i,j),Prod.ext hi hj⟩
      simp [integerTerm,hs _ h₂]
    simp [integerTerm,hs _ h₁]
  have hsum := hasSum_fintype (p ∘ intBlock a n)
  have hvalue := hasSum_fintype (integerTerm l p ∘ Prod.map (intBlock a n) (intBlock a n))
  have hm := (hi.hasSum_iff hs).mp hsum
  have hv := ((hi.prodMap hi).hasSum_iff hp).mp hvalue
  constructor
  · intro h
    have hw : Law (p ∘ intBlock a n) := ⟨fun _ => h.nonneg _,hm.unique h.mass⟩
    exact ⟨hw,(h.value.unique hv).trans (block_sum hw _)⟩
  rintro ⟨hw,rfl⟩
  refine ⟨?_,hw.2 ▸ hm,?_⟩
  · intro i
    by_cases hx : i ∈ Set.range (intBlock a n)
    · obtain ⟨j,rfl⟩ := hx
      exact hw.1 _
    exact (hs i hx).ge
  rw [← block_sum hw]
  exact hv

theorem integer_minimum (hl : 0 < l) :
    IsLeast {z | ∃ p : ℤ → ℝ, IntegerValue l p z} (g l) := by
  obtain ⟨n,u,hu⟩ := exists_optimal hl
  let p := Function.extend (intBlock 0 n) (weights n u) (0 : ℤ → ℝ)
  have hp (j : ℤ) (hj : j ∉ Set.range (intBlock 0 n)) : p j = 0 :=
    Function.extend_apply' _ _ _ hj
  have hw : p ∘ intBlock 0 n = weights n u :=
    funext fun i => (intBlock_injective _ _).extend_apply _ _ i
  refine ⟨⟨p,?_⟩,?_⟩
  · rw [integerValue_block hp,hw,hu.value hl]
    exact ⟨hu.toPath.law,(hu.toPath.padded_score (hu.toPath.law.path (fun i => i.isLt))
      (k := 0) (by omega) (fun j hj => by rw [Nat.zero_add,hu.toPath.cumulative_eq hj]) l)⟩
  rintro z ⟨q,hq⟩
  exact hq.lower hl

theorem IntegerValue.path (h : IntegerValue l p (g l)) (hl : 0 < l) :
    ∃ a : ℤ, ∃ n : ℕ, ∃ u, Optimal n l u ∧
      (∀ i < n, p (a+i) = step u i) ∧
      ∀ j, (j < a ∨ a + (n:ℤ) ≤ j) → p j = 0 := by
  obtain ⟨a,m,hs⟩ := supported_on_intBlock (h.finite hl)
  obtain ⟨hw,he⟩ := (integerValue_block hs).mp h
  obtain ⟨n,u,ho⟩ := exists_optimal hl
  refine ⟨a,m,_,ho.of_same_score (hw.path (fun i => i.isLt)) (he.symm.trans (ho.value hl)),?_,?_⟩
  · intro i hi
    rw [cumulative_step,sum_eq_single (⟨i,hi⟩ : Fin m)]
    · simp [intBlock]
    · intro j _ hj
      exact (ite_eq_right (fun he => hj (Fin.ext he)))
    · simp
  intro j hj
  apply hs
  rintro ⟨i,rfl⟩
  unfold intBlock at hj
  omega

theorem IntegerValue.consecutive (h : IntegerValue l p (g l)) (hl : 0 < l)
    {i j k : ℤ} (hi : 0 < p i) (hk : 0 < p k) (hij : i ≤ j) (hjk : j ≤ k) : 0 < p j := by
  obtain ⟨a,m,u,hu,hp,hs⟩ := h.path hl
  have hi' : ¬(i < a ∨ a + (m:ℤ) ≤ i) := fun he => hi.ne' (hs i he)
  have hk' : ¬(k < a ∨ a + (m:ℤ) ≤ k) := fun he => hk.ne' (hs k he)
  obtain _|m := m
  · omega
  have he (v : ℤ) (hv : i ≤ v) (hv' : v ≤ k) :
      p v = step u (v-a).toNat := by
    rw [← hp _ (by omega),show a + ((v-a).toNat:ℤ) = v by omega]
  rw [he i le_rfl (by omega),step,sub_pos] at hi
  rw [he k (by omega) le_rfl,step,sub_pos] at hk
  rw [he j hij hjk]
  apply (hu.inc _ (by omega)).lt_of_ne
  intro hz
  rcases hu.no_gaps hl (by omega) hz.symm with h₀|h₁
  · have hi'' : i < j := by
      by_contra! h'
      have hi₀ := hij.antisymm h'
      subst j
      rw [step] at hz
      linarith
    linarith [hu.monotone (show (i-a).toNat+1 ≤ (j-a).toNat by omega) (by omega),
      (hu.bounds (show (i-a).toNat ≤ m+1 by omega)).1]
  linarith [hu.monotone (show (j-a).toNat ≤ (k-a).toNat by omega) (by omega),
    (hu.bounds (show (k-a).toNat+1 ≤ m+1 by omega)).2]

/-- Among *all* probability sequences on the integers, including
arbitrary infinite tails, the optimal law in an open phase is unique
up to translation and has the indicated N strictly positive masses. -/
theorem integer_optimal_iff (hn : 2 ≤ n) (h₁ : cut (n+1) < l) (h₂ : l < cut n) :
    IntegerValue l p (g l) ↔ ∃ a : ℤ,
      (∀ j, 0 < p j ↔ a ≤ j ∧ j < a+n) ∧
      (∀ j, (j < a ∨ a+(n:ℤ) ≤ j) → p j = 0) ∧
      ∀ j < n, p (a+j) = sin (argument l / 2) / sin (n*argument l/2) *
          cos (((j:ℝ)+1-((n:ℝ)+1)/2)*argument l) := by
  have hl := (cut_pos (Nat.succ_pos n)).trans h₁
  constructor
  · intro h
    obtain ⟨a,m,u,hu,hp,hs⟩ := h.path hl
    obtain ⟨b,hb,hb',hw⟩ := hu.open_weights hn h₁ h₂
    have hc (j : ℤ) : 0 < p j ↔ a+b ≤ j ∧ j < a+b+n := by
      by_cases hj : j < a ∨ a+(m:ℤ) ≤ j
      · rw [hs _ hj]
        constructor
        · exact fun h' => (lt_irrefl _ h').elim
        omega
      have he : p j = step u (j-a).toNat := by
        rw [← hp _ (by omega),show a + ((j-a).toNat:ℤ) = j by omega]
      rw [he,hb' _ (by omega)]
      omega
    refine ⟨a+b,hc,?_,?_⟩
    · intro j hj
      exact le_antisymm (le_of_not_gt (fun he => by have := (hc j).mp he; omega)) (h.nonneg _)
    intro j hj
    rw [show a + (b:ℤ) + j = a + ((b+j:ℕ):ℤ) by omega,hp _ (by omega),hw _ hj]
  rintro ⟨a,-,hs,hw⟩
  have hs' (j : ℤ) (hj : j ∉ Set.range (intBlock a n)) : p j = 0 := by
    apply hs
    by_contra! h'
    exact hj ⟨⟨(j-a).toNat,by omega⟩,by simp [intBlock,Int.toNat_of_nonneg (by omega : 0 ≤ j-a)]⟩
  have hw' : p ∘ intBlock a n = weights n (profile n (argument l)) := by
    funext i
    exact (hw _ i.isLt).trans (profile_weights _ _ _).symm
  have ho := phase_optimal hn h₁.le h₂.le
  rw [integerValue_block hs',hw',ho.value hl]
  exact ⟨ho.toPath.law,ho.toPath.padded_score (ho.toPath.law.path (fun i => i.isLt))
    (k := 0) (by omega) (fun j hj => by rw [Nat.zero_add,ho.toPath.cumulative_eq hj]) l⟩

end HeineShephard.Arithmetic.Shear
