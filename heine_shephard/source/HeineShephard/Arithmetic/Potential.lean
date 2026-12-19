module

public import HeineShephard.Arithmetic.IntegerLaw

/-! # First variation of the integer problem

The variation changes a single atom before renormalization. The
identity of the potential on the support and its inequality off the
support follow from the two signs of this variation. -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology

namespace HeineShephard.Arithmetic.Shear

def sitePotential (l : ℝ) (p : ℤ → ℝ) (k : ℤ) :=
  p k + l * ∑' j : ℤ, |(k:ℝ)-j| * p j

def kernelEntry (l : ℝ) (i j : ℤ) := (if i = j then 1 else 0) + l * |(i:ℝ)-j|

def varyAtom (p : ℤ → ℝ) (k : ℤ) (t : ℝ) (i : ℤ) := p i + if i = k then t else 0

variable {l : ℝ} {p : ℤ → ℝ} {s : Finset ℤ} {k : ℤ}

theorem kernelEntry_symm (l : ℝ) (i j : ℤ) : kernelEntry l i j = kernelEntry l j i := by
  rw [kernelEntry,kernelEntry,abs_sub_comm]
  simp [eq_comm]

theorem sitePotential_sum (hs : ∀ i ∉ s, p i = 0) (hk : k ∈ s) (l : ℝ) :
    sitePotential l p k = ∑ j ∈ s, kernelEntry l k j * p j := by
  have he : (∑' j : ℤ, |(k:ℝ)-j| * p j) = ∑ j ∈ s, |(k:ℝ)-j| * p j :=
    tsum_eq_sum fun j hj => by rw [hs _ hj,mul_zero]
  simp only [sitePotential,he,kernelEntry,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
    mul_sum,mul_assoc]
  simp [hk]

theorem varyAtom_terms (l t : ℝ) (i j : ℤ) :
    integerTerm l (varyAtom p k t) (i,j) =
      integerTerm l p (i,j) +
        (if i = k then (t/2) * (kernelEntry l k j * p j) else 0) +
        (if j = k then (t/2) * (kernelEntry l k i * p i) else 0) +
        (if i = k then if j = k then t^2/2 else 0 else 0) := by
  change varyAtom p k t i * varyAtom p k t j * kernelEntry l i j / 2 =
    p i * p j * kernelEntry l i j / 2 + _ + _ + _
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst i j
    simp [varyAtom,kernelEntry]
    ring
  · subst i
    simp [varyAtom,hj]
    ring
  · subst j
    rw [kernelEntry_symm l i k]
    simp [varyAtom,hi]
    ring
  simp [varyAtom,hi,hj]

theorem varyAtom_sum (hs : ∀ i ∉ s, p i = 0) (hk : k ∈ s) (l t : ℝ) :
    (∑ z ∈ s ×ˢ s, integerTerm l (varyAtom p k t) z) =
      (∑ z ∈ s ×ˢ s, integerTerm l p z) + t * sitePotential l p k + t^2/2 := by
  have ha : (∑ i ∈ s, ∑ j ∈ s, if i = k then (t/2) * (kernelEntry l k j * p j) else 0) =
      t/2 * sitePotential l p k := by
    rw [sum_comm,sitePotential_sum hs hk]
    simp [hk,mul_sum]
  have hb : (∑ i ∈ s, ∑ j ∈ s, if j = k then (t/2) * (kernelEntry l k i * p i) else 0) =
      t/2 * sitePotential l p k := sum_comm.trans ha
  have hc : (∑ i ∈ s, ∑ j ∈ s, if i = k then if j = k then t^2/2 else 0 else 0) =
      t^2/2 := by
    rw [sum_comm]
    simp [hk]
  simp only [sum_product,varyAtom_terms,sum_add_distrib,ha,hb,hc]
  ring

theorem IntegerValue.vary (h : IntegerValue l p (g l)) (hl : 0 < l) {t : ℝ}
    (ht : 0 ≤ p k + t) :
    0 ≤ t * (sitePotential l p k - 2*g l + (1/2-g l)*t) := by
  let s := insert k (h.finite hl).toFinset
  have hk : k ∈ s := mem_insert_self _ _
  have hs (i : ℤ) (hi : i ∉ s) : p i = 0 := by
    by_contra he
    exact hi (mem_insert_of_mem ((h.finite hl).mem_toFinset.mpr he))
  have he : ∑ i ∈ s, varyAtom p k t i = 1+t := by
    have hv : ∑ i ∈ s, p i = 1 := (hasSum_sum_of_ne_finset_zero hs).unique h.mass
    simp [varyAtom,sum_add_distrib,hv,hk]
  have hv : ∑ z ∈ s ×ˢ s, integerTerm l p z = g l := by
    apply HasSum.unique _ h.value
    apply hasSum_sum_of_ne_finset_zero
    intro z hz
    by_cases hx : z.1 ∈ s
    · have hy := fun hy => hz (mem_product.mpr ⟨hx,hy⟩)
      simp [integerTerm,hs _ hy]
    simp [integerTerm,hs _ hx]
  have hp (i : ℤ) : 0 ≤ varyAtom p k t i := by
    by_cases h' : i = k
    · subst i
      simpa [varyAtom] using ht
    simpa [varyAtom,h'] using h.nonneg i
  have hu := integerTerm_finite hl hp s
  rw [he,varyAtom_sum hs hk,hv] at hu
  linarith

theorem IntegerValue.potential (h : IntegerValue l p (g l)) (hl : 0 < l) (k : ℤ) :
    2*g l ≤ sitePotential l p k ∧ (0 < p k → sitePotential l p k = 2*g l) := by
  have ht : Tendsto (fun t : ℝ => sitePotential l p k - 2*g l + (1/2-g l)*t)
      (𝓝 0) (𝓝 (sitePotential l p k - 2*g l)) := by
    simpa using (show Continuous (fun t : ℝ => sitePotential l p k - 2*g l + (1/2-g l)*t)
      by fun_prop).tendsto 0
  have hv : 0 ≤ sitePotential l p k - 2*g l := by
    apply ge_of_tendsto (ht.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact nonneg_of_mul_nonneg_right (h.vary hl (add_nonneg (h.nonneg _) (le_of_lt ht))) ht
  refine ⟨sub_nonneg.mp hv,?_⟩
  intro hk
  apply sub_eq_zero.mp
  apply le_antisymm _ hv
  apply le_of_tendsto (ht.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] (0:ℝ)) _)
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (neg_lt_zero.mpr hk)).filter_mono
    nhdsWithin_le_nhds] with t ht h'
  exact nonpos_of_mul_nonneg_right (h.vary hl (show 0 ≤ p k + t by linarith)) ht

theorem IntegerValue.potential_growth (h : IntegerValue l p (g l)) (hl : 0 < l) :
    ∃ C : ℝ, ∀ k : ℤ, l * |(k:ℝ)| - C ≤ sitePotential l p k := by
  let s := (h.finite hl).toFinset
  have hs (i : ℤ) (hi : i ∉ s) : p i = 0 := by
    by_contra he
    exact hi ((h.finite hl).mem_toFinset.mpr he)
  have hm : ∑ i ∈ s, p i = 1 := (hasSum_sum_of_ne_finset_zero hs).unique h.mass
  refine ⟨l * ∑ j ∈ s, |(j:ℝ)| * p j,fun k => ?_⟩
  have he : (∑' j : ℤ, |(k:ℝ)-j| * p j) = ∑ j ∈ s, |(k:ℝ)-j| * p j :=
    tsum_eq_sum fun j hj => by rw [hs _ hj,mul_zero]
  rw [sitePotential,he,← mul_sub]
  apply le_add_of_nonneg_of_le (h.nonneg k)
  apply mul_le_mul_of_nonneg_left _ hl.le
  rw [show |(k:ℝ)| = ∑ j ∈ s, |(k:ℝ)| * p j from by rw [← mul_sum,hm,mul_one],
    ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub _ _) (h.nonneg _)

end HeineShephard.Arithmetic.Shear
