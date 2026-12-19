module

public import HeineShephard.Certificates.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

/-!
# The rational quadratic module is Archimedean

A ball generator first bounds the squares of the indeterminates. Square
bounds are preserved by addition and multiplication, hence give order
bounds for every polynomial. Nonnegative rational multiples need no
extension of the coefficient field.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Certificates

open MvPolynomial

variable {ι J : Type} [Fintype J]
variable {g : J → MvPolynomial ι ℚ} {p q : MvPolynomial ι ℚ}

theorem sumSq_C {r : ℚ} (hr : 0 ≤ r) : IsSumSq (C r : MvPolynomial ι ℚ) := by
  have he : r = (r.num.toNat * (r.den : ℚ)) * ((r.den : ℚ)⁻¹ * (r.den : ℚ)⁻¹) := by
    have hn : (r.num.toNat : ℚ) = r.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
    have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    rw [hn]
    calc
      r = (r.num : ℚ) / r.den := r.num_div_den.symm
      _ = _ := by field_simp
  rw [he, map_mul, map_mul, map_mul, map_natCast, map_natCast]
  exact ((IsSumSq.natCast _).mul (.natCast _)).mul (.mul_self _)

namespace Represented

theorem of_sumSq (hp : IsSumSq p) : Represented g p :=
  ⟨p, fun _ => 0, hp, fun _ => .zero, by simp⟩

theorem one : Represented g 1 := of_sumSq .one

theorem zero : Represented g 0 := of_sumSq .zero

theorem constant {c : ℚ} (hc : 0 ≤ c) : Represented g (C c) :=
  of_sumSq (sumSq_C hc)

theorem square (a : MvPolynomial ι ℚ) : Represented g (a ^ 2) := by
  rw [sq]
  exact of_sumSq (.mul_self _)

theorem generator (j : J) : Represented g (g j) := by
  classical
  refine ⟨0, fun k => if k = j then 1 else 0, .zero, fun k => ?_, ?_⟩
  · by_cases hk : k = j <;> simp [hk]
  · simp

theorem add (hp : Represented g p) (hq : Represented g q) : Represented g (p + q) := by
  obtain ⟨a, s, ha, hs, rfl⟩ := hp
  obtain ⟨b, t, hb, ht, rfl⟩ := hq
  refine ⟨a + b, fun j => s j + t j, ha.add hb, fun j => (hs j).add (ht j), ?_⟩
  simp only [add_mul, Finset.sum_add_distrib]
  ac_rfl

theorem mul_sumSq (hp : Represented g p) (hq : IsSumSq q) : Represented g (q * p) := by
  obtain ⟨a, s, ha, hs, rfl⟩ := hp
  refine ⟨q * a, fun j => q * s j, hq.mul ha, fun j => hq.mul (hs j), ?_⟩
  simp only [mul_add, Finset.mul_sum, mul_assoc]

theorem scale (hp : Represented g p) {c : ℚ} (hc : 0 ≤ c) : Represented g (C c * p) :=
  hp.mul_sumSq (sumSq_C hc)

theorem mul_sq (hp : Represented g p) (a : MvPolynomial ι ℚ) :
    Represented g (a ^ 2 * p) := by
  rw [sq]
  exact hp.mul_sumSq (.mul_self _)

end Represented

/-- This is the redundant inequality added immediately before (4.9). -/
def HasBall [Fintype ι] (g : J → MvPolynomial ι ℚ) : Prop :=
  ∃ (j : J) (N : ℕ), g j = C (N : ℚ) - ∑ i, (X i) ^ 2

/-- A rational bound on a square, witnessed in the quadratic module. -/
def SquareBounded (g : J → MvPolynomial ι ℚ) (p : MvPolynomial ι ℚ) : Prop :=
  ∃ N : ℚ, 0 ≤ N ∧ Represented g (C N - p ^ 2)

theorem SquareBounded.add (hp : SquareBounded g p) (hq : SquareBounded g q) :
    SquareBounded g (p + q) := by
  obtain ⟨a, ha, h⟩ := hp
  obtain ⟨b, hb, k⟩ := hq
  refine ⟨2 * (a + b), by positivity, ?_⟩
  have ht := ((h.add k).scale (by decide : (0 : ℚ) ≤ 2)).add (.square (p - q))
  convert ht using 1
  rw [map_mul, map_add, map_ofNat]
  ring

theorem SquareBounded.mul (hp : SquareBounded g p) (hq : SquareBounded g q) :
    SquareBounded g (p * q) := by
  obtain ⟨a, ha, h⟩ := hp
  obtain ⟨b, hb, k⟩ := hq
  refine ⟨a * b, mul_nonneg ha hb, ?_⟩
  convert (h.scale hb).add (k.mul_sq p) using 1
  rw [map_mul]
  ring

variable [Fintype ι]

theorem HasBall.squareBounded (hg : HasBall g) (f : MvPolynomial ι ℚ) :
    SquareBounded g f := by
  have hx (i : ι) : SquareBounded g (X i) := by
    classical
    obtain ⟨j, N, he⟩ := hg
    refine ⟨N, by positivity, ?_⟩
    have hg' := (Represented.generator (g := g) j).add
      (Represented.of_sumSq (IsSumSq.sum_sq (Finset.univ.erase i) X))
    rw [he, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hg'
    convert hg' using 1
    ring
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c ^ 2, sq_nonneg _, ?_⟩
    rw [map_pow, sub_self]
    exact .zero
  | add _ _ ha hb => exact ha.add hb
  | mul_X _ i ha => exact ha.mul (hx i)

theorem HasBall.orderBound (hg : HasBall g) (f : MvPolynomial ι ℚ) :
    ∃ N : ℚ, 0 < N ∧ Represented g (C N - f) ∧ Represented g (C N + f) := by
  obtain ⟨a, ha, h⟩ := hg.squareBounded f
  have he : C ((a + 1) / 2) = (C ((2 : ℚ)⁻¹) : MvPolynomial ι ℚ) * (C a + 1) := by
    rw [div_eq_inv_mul, map_mul, map_add, map_one]
  have hhalf : (0 : ℚ) ≤ 2⁻¹ := by positivity
  have h2 : (C ((2 : ℚ)⁻¹) : MvPolynomial ι ℚ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ (by decide : (2 : ℚ) ≠ 0), map_one]
  refine ⟨(a + 1) / 2, by positivity, ?_, ?_⟩
  · convert (h.add (.square (1 - f))).scale hhalf using 1
    rw [he]
    linear_combination f * h2
  · convert (h.add (.square (1 + f))).scale hhalf using 1
    rw [he]
    linear_combination -f * h2

end HeineShephard.Certificates
