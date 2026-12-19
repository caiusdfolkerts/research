module

public import HeineShephard.Arithmetic.SixSource

/-!
# Virtual states and their small rational recurrence

One column of a change of basis is the signed deficit. The other five
columns retain ordinary probability weights. The common contraction
constant is chosen after the change of basis, so no conditioning
assumption on the latter is necessary.
-/

@[expose] public section
noncomputable section
open Matrix MixedVolume MatrixMortality
open scoped BigOperators

namespace HeineShephard.Arithmetic.Six

abbrev State := Fin 6

def pivot : State := Classical.choose deficit_nonzero

theorem pivot_ne : deficit pivot ≠ 0 := Classical.choose_spec deficit_nonzero

def basis : Trans := Matrix.of fun i j => if j = pivot then deficit i else (1 : Trans) i j

def inverse : Trans := Matrix.of fun i j =>
  if j = pivot then (if i = pivot then 1 else -deficit i) / deficit pivot
  else (1 : Trans) i j

theorem basis_mul (x : Row) (j : State) :
    (x ᵥ* basis) j = if j = pivot then x ⬝ᵥ deficit else x j := by
  by_cases h : j = pivot
  · simp [Matrix.vecMul, dotProduct, basis, h]
  · simpa only [Matrix.vecMul, dotProduct, basis, of_apply, ite_eq_right h] using
      congrFun (Matrix.vecMul_one x) j

theorem basis_inverse : basis * inverse = 1 := by
  ext i j
  by_cases hj : j = pivot
  · subst j
    have hb : basis i = (1 : Trans) i + Pi.single pivot
        (deficit i - (1 : Trans) i pivot) := by
      funext k
      by_cases hk : k = pivot <;> simp [basis, hk]
    change (basis i ᵥ* inverse) pivot = _
    rw [hb, Matrix.add_vecMul, Matrix.single_vecMul, Pi.add_apply, Pi.smul_apply]
    have hunit : ((1 : Trans) i ᵥ* inverse) pivot = inverse i pivot :=
      congrArg (fun M : Trans => M i pivot) (one_mul inverse)
    rw [hunit]
    by_cases hi : i = pivot
    · subst i
      simp [inverse, Matrix.one_apply]
      field_simp [pivot_ne]
      ring
    · simp [inverse, Matrix.one_apply, hi]
      ring
  · have he : ∀ k, inverse k j = (1 : Trans) k j := fun k => by simp [inverse, hj]
    rw [Matrix.mul_apply]
    simp only [he, ← Matrix.mul_apply, Matrix.mul_one]
    simp [basis, hj]

def rawStep (e : Program) (a : Letter) : Trans :=
  inverse * transition e a * basis

def total (e : Program) : ℚ :=
  ∑ a, ∑ i, ∑ j, |rawStep e a i j|

theorem le_total (e : Program) (a : Letter) (i j : State) :
    |rawStep e a i j| ≤ total e := by
  exact (Finset.single_le_sum (f := fun u => |rawStep e a i u|)
    (fun u _ => abs_nonneg _) (Finset.mem_univ j)).trans
    ((Finset.single_le_sum (f := fun v => ∑ u, |rawStep e a v u|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun b => ∑ v, ∑ u, |rawStep e b v u|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
        (Finset.mem_univ a)))

theorem total_nonneg (e : Program) : 0 ≤ total e :=
  (abs_nonneg _).trans (le_total e 0 0 0)

def epsilon (e : Program) : ℚ := 1 / (10000 * (1 + total e))

def rho (e : Program) : ℚ := 5 * epsilon e

def coeff (e : Program) (a : Letter) (j i : State) : ℚ :=
  epsilon e * rawStep e a i j

theorem epsilon_pos (e : Program) : 0 < epsilon e := by
  have ht := total_nonneg e
  unfold epsilon
  positivity

theorem epsilon_le (e : Program) : epsilon e ≤ 1/10000 := by
  unfold epsilon
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [total_nonneg e]

theorem rho_pos (e : Program) : 0 < rho e := mul_pos (by norm_num) (epsilon_pos e)

theorem rho_le (e : Program) : rho e ≤ 1/2000 := by
  unfold rho
  linarith [epsilon_le e]

theorem coeff_bound (e : Program) (a : Letter) (j i : State) :
    |coeff e a j i| ≤ 1/10000 := by
  have ht := total_nonneg e
  rw [coeff, abs_mul, abs_of_pos (epsilon_pos _), epsilon, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith [le_total e a i j]

def start : Row := initial ᵥ* basis

/-- The correction removes the single representation of the seed direction
by the one-letter word consisting of digit 2. -/
def source (e : Program) (j : State) : ℚ :=
  start j - 5 * ∑ i, coeff e 1 j i * start i

open MixedVolume.RationalPrimrec in
theorem rawStep_primrec (a : Letter) (i j : State) :
    RationalPrimrec (fun e => rawStep e a i j) := by
  apply matrix_mul (M := fun e => inverse * transition e a) (N := fun _ => basis)
    _ (fun _ _ => const _) i j
  exact matrix_mul (M := fun _ => inverse) (N := fun e => transition e a)
    (fun _ _ => const _) (transition_primrec a)

open MixedVolume.RationalPrimrec in
theorem total_primrec : RationalPrimrec total :=
  finite_sum fun a => finite_sum fun i => finite_sum fun j =>
    (rawStep_primrec a i j).abs

open MixedVolume.RationalPrimrec in
theorem epsilon_primrec : RationalPrimrec epsilon :=
  (const 1).div ((const 10000).mul ((const 1).add total_primrec))

theorem coeff_primrec (a : Letter) (j i : State) :
    RationalPrimrec (fun e => coeff e a j i) := epsilon_primrec.mul (rawStep_primrec a i j)

open MixedVolume.RationalPrimrec in
theorem source_primrec (j : State) : RationalPrimrec (fun e => source e j) :=
  (const _).sub ((const _).mul (finite_sum fun i => (coeff_primrec 1 j i).mul (const _)))

end HeineShephard.Arithmetic.Six
