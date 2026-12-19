module

public import HeineShephard.Arithmetic.General.Scale

/-! # The signed state substitution and the contraction constants -/

@[expose] public section
noncomputable section
open Matrix MixedVolume

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

def basis (e : Program s m) : Trans m := Matrix.of fun i j => if j = (pivot e) then (deficit e) i else (1 : Trans m) i j

def inverse (e : Program s m) : Trans m := Matrix.of fun i j =>
  if j = (pivot e) then (if i = (pivot e) then 1 else -(deficit e) i) / (deficit e) (pivot e)
  else (1 : Trans m) i j

theorem basis_mul (e : Program s m) (x : Row m) (j : State m) :
    (x ᵥ* (basis e)) j = if j = (pivot e) then x ⬝ᵥ (deficit e) else x j := by
  by_cases h : j = (pivot e)
  · simp [Matrix.vecMul, dotProduct, basis, h]
  · simpa only [Matrix.vecMul, dotProduct, basis, of_apply, ite_eq_right h] using
      congrFun (Matrix.vecMul_one x) j

theorem basis_inverse (e : Program s m) [Proper e] : (basis e) * (inverse e) = 1 := by
  ext i j
  by_cases hj : j = (pivot e)
  · subst j
    have hb : (basis e) i = (1 : Trans m) i + Pi.single (pivot e)
        ((deficit e) i - (1 : Trans m) i (pivot e)) := by
      funext k
      by_cases hk : k = (pivot e) <;> simp [basis, hk]
    change ((basis e) i ᵥ* (inverse e)) (pivot e) = _
    rw [hb, Matrix.add_vecMul, Matrix.single_vecMul, Pi.add_apply, Pi.smul_apply]
    have hunit : ((1 : Trans m) i ᵥ* (inverse e)) (pivot e) = (inverse e) i (pivot e) :=
      congrArg (fun M : Trans m => M i (pivot e)) (one_mul (inverse e))
    rw [hunit]
    by_cases hi : i = (pivot e)
    · subst i
      simp [inverse, Matrix.one_apply]
      field_simp [pivot_ne e]
      ring
    · simp [inverse, Matrix.one_apply, hi]
      ring
  · have he : ∀ k, (inverse e) k j = (1 : Trans m) k j := fun k => by simp [inverse, hj]
    rw [Matrix.mul_apply]
    simp only [he, ← Matrix.mul_apply, Matrix.mul_one]
    simp [basis, hj]

def rawStep (e : Program s m) (a : Letter s) : Trans m :=
  (inverse e) * transition e a * (basis e)

/-- The second sum keeps the corrected initial probabilities strictly
positive whenever the original probabilities are positive. Division is
total on raw codes, including codes whose initial row contains zero. -/
def total (e : Program s m) : ℚ :=
  (∑ a, ∑ i, ∑ j, |rawStep e a i j|) + ∑ j, |1 / initial e j|

theorem inv_le_total (e : Program s m) (i : State m) : |1 / initial e i| ≤ total e := by
  apply le_trans _ (le_add_of_nonneg_left (Finset.sum_nonneg (s := Finset.univ)
    (f := fun a => ∑ i, ∑ j, |rawStep e a i j|) fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
  exact Finset.single_le_sum (f := fun j => |1 / initial e j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)

theorem le_total (e : Program s m) (a : Letter s) (i j : State m) :
    |rawStep e a i j| ≤ total e := by
  unfold total
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  exact (Finset.single_le_sum (f := fun u => |rawStep e a i u|)
    (fun u _ => abs_nonneg _) (Finset.mem_univ j)).trans
    ((Finset.single_le_sum (f := fun v => ∑ u, |rawStep e a v u|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun b => ∑ v, ∑ u, |rawStep e b v u|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
        (Finset.mem_univ a)))

theorem total_nonneg (e : Program s m) : 0 ≤ total e :=
  (abs_nonneg _).trans (le_total e 0 0 0)


def epsilon (e : Program s m) : ℚ := delta s m / (1 + total e)
def rho (e : Program s m) : ℚ := qQ s * epsilon e

def coeff (e : Program s m) (a : Letter s) (j i : State m) : ℚ :=
  epsilon e * rawStep e a i j

theorem epsilon_pos (e : Program s m) : 0 < epsilon e :=
  div_pos (delta_pos _ _) (add_pos_of_pos_of_nonneg zero_lt_one (total_nonneg e))

theorem epsilon_le (e : Program s m) : epsilon e ≤ delta s m :=
  div_le_self (delta_pos _ _).le (le_add_of_nonneg_right (total_nonneg e))

theorem rho_pos (e : Program s m) : 0 < rho e := mul_pos (qQ_pos s) (epsilon_pos e)

theorem rho_contract (e : Program s m) : r s * (rho e : ℝ) < 1 := by
  rw [rho,Rat.cast_mul,qQ_cast,← mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (epsilon_le e))
    (mul_pos (r_pos s) (q_pos s)).le) (rate_lt _ _)

theorem coeff_bound (e : Program s m) (a : Letter s) (j i : State m) :
    |coeff e a j i| ≤ delta s m := by
  rw [coeff, abs_mul, abs_of_pos (epsilon_pos _), epsilon, div_mul_eq_mul_div,
    div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (total_nonneg e))]
  exact mul_le_mul_of_nonneg_left ((le_total _ _ _ _).trans
    (le_add_of_nonneg_left zero_le_one)) (delta_pos _ _).le

theorem coeff_real_bound (e : Program s m) (a : Letter s) (j i : State m) :
    |(coeff e a j i : ℝ)| ≤ (delta s m : ℝ) := by
  exact_mod_cast coeff_bound e a j i

def start (e : Program s m) : Row m := initial e ᵥ* basis e

/-- The correction removes the single representation of the seed direction
by the one-letter word consisting of digit 2. -/
def source (e : Program s m) (j : State m) : ℚ :=
  start e j - qQ s * ∑ i, coeff e 1 j i * start e i

open MixedVolume.RationalPrimrec

theorem basis_primrec (i j : State m) :
    RationalPrimrec (fun e : Program s m => basis e i j) :=
  Six.rational_ite (Primrec.eq.comp (Primrec.const j) pivot_primrec)
    (deficit_primrec i) (const _)

theorem inverse_primrec (i j : State m) :
    RationalPrimrec (fun e : Program s m => inverse e i j) :=
  Six.rational_ite (Primrec.eq.comp (Primrec.const j) pivot_primrec)
    ((Six.rational_ite (Primrec.eq.comp (Primrec.const i) pivot_primrec)
      (const 1) (deficit_primrec i).neg).div (deficit_at pivot_primrec)) (const _)

theorem rawStep_primrec (a : Letter s) (i j : State m) :
    RationalPrimrec (fun e : Program s m => rawStep e a i j) := by
  apply matrix_mul (M := fun e => inverse e * transition e a) (N := basis)
    _ basis_primrec i j
  exact matrix_mul (M := inverse) (N := fun e => transition e a)
    inverse_primrec (transition_primrec a)

theorem total_primrec : RationalPrimrec (total (s := s) (m := m)) :=
  (finite_sum fun a => finite_sum fun i => finite_sum fun j =>
    (rawStep_primrec a i j).abs).add
      (finite_sum fun j => ((const 1).div (initial_primrec j)).abs)

theorem epsilon_primrec : RationalPrimrec (epsilon (s := s) (m := m)) :=
  (const _).div ((const 1).add total_primrec)

theorem coeff_primrec (a : Letter s) (j i : State m) :
    RationalPrimrec (fun e : Program s m => coeff e a j i) :=
  epsilon_primrec.mul (rawStep_primrec a i j)

theorem start_primrec (i : State m) :
    RationalPrimrec (fun e : Program s m => start e i) :=
  finite_sum fun j => (initial_primrec j).mul (basis_primrec j i)

theorem source_primrec (j : State m) :
    RationalPrimrec (fun e : Program s m => source e j) :=
  (start_primrec j).sub ((const _).mul (finite_sum fun i =>
    (coeff_primrec 1 j i).mul (start_primrec i)))

end HeineShephard.Arithmetic.General
