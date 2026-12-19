module

public import HeineShephard.Planar.ShiftMass

/-! The matrix mass bound of Proposition 5.4, in dual form with arbitrary weights. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real

def squares (p : Fin 2 → ℝ) := ∑ i, p i ^ 2

theorem squares_nonneg (p : Fin 2 → ℝ) : 0 ≤ squares p := Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {ρ : Slope} {L : ℝ} (p q : Fin 2 → ℝ)

theorem Admissible.moment_sum (h : Admissible 1 1 ρ) :
    (∑ i, ∑ j, (p i ^ 2 * xMass (ρ i j) + q j ^ 2 * yMass (ρ i j))) ≤
      squares p + squares q := by
  simp only [Finset.sum_add_distrib]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (h.row_bound zero_le_one i)
  · rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (h.col_bound zero_le_one j)

theorem outerCS (a : Fin 2 → Fin 2 → ℝ) :
    (∑ i, ∑ j, p i * q j * a i j) ^ 2 ≤
      squares p * squares q * ∑ i, ∑ j, a i j ^ 2 := by
  have he : squares p * squares q = ∑ i, ∑ j, (p i*q j)^2 := by
    simp only [squares,Finset.sum_mul,Finset.mul_sum,mul_pow]
    rw [Finset.sum_comm]
  rw [he]
  simp only [← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _
    (fun z : Fin 2 × Fin 2 => p z.1 * q z.2) (fun z => a z.1 z.2)

theorem energy_weighted [∀ i j, IsFiniteMeasure (ρ i j)]
    (hL : 0 < L) (he : I ρ = eBox L) :
    2 * ‖cornerMean (μBox L)‖ * (∑ i, ∑ j, p i*q j*‖cornerMean (ρ i j)‖) ≤
      eBox L * (squares p + squares q) := by
  have ho := outerCS p q fun i j => ‖cornerMean (ρ i j)‖
  rw [I_eq,slopeSecondMoment_eq_entry_energies] at he
  rw [he] at ho
  have he₀ : 0 ≤ eBox L := (box_norm hL) ▸ sq_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg he₀ (add_nonneg (squares_nonneg p) (squares_nonneg q)))
  rw [mul_pow,mul_pow,box_norm hL]
  refine (mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ (2:ℝ)^2 * eBox L)).trans ?_
  nlinarith only [mul_nonneg (sq_nonneg (eBox L)) (sq_nonneg (squares p-squares q))]

theorem dual_mass_bound (hL : 0 < L) (h : Admissible 1 1 ρ) (he : I ρ = eBox L)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    2 * (∑ i, ∑ j, p i*q j*(ρ i j).real univ) ≤ M L * (squares p + squares q) := by
  let := h.finite
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      scalar_weighted (ρ i j) hL (h.xInt i j) (h.yInt i j) (hp i) (hq j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at ha
  have hg := mul_le_mul_of_nonneg_left (energy_weighted p q hL he) (sh_pos hL).le
  have ht := mul_le_mul_of_nonneg_left (h.moment_sum p q) (exp_pos (-L/2)).le
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at ht
  rw [← M_eq hL]
  linarith only [ha,hg,ht]

end HeineShephard.Interaction
