module

public import HeineShephard.Curvature.Directions
public import HeineShephard.Curvature.UniformMoments
public import TauCeti.Analysis.MvPolynomial.Sphere

/-!
# Spherical integration in ordinary monomial coordinates

The Dirichlet calculation gives a quotient of Gamma values. Cancellation
turns that quotient into the precise rational products in (4.4). Thus
`sphereMean` computes the normalized spherical integral, also when the
integrand is a determinant.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial MeasureTheory Metric ProbabilityTheory TauCeti.Probability
open scoped RealInnerProductSpace

variable {d : ℕ}

abbrev σ (d : ℕ) := uniformSphereMeasure (Euclid d)

private theorem gamma_ratio {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x / 2 + m) / Real.Gamma (x / 2) =
      (∏ l ∈ Finset.range m, (x + 2 * (l : ℝ))) / 2 ^ m := by
  induction m with
  | zero =>
    have h := (Real.Gamma_pos_of_pos (show 0 < x / 2 by positivity)).ne'
    simp [h]
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), mul_div_assoc,
      ih, Finset.prod_range_succ, pow_succ]
    ring

theorem integral_even (hd : 0 < d) (m : Fin d → ℕ) :
    (∫ u : Sphere d, (∏ i, u.val i ^ (2 * m i)) ∂σ d) =
      (∏ i, ∏ l ∈ Finset.range (m i), (2 * (l : ℝ) + 1)) /
        ∏ l ∈ Finset.range (∑ i, m i), ((d : ℝ) + 2 * l) := by
  rw [integral_prod_pow_even_uniformSphereMeasure, Fintype.card_fin, ← Nat.cast_sum,
    ← inv_div, gamma_ratio (by positivity)]
  simp_rw [gamma_ratio zero_lt_one, add_comm (1 : ℝ) (2 * _)]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, inv_div, div_mul_div_comm,
    mul_comm (2 ^ _), mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]

theorem integral_monomial (hd : 0 < d) (a : Fin d →₀ ℕ) :
    (∫ u : Sphere d, (∏ i, u.val i ^ a i) ∂σ d) = (sphereMonomial a : ℝ) := by
  unfold sphereMonomial
  split
  next ha =>
    have hm : ∀ i, 2 * (a i / 2) = a i := fun i => Nat.mul_div_cancel' (even_iff_two_dvd.mp (ha i))
    have he := integral_even hd fun i => a i / 2
    simp_rw [hm] at he
    push_cast
    exact he
  next ha =>
    push Not at ha
    obtain ⟨j, hj⟩ := ha
    rw [Rat.cast_zero]
    exact integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd ⟨j, hj⟩

theorem integral_sphere_eval (hd : 0 < d) (p : MvPolynomial (Fin d) ℝ) :
    (∫ u : Sphere d, eval u.val p ∂σ d) = sphereMean p := by
  have h (u : Sphere d) :
      eval u.val p = ∑ a ∈ p.support, p.coeff a * ∏ i, u.val i ^ a i := by
    conv_lhs => rw [p.as_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp_rw [h]
  rw [integral_finsetSum]
  · unfold sphereMean
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_const_mul, integral_monomial hd]
    rfl
  · exact fun a _ => (integrable_prod_pow_uniformSphereMeasure (⇑a)).const_mul _

theorem integral_sphere_eval_rat (hd : 0 < d) (p : MvPolynomial (Fin d) ℚ) :
    (∫ u : Sphere d, eval u.val (MvPolynomial.map (algebraMap ℚ ℝ) p) ∂σ d) =
      ((sphereMean p : ℚ) : ℝ) := by
  rw [integral_sphere_eval hd, ← map_sphereMean]
  rfl

theorem determinantIntegral_eq (hd : 0 < d) (p : MvPolynomial (Fin d) ℝ) :
    determinantIntegral p =
      ∫ u : Sphere d, eval u.val p *
        (curvatureAt p u.val + (eval u.val).mapMatrix (radial d ℝ)).det ∂σ d := by
  unfold determinantIntegral
  rw [← integral_sphere_eval hd]
  simp only [map_mul, RingHom.map_det, map_add, curvatureAt]

end HeineShephard.Curvature
