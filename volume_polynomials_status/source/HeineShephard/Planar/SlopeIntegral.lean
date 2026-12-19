module

public import HeineShephard.Planar.MixedArea

/-! # Cumulative horizontal lengths and their integrals

The sign of the slope on the leftward chain is reversed when passing from
the internal track coordinates to the ordinary slope in the statement of
Lemma 3.3. All the integrals below are Lebesgue integrals over the full line.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
namespace HeineShephard.Planar

variable {n l s t : ℕ} {m : Vec n} {B : Mat n}

/-- A real integral, recording its integrability as well as its value. -/
def HasIntegral (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Integrable f ∧ (∫ x, f x) = a

namespace HasIntegral

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem add (hf : HasIntegral f a) (hg : HasIntegral g b) :
    HasIntegral (fun u => f u + g u) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem sub (hf : HasIntegral f a) (hg : HasIntegral g b) :
    HasIntegral (fun u => f u - g u) (a - b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem mul (hf : HasIntegral f a) (x y : ℝ) :
    HasIntegral (fun u => x * f u * y) (x * a * y) :=
  ⟨(hf.1.const_mul x).mul_const y, by rw [integral_mul_const, integral_const_mul, hf.2]⟩

theorem sum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ} {c : ι → ℝ}
    (h : ∀ i, HasIntegral (F i) (c i)) :
    HasIntegral (fun u => ∑ i, F i u) (∑ i, c i) := by
  have hi : ∀ i ∈ univ, Integrable (F i) := fun i _ => (h i).1
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans
    (sum_congr rfl fun i _ => (h i).2)⟩

theorem interval (a b c : ℝ) :
    HasIntegral ((Set.Ico a b).indicator fun _ => c) (max (b-a) 0 * c) := by
  constructor
  · rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp)
  · rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico, smul_eq_mul]

theorem jump (r a : ℝ) :
    HasIntegral (fun u => (if r ≤ u then a else 0) - (if 0 ≤ u then a else 0)) (-(a*r)) := by
  convert (interval r 0 a).sub (interval 0 r a) using 1
  · funext u
    by_cases hr : r ≤ u <;> by_cases hu : 0 ≤ u <;>
      simp [Set.indicator, hr, hu, not_lt.mpr, lt_of_not_ge]
  · rcases le_total 0 r with hr | hr
    · rw [max_eq_right (sub_nonpos.mpr hr), sub_zero, max_eq_left hr]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hr), sub_zero, max_eq_right hr]
      ring

theorem cross (r s a b : ℝ) :
    HasIntegral (fun u => (if r ≤ u then a else 0) * (b - if s ≤ u then b else 0) +
      (a - if r ≤ u then a else 0) * (if s ≤ u then b else 0)) (a*b*|r-s|) := by
  convert (interval r s (a*b)).add (interval s r (a*b)) using 1
  · funext u
    by_cases hr : r ≤ u <;> by_cases hs : s ≤ u <;>
      simp [Set.indicator, hr, hs, ← not_le]
  · rcases le_total r s with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]
      ring

end HasIntegral

/-- Horizontal lengths of edges whose ordinary slopes are at most `u`.
Use σ = 1 on the lower and σ = -1 on the upper chain. -/
def Track.profile (T : Track m l) (σ u : ℝ) (i : Fin n) : ℝ :=
  ∑ k, if σ * T.r k ≤ u then T.a k i else 0

theorem Track.meanIntegral (T : Track m l) (σ : ℝ) (i : Fin n) :
    HasIntegral (fun u => T.profile σ u i - if 0 ≤ u then m i else 0) (-(σ*T.rise i)) := by
  convert HasIntegral.sum (fun k => HasIntegral.jump (σ*T.r k) (T.a k i)) using 1
  · funext u
    rw [sum_sub_distrib]
    by_cases h : 0 ≤ u <;> simp [profile, h, T.total]
  · rw [sum_neg_distrib, rise, mul_sum]
    exact congrArg Neg.neg (sum_congr rfl fun _ _ => by ring)

theorem Track.pairIntegral (T : Track m l) {σ : ℝ} (hσ : |σ| = 1) (i j : Fin n) :
    HasIntegral (fun u => H m (T.profile σ u) i j) (T.distanceSum i j) := by
  convert HasIntegral.sum (fun a => HasIntegral.sum fun b =>
    HasIntegral.cross (σ*T.r a) (σ*T.r b) (T.a a i) (T.a b j)) using 1
  · funext u
    unfold H profile
    rw [← T.total i, ← T.total j, ← sum_sub_distrib, ← sum_sub_distrib,
      mul_comm (∑ b, if σ * T.r b ≤ u then T.a b j else 0), sum_mul, sum_mul,
      ← sum_add_distrib]
    simp only [mul_sum, sum_add_distrib]
  · simp only [distanceSum, ← mul_sub, abs_mul, hσ, one_mul]

/-- The quadratic expression Hₘ(z)(x) in (3.4). -/
def cutValue (m z x : Vec n) : ℝ := (∑ i, x i*z i) * ((∑ i, x i*m i) - ∑ i, x i*z i)

theorem cutValue_eq (m z x : Vec n) :
    2 * cutValue m z x = ∑ i, ∑ j, x i * H m z i j * x j := by
  unfold cutValue H
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  let F := fun i j => x i * z i * (x j * (m j-z j))
  have he (i j : Fin n) :
      x i * (z i * (m j - z j) + z j * (m i - z i)) * x j = F i j + F j i := by
    unfold F
    ring
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun i j => F j i)]
  unfold F
  simp_rw [← mul_sum, ← sum_mul]
  ring

theorem Boundary.integrals (P : Boundary B s t) (x : Vec n) :
    (∀ i, HasIntegral (fun u => P.lo.profile 1 u i - P.hi.profile (-1) u i) 0) ∧
    HasIntegral (fun u => cutValue P.m (P.lo.profile 1 u) x +
      cutValue P.m (P.hi.profile (-1) u) x) (2 * quad B x) := by
  constructor
  · intro i
    convert (P.lo.meanIntegral 1 i).sub (P.hi.meanIntegral (-1) i) using 1
    · funext u
      ring
    · linarith [P.closed i]
  have pair (i j : Fin n) : HasIntegral (fun u => H P.m (P.lo.profile 1 u) i j +
      H P.m (P.hi.profile (-1) u) i j) (4 * B i j) := by
    rw [P.dist]
    exact (P.lo.pairIntegral (by simp) i j).add (P.hi.pairIntegral (by simp) i j)
  convert (HasIntegral.sum fun i =>
    HasIntegral.sum fun j => (pair i j).mul (x i) (x j)).mul (1/2) 1 using 1
  · funext u
    simp only [mul_add, add_mul, sum_add_distrib, ← cutValue_eq]
    ring
  · unfold quad
    simp_rw [mul_one, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

open VolumePolynomials.PlanarEdges

/-- Lemma 3.3 for a polygonal tuple with its actual edge representations.
This also covers degenerate polygons and repeated or zero edge lengths. -/
theorem cumulative_lengths (K : Tuple n) (L : Track m s) (U : Track m t)
    (h : ∀ i, Represents (K i) (edgeFamily L U i)) (x : Vec n) :
    (∀ i, HasIntegral (fun u => L.profile 1 u i - U.profile (-1) u i) 0) ∧
    HasIntegral (fun u => cutValue m (L.profile 1 u) x + cutValue m (U.profile (-1) u) x)
      (2 * quad (mixedMatrix K) x) := by
  rw [represented_matrix h]
  exact (boundary_of_tracks L U fun i => (h i).balance).integrals x

end HeineShephard.Planar
