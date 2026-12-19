module

public import HeineShephard.Curvature.SphericalKernel
public import HeineShephard.Curvature.Averages

/-!
# The spectrum and cutoff in Lemma 4.1

Each coefficient of the finite expansion can be read by evaluating the
corresponding zonal harmonic at its pole. This proves the scalar action
and exact cutoff without assuming irreducibility, including for O(2).
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Metric Filter MvPolynomial
open scoped Topology RealInnerProductSpace

variable {d k l : ℕ}

def pole {d : ℕ} (hd : 0 < d) : Sphere d := axis ⟨0, hd⟩

def multiplier (d k l : ℕ) : ℝ :=
  if hd : 0 < d then average k (zonal l (pole hd)) (pole hd) / (harmonicDim d l : ℝ)
  else 0

theorem multiplier_eq (hd : 0 < d) (k l : ℕ) :
    multiplier d k l = average k (zonal l (pole hd)) (pole hd) / (harmonicDim d l : ℝ) := by
  rw [multiplier, dite_eq_left hd]

def projection (l : ℕ) (h : Sphere d → ℝ) (u : Sphere d) : ℝ :=
  ∫ v, zonal l u v * h v ∂σ d

def Expansion (d k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ h : Sphere d → ℝ, Continuous h → ∀ u : Sphere d,
    average k h u = ∑ i ∈ Finset.range (k + 1), c i * projection i h u

theorem exists_expansion (hd : 2 ≤ d) (k : ℕ) : ∃ c, Expansion d k c := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let j : Fin n := ⟨0, by omega⟩
  obtain ⟨b, hb⟩ := expand_inner_product hd (cosetPolynomial_degree j k)
  let c := fun i : ℕ => if hi : i < k + 1 then b ⟨i, hi⟩ else 0
  have hp (u v : Sphere (n + 1)) :
      (cosetPolynomial j k).eval ⟪u.val, v.val⟫ =
        ∑ i ∈ Finset.range (k + 1), c i * zonal i u v := by
    rw [hb, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp only [c, dite_eq_left i.isLt, Fin.eta]
  refine ⟨fun i => (mass (n + 1) k)⁻¹ * c i, ?_⟩
  intro h hc u
  rw [integral_average j k hc]
  simp_rw [hp, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
  simp only [projection, integral_const_mul, Finset.mul_sum]

theorem Expansion.multiplier_value {c : ℕ → ℝ} (e : Expansion d k c)
    (hd : 2 ≤ d) (l : ℕ) :
    multiplier d k l = if l ≤ k then c l else 0 := by
  have hd' : 0 < d := by omega
  rw [multiplier_eq hd', e _ (continuous_zonal l (pole hd'))]
  simp only [projection, integral_zonal_zonal, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_succ_iff]
  split
  · exact mul_div_cancel_right₀ _ (by exact_mod_cast (harmonicDim_pos hd l).ne')
  · exact zero_div _

theorem multiplier_cutoff (hd : 2 ≤ d) (h : k < l) : multiplier d k l = 0 := by
  obtain ⟨c, e⟩ := exists_expansion hd k
  rw [e.multiplier_value hd, ite_eq_right (not_le.mpr h)]

theorem average_expansion (hd : 2 ≤ d) (k : ℕ) : Expansion d k (multiplier d k) := by
  obtain ⟨c, e⟩ := exists_expansion hd k
  intro h hc u
  rw [e h hc u]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [e.multiplier_value hd, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem average_harmonic (hd : 2 ≤ d) (k : ℕ) (Y : HarmonicSpace d l) (u : Sphere d) :
    average k (Y : C(Sphere d, ℝ)) u = multiplier d k l * (Y : C(Sphere d, ℝ)) u := by
  rw [average_expansion hd k _ (Y : C(Sphere d, ℝ)).continuous]
  simp only [projection, integral_zonal_harmonic, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_succ_iff]
  split
  · rfl
  next h => rw [multiplier_cutoff hd (lt_of_not_ge h), zero_mul]

theorem tendsto_multiplier (hd : 2 ≤ d) (l : ℕ) :
    Tendsto (fun k => multiplier d k l) atTop (𝓝 1) := by
  have hd' : 0 < d := by omega
  let u := pole hd'
  obtain ⟨p, _, he⟩ := mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic l u).property
  have ht : Tendsto (fun k => average k (zonal l u) u) atTop (𝓝 (zonal l u u)) := by
    have hval : zonal l u = fun v : Sphere d => eval v.val p := by
      funext v
      rw [zonal, ← he, sphereEval_apply]
    rw [hval]
    exact tendsto_average_polynomial hd' p u
  have h : (harmonicDim d l : ℝ) ≠ 0 := by exact_mod_cast (harmonicDim_pos hd l).ne'
  rw [zonal_self] at ht
  simp_rw [multiplier_eq hd']
  simpa only [div_self h] using ht.div_const (harmonicDim d l : ℝ)

end HeineShephard.Curvature
