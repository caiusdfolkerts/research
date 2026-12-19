module

public import HeineShephard.Planar.ProfileLoss

/-! Hilbert–Schmidt comparison, followed by summation of the scalar estimates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real Scaling Spectral Matrix

variable {a b e f L δ C : ℝ} {N : ℕ}
variable {μ ν : Measure ℝ}

theorem scalar_uniform [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Allowed μ) (g : Allowed ν) (hu : scalar μ ≤ e) (hv : scalar ν ≤ f)
    (he : 0 < e) (hf : 0 < f) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hd : δ ∈ Icc 0 1) (ht : AllTails a e L δ N) (hs : AllTails b f L δ N)
    (hC : 1 ≤ C) (hc : a ≤ C) (hc' : b ≤ C) (hΛ : Λ a b ≤ C) (hN : 2 < (N:ℝ)*δ) :
    scalar (μ ∗ ν) ≤ e*f*L * (Λ a b * (scalar μ / e) * (scalar ν / f) / 4 + (11*C+5)*δ) := by
  obtain ⟨j,hj,hx,hy⟩ := common_scale μ ν he hf hu hv hN
  have h₁ := profile_conv_bound h g hu hv he hf hL ha hb hd (ht j hj) (hs j hj) hC hΛ
  have h₂ := loss_both h g hu hv he hf hL ha hb hd (ht j hj) (hs j hj) hC hc hc' hx hy
  rw [retained_zero,retained_zero] at h₂
  linarith only [h₁,h₂]

variable {ρ σ : Slope}

theorem Admissible.allowed (h : Admissible 1 1 ρ) (i j : Fin 2) : Allowed (ρ i j) :=
  ⟨h.xInt i j,h.yInt i j,
    (Finset.single_le_sum (f := fun j => xMass (ρ i j))
      (fun _ _ => xMass_nonneg _) (Finset.mem_univ j)).trans (h.row_bound zero_le_one i),
    (Finset.single_le_sum (f := fun i => yMass (ρ i j))
      (fun _ _ => yMass_nonneg _) (Finset.mem_univ i)).trans (h.col_bound zero_le_one j)⟩

theorem scalar_le_I (ρ : Slope) (i j : Fin 2) : scalar (ρ i j) ≤ I ρ :=
  (Finset.single_le_sum (f := fun j => scalar (ρ i j)) (fun _ _ => scalar_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, scalar (ρ i j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => scalar_nonneg _) (Finset.mem_univ i))

theorem trace_bound (ρ σ : Slope) [∀ i j, IsFiniteMeasure (ρ i j)]
    [∀ i j, IsFiniteMeasure (σ i j)] (ξ : ℝ) :
    matrixSecondTrace ((slopeFourierMatrix ρ ξ)ᴴ * slopeFourierMatrix σ ξ) ≤
      ∑ i, ∑ j, ∑ k, ∑ l, Complex.normSq (charFun (ρ k i ∗ σ l j) ξ) := by
  rw [matrixSecondTrace_eq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,slopeFourierMatrix,charFun_conv,
    map_mul,Complex.normSq_eq_norm_sq]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul,norm_star,← Finset.mul_sum,← Finset.sum_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _
    (fun k => ‖charFun (ρ k i) ξ‖) (fun k => ‖charFun (σ k j) ξ‖)

theorem interaction_pairs (h : Admissible 1 1 ρ) (g : Admissible 1 1 σ) :
    I (starConv ρ σ) ≤ ∑ i, ∑ j, ∑ k, ∑ l, scalar (ρ k i ∗ σ l j) := by
  let := h.finite
  let := g.finite
  have hi (i j k l : Fin 2) := integrable_spectral_normSq (ρ k i ∗ σ l j)
  have hk (i j k : Fin 2) := integrable_finsetSum Finset.univ (fun l _ => hi i j k l)
  have hj (i j : Fin 2) := integrable_finsetSum Finset.univ (fun k _ => hk i j k)
  have hh (i : Fin 2) := integrable_finsetSum Finset.univ (fun j _ => hj i j)
  rw [I_starConv,slopeInteractionMoment]
  refine (integral_mono (integrable_slopeInteractionTrace ρ σ ((admissible_unit _).mp h)
    ((admissible_unit _).mp g)) (integrable_finsetSum _ fun i _ => hh i)
    (trace_bound ρ σ)).trans_eq ?_
  rw [integral_finsetSum _ fun i _ => hh i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hj i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hk i j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi i j k l]
  simp only [scalar_spectral]

end HeineShephard.Interaction
