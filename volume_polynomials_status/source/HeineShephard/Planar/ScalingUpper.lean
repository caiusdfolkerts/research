module

public import HeineShephard.Planar.MatrixPairs

/-! Uniform upper bound for the two-energy scaling limit (5.7). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real Scaling Spectral

variable {a b e f L δ C : ℝ} {N : ℕ}

theorem pair_total (x y : Fin 2 → Fin 2 → ℝ) (r w v : ℝ)
    (hx : ∑ i, ∑ j, x i j = 1) (hy : ∑ i, ∑ j, y i j = 1) :
    (∑ i, ∑ j, ∑ k, ∑ l, r * (w * x k i * y l j / 4 + v)) = r * (w / 4 + 16*v) := by
  calc
    _ = r * (w * (∑ i, ∑ j, x i j) * (∑ i, ∑ j, y i j) / 4 + 16*v) := by
      simp only [Fin.sum_univ_two]
      ring
    _ = _ := by rw [hx,hy,mul_one,mul_one]

theorem normalized_total (ρ : Slope) (h : I ρ = e) (he : 0 < e) :
    ∑ i, ∑ j, scalar (ρ i j) / e = 1 := by
  simp only [← Finset.sum_div]
  change I ρ / e = 1
  rw [h,div_self he.ne']

theorem J_uniform (he : 0 < e) (hf : 0 < f) (he' : e ≤ 2) (hf' : f ≤ 2)
    (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hd : δ ∈ Icc 0 1) (ht : AllTails a e L δ N) (hs : AllTails b f L δ N)
    (hC : 1 ≤ C) (hc : a ≤ C) (hc' : b ≤ C) (hΛ : Λ a b ≤ C) (hN : 2 < (N:ℝ)*δ) :
    J e f / (e*f*L) ≤ Λ a b / 4 + 16*((11*C+5)*δ) := by
  obtain ⟨ρ,σ,h,g,hu,hv,hz⟩ := J_attained ⟨he.le,he'⟩ ⟨hf.le,hf'⟩
  let := h.finite
  let := g.finite
  rw [← hz,div_le_iff₀ (by positivity),mul_comm _ (e*f*L),
    ← pair_total _ _ _ _ _ (normalized_total ρ hu he) (normalized_total σ hv hf)]
  refine (interaction_pairs h g).trans ?_
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
  exact scalar_uniform (h.allowed k i) (g.allowed l j) ((scalar_le_I ρ k i).trans_eq hu)
    ((scalar_le_I σ l j).trans_eq hv) he hf hL ha hb hd ht hs hC hc hc' hΛ hN

theorem exp_energy_range (ha : 0 < a) (hL : 0 < L) : exp (-a*L) ∈ Ioo 0 2 := by
  have hn : -a*L < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hL
  exact ⟨exp_pos _,(exp_lt_one_iff.mpr hn).trans (by norm_num)⟩

/-- Uniform limsup estimate. The index of the chosen smoothing scale may vary
with the two measures. Only its finite upper bound enters the tail estimate. -/
theorem scaling_upper (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop,
      J (exp (-a*L)) (exp (-b*L)) / (exp (-a*L)*exp (-b*L)*L) ≤ Λ a b / 4 + ε := by
  have hp := Λ_pos ha hb
  let r := 1 + ε / Λ a b
  have hr : 1 < r := lt_add_of_pos_right 1 (div_pos hε hp)
  have hr' := zero_lt_one.trans hr
  have ha' : a < r*a := lt_mul_of_one_lt_left ha hr
  have hb' : b < r*b := lt_mul_of_one_lt_left hb hr
  have he : Λ (r*a) (r*b) = Λ a b + ε := by
    rw [Λ_hom ha hb hr']
    unfold r
    rw [add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  let C := 1 + r*a + r*b + Λ a b + ε
  have hC : 1 ≤ C := by unfold C; linarith
  have hc : r*a ≤ C := by unfold C; linarith
  have hc' : r*b ≤ C := by unfold C; linarith
  have hΛ : Λ (r*a) (r*b) ≤ C := by rw [he]; unfold C; linarith
  have hd' : 0 < 32*(11*C+5) := by linarith
  let δ := min 1 (ε / (32*(11*C+5)))
  have hd : 0 < δ := lt_min zero_lt_one (div_pos hε hd')
  have ht : 16*((11*C+5)*δ) ≤ ε / 2 := by
    have hδ : δ ≤ ε / (32*(11*C+5)) := min_le_right _ _
    linarith only [(le_div_iff₀ hd').mp hδ]
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / δ)
  filter_upwards [eventually_gt_atTop 0,
    allTails_eventually ha ha' hd N, allTails_eventually hb hb' hd N] with L hL hu hv
  have hu' := exp_energy_range ha hL
  have hv' := exp_energy_range hb hL
  refine (J_uniform hu'.1 hv'.1 hu'.2.le hv'.2.le hL (ha.trans ha') (hb.trans hb')
    ⟨hd.le,min_le_left _ _⟩ hu hv hC hc hc' hΛ ((div_lt_iff₀ hd).mp hN)).trans ?_
  linarith only [he,ht,hε]

end HeineShephard.Interaction
