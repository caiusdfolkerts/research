module

public import HeineShephard.Operator.Lower

/-!
# Multiplier perturbations and first frequency

All positive real solutions of the principal dispersion relation lie
in the frequency window of the proof of Theorem 5.5, uniformly for
small real even perturbations.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open scoped Topology

namespace HeineShephard.Spectral

variable {L θ : ℝ} {h : H}

theorem small.transform_bounds (hh : small h) (d : H) (t : ℝ) :
    ‖hat (profile h) t * hat d.val t‖ ≤ 400 * ‖d‖ * deficit h t ∧
      ‖hat d.val t‖^2 ≤ 400 * ‖d‖^2 * deficit h t := by
  have hm : ‖hat (profile h) t‖ ≤ 2 := by
    have hu := cosine_profile_bound h (hh.trans (by norm_num)) t
    rw [(profile_window h).cosine_eq] at hu
    conv_lhs => rw [← Complex.conj_eq_iff_re.mp (hat_even_real (profile_even h) t)]
    simpa using hu
  have hn : ‖hat d.val t‖ ≤ 2 * ‖d‖ * weight t := by
    have hu := cosine_perturbation d t
    rw [(perturbation_window d).cosine_eq] at hu
    conv_lhs => rw [← Complex.conj_eq_iff_re.mp (hat_even_real d.even t)]
    simpa using hu
  have hb := hh.global_lower symbol_laws base_transform t
  constructor
  · rw [norm_mul]
    apply (mul_le_mul hm hn (norm_nonneg _) (by norm_num)).trans
    linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg d)]
  · apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    have hq := mul_le_of_le_one_right (weight_nonneg t) (weight_le_one t)
    have hu : weight t ^ 2 ≤ 100 * deficit h t := by linarith
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg ‖d‖)]

theorem small.frequency_bounds (hh : small h) (hL : long L) (hθ : 0 < θ)
    (he : symbol h θ = peak L h) :
    sqrt (4/5) * (2 / (2 + 5/L)) ≤ L * θ / π ∧ L * θ / π ≤ sqrt (5/4) := by
  have hp := hL.pos
  have hd : deficit h θ = firstLoss L h := by rw [deficit,he,peak,sub_sub_cancel]
  have hm : |θ| ≤ 1/4 := by
    by_contra! h
    have hu := hh.far base_transform h.le
    rw [hd] at hu
    linarith [(first_bounds symbol_laws base_transform hL hh).2,hL.gap_small]
  obtain ⟨hl,hu⟩ := hh.sharp_first hL
  rw [← hd] at hl hu
  have hlo : sqrt (4/5) * (2*π/(2*L+5)) ≤ θ := by
    apply le_of_sq_le_sq _ hθ.le
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    linarith [hh.upper symbol_laws base_transform θ]
  have hhi : θ ≤ sqrt (5/4) * (π/L) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    linarith [hh.near symbol_laws base_transform hm]
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hp.le) pi_pos.le)
    exact le_of_eq (by field_simp)
  · apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hp.le) pi_pos.le)
    exact le_of_eq (by field_simp)

theorem frequency_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ h : H, small h →
      (∃ θ : ℝ, 0 < θ ∧ symbol h θ = peak L h) ∧
      ∀ θ : ℝ, 0 < θ → symbol h θ = peak L h →
        sqrt (4/5) - ε ≤ L * θ / π ∧ L * θ / π ≤ sqrt (5/4) := by
  have ht : Tendsto (fun L : ℝ => 2 + 5/L) atTop (𝓝 (2+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hu := ((tendsto_const_nhds (x := (2:ℝ))).div ht (by norm_num)).const_mul (sqrt (4/5))
  rw [show (2:ℝ)/(2+0) = 1 by norm_num,mul_one] at hu
  filter_upwards [eventually_long,hu.eventually (lt_mem_nhds (sub_lt_self _ hε))] with L hL hl
  intro h hh
  obtain ⟨hlo,hhi⟩ := peak_bounds symbol_laws base_transform hL hh
  obtain ⟨θ,he,hθ,_⟩ := exists_frequency symbol_laws base_transform hL hh hlo hhi
  refine ⟨⟨θ,hθ,he.symm⟩,fun t ht he => ?_⟩
  obtain ⟨hx,hy⟩ := hh.frequency_bounds hL ht he
  exact ⟨hl.le.trans hx,hy⟩

end HeineShephard.Spectral
