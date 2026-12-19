module

public import HeineShephard.Scaling.Dilation

/-! # Continuity in both half-lengths at once -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace HeineShephard.Scaling

theorem Λ_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun p : ℝ × ℝ => Λ p.1 p.2) (a,b) := by
  have hx : Tendsto (fun p : ℝ × ℝ => p.1 / a) (𝓝 (a,b)) (𝓝 1) := by
    simpa only [div_self ha.ne'] using! (continuous_fst.tendsto (a,b)).div_const a
  have hy : Tendsto (fun p : ℝ × ℝ => p.2 / b) (𝓝 (a,b)) (𝓝 1) := by
    simpa only [div_self hb.ne'] using! (continuous_snd.tendsto (a,b)).div_const b
  have hlo := ((hx.min hy).mul_const (Λ a b))
  have hhi := ((hx.max hy).mul_const (Λ a b))
  rw [min_self,one_mul] at hlo
  rw [max_self,one_mul] at hhi
  have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), 0 < p.1 ∧ 0 < p.2 :=
    ((continuous_fst.tendsto (a,b)).eventually (lt_mem_nhds ha)).and
      ((continuous_snd.tendsto (a,b)).eventually (lt_mem_nhds hb))
  refine hlo.squeeze' hhi ?_ ?_
  · filter_upwards [hp] with p h
    have ht := lt_min (div_pos h.1 ha) (div_pos h.2 hb)
    rw [← Λ_hom ha hb ht]
    exact Λ_mono (mul_pos ht ha) (mul_pos ht hb)
      ((le_div_iff₀ ha).mp (min_le_left _ _)) ((le_div_iff₀ hb).mp (min_le_right _ _))
  filter_upwards [hp] with p h
  have ht := (div_pos h.1 ha).trans_le (le_max_left _ (p.2 / b))
  rw [← Λ_hom ha hb ht]
  exact Λ_mono h.1 h.2
    ((div_le_iff₀ ha).mp (le_max_left _ _)) ((div_le_iff₀ hb).mp (le_max_right _ _))

theorem continuous_lam_at {r : ℝ} (hr : 0 < r) : ContinuousAt lam r :=
  (Λ_continuous hr zero_lt_one).comp (f := fun x : ℝ => (x,(1:ℝ))) (x := r)
    (continuousAt_id.prodMk_nhds continuousAt_const)

theorem lam_continuous : ContinuousOn lam (Ioi 0) :=
  fun _ hr => (continuous_lam_at hr).continuousWithinAt

end HeineShephard.Scaling

