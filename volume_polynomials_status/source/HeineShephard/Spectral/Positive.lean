module

public import HeineShephard.Spectral.Representatives

/-! Positivity reaches the endpoints. The autocorrelation has value
one at zero, so the pointwise equations propagate positive values by
a fixed positive distance at each step. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace HeineShephard.Spectral

variable {q r a x y δ : ℝ} {u v : ℝ → ℝ}

theorem positive_of_strip (hi : Integrable u) (hn : ∀ t, 0 ≤ u t)
    (hxy : x < y) (hp : ∀ t ∈ Ioo x y, 0 < u t) : 0 < ∫ t, u t := by
  rw [integral_pos_iff_support_of_nonneg hn hi]
  apply ((Measure.measure_Ioo_pos volume).mpr hxy).trans_le
  exact measure_mono (fun t ht => (hp t ht).ne')

theorem UnitEquation.seed (hu : UnitEquation q r u v) :
    ∃ y > 0, 0 < u y := by
  by_contra! hn
  have hz : sqNorm u = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    have h₀ : u |x| = u x := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,hu.shape.even x]
    have he : u |x| = 0 := le_antisymm (hn _ (abs_pos.mpr hx)) (hu.shape.nonneg _)
    rw [← h₀,he]
    norm_num
  exact zero_ne_one (hz.symm.trans hu.unit.2.2.2)

theorem UnitEquation.positive_kernel (hv : UnitEquation q a v u) :
    ∃ δ > 0, ∀ x : ℝ, |x| < δ → 0 < conv v v x := by
  have he : conv v v 0 = 1 := by
    have hh : mirror v = v := funext hv.shape.even
    rw [← show conv v (mirror v) 0 = conv v v 0 by rw [hh],← product_conv,product_self]
    exact hv.unit.2.2.2
  have hc := conv_continuous hv.unit.1 hv.unit.1
  have hx := (hc.tendsto 0).eventually (lt_mem_nhds (by linarith : 0 < conv v v 0))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hx
  exact ⟨δ,hδ,fun x hx => hd (by simpa using hx)⟩

theorem UnitEquation.kernel_nonneg (hv : UnitEquation q a v u) (t : ℝ) : 0 ≤ conv v v t :=
  integral_nonneg (fun _ => mul_nonneg (hv.shape.nonneg _) (hv.shape.nonneg _))

theorem UnitEquation.propagate (hu : UnitEquation q r u v) (hv : UnitEquation q a v u)
    (hq : 0 < q) (hd : ∀ t : ℝ, |t| < δ → 0 < conv v v t)
    (hy : 0 < y) (huy : 0 < u y) (hyx : y ≤ x) (hxr : x ≤ r) (hxy : x-y < δ) : 0 < u x := by
  have hmem : x ∈ Icc (-r) r := ⟨by linarith,hxr⟩
  have hk := (unit_mem hv.unit).convolve (unit_mem hv.unit)
  apply (mul_pos_iff_of_pos_left hq).mp
  rw [← hu.equation x hmem,conv_comm]
  apply positive_of_strip (conv_integrable hu.unit.1 hk.mem x)
    (fun _ => mul_nonneg (hu.shape.nonneg _) (hv.kernel_nonneg _))
    (max_lt hy (show x-δ < y by linarith))
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp ht.1
  have ht₃ := ht.2
  have ht₄ : u y ≤ u t := hu.shape.decreasing ht₁.le hy.le ht₃.le
  exact mul_pos (huy.trans_le ht₄) (hd _ (by rw [abs_lt]; constructor <;> linarith))

theorem UnitEquation.positive (hu : UnitEquation q r u v) (hv : UnitEquation q a v u)
    (hq : 0 < q) (x : ℝ) (hx : x ∈ Icc (-r) r) : 0 < u x := by
  obtain ⟨y,hy,huy⟩ := hu.seed
  obtain ⟨δ,hδ,hd⟩ := hv.positive_kernel
  have step (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (h₁ : z ≤ r) (h₂ : z ≤ y + n*(δ/2)) :
      0 < u z := by
    induction n generalizing z with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero] at h₂
      exact huy.trans_le (hu.shape.decreasing hz hy.le h₂)
    | succ n ih =>
      rcases le_total z (y + n*(δ/2)) with h|h
      · exact ih z hz h₁ h
      have hp : 0 < y + n*(δ/2) := by positivity
      have hu' := ih _ hp.le (h.trans h₁) le_rfl
      apply hu.propagate hv hq hd hp hu' h h₁
      rw [Nat.cast_succ] at h₂
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (r / (δ/2))
  rw [div_lt_iff₀ (half_pos hδ)] at hn
  have hr : 0 ≤ r := by linarith [hx.1,hx.2]
  have hp := step n r hr le_rfl (by linarith)
  have hle : u r ≤ u x := by
    apply hu.shape.compare
    simp only [sub_zero]
    nlinarith [hx.1,hx.2]
  exact hp.trans_le hle

end HeineShephard.Spectral
