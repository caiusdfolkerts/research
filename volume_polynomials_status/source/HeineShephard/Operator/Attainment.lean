module

public import HeineShephard.Operator.Pointwise

/-!
# Attainment on every pair of positive-length intervals

Extract weak limits of two rearranged maximizing sequences. Their
convolutions converge almost everywhere by monotonicity and the
interval test. The L² unit bounds give a common pointwise majorant on
the sum window. The positive maximum then forces equality in both
unit bounds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace ENNReal

namespace HeineShephard.Spectral.Joint

variable {a b c d : ℝ} {f : ℕ → Band a b} {u : Band a b}
  {g : ℕ → Band c d} {v : Band c d}

theorem WeakLimit.value (hf : WeakLimit f u) (hg : WeakLimit g v)
    (hn : ∀ n, ‖f n‖ ≤ 1) (hm : ∀ n, ‖g n‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hF : ∀ n, AeUnimodal 0 (f n).val) (hG : ∀ n, AeUnimodal 0 (g n).val) :
    Tendsto (fun n => sqNorm (conv (f n).val (g n).val)) atTop
      (𝓝 (sqNorm (conv u.val v.val))) := by
  let I := Icc (a+c) (b+d)
  unfold sqNorm
  apply tendsto_integral_of_dominated_convergence (I.indicator (fun _ => (1 : ℝ)))
  · exact fun n => (((f n).window.convolve (g n).window).mem.integrable_sq).aestronglyMeasurable
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  · intro n
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (point_bound (hn n) (g n).window.mem x).trans (unit_bound (hm n))
    · simp [indicator_of_notMem hx,(f n).window.conv_out (g n).window hx]
  · have h₀ : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]
      simp
    have hshape (n : ℕ) : Unimodal 0 (conv (f n).val (g n).val) := by
      simpa using (hF n).convolve (hG n) (f n).window.mem (g n).window.mem
    filter_upwards [h₀] with x hx
    exact (off_origin (conv_continuous u.window.mem v.window.mem)
      (fun n => conv_continuous (f n).window.mem (g n).window.mem)
      hshape (hf.intervals hg hn hm hv) hx).pow 2

theorem wrap_bound {w : ℝ → ℝ} (hw : UnitProfile a w) : ‖(unit_mem hw).wrap‖ ≤ 1 := by
  have he := (unit_mem hw).sq_wrap.trans (show sqNorm w = 1 from hw.2.2.2)
  nlinarith [sq_nonneg (‖(unit_mem hw).wrap‖ - 1)]

theorem sequence (ha : 0 < a) (hb : 0 < b) :
    ∃ (F : ℕ → Band (-a) a) (G : ℕ → Band (-b) b),
      (∀ n, ‖F n‖ ≤ 1) ∧ (∀ n, ‖G n‖ ≤ 1) ∧
      (∀ n, AeUnimodal 0 (F n).val) ∧ (∀ n, AeUnimodal 0 (G n).val) ∧
      Tendsto (fun n => sqNorm (conv (F n).val (G n).val)) atTop (𝓝 (Λ a b)) := by
  let S := {v : ℝ | ∃ f g, UnitProfile a f ∧ UnitProfile b g ∧ v = sqNorm (conv f g)}
  have hS : S.Nonempty := by
    obtain ⟨f,hf,_⟩ := Scaling.unit_indicator ha
    obtain ⟨g,hg,_⟩ := Scaling.unit_indicator hb
    exact ⟨_,f,g,hf,hg,rfl⟩
  have hB : BddAbove S := by
    refine ⟨Λ a b,?_⟩
    rintro _ ⟨_,_,hf,hg,rfl⟩
    exact Scaling.unit_le hb hf hg
  obtain ⟨x,-,ht,hx⟩ := exists_seq_tendsto_sSup hS hB
  have h (n : ℕ) : ∃ u v, UnitProfile a u ∧ UnitProfile b v ∧
      AeUnimodal 0 u ∧ AeUnimodal 0 v ∧ x n ≤ sqNorm (conv u v) := by
    obtain ⟨_,_,hf,hg,he⟩ := hx n
    rw [he]
    exact Schwarz.symmetric_reduction hf hg
  choose F G hF hG hFm hGm he using h
  refine ⟨fun n => (unit_mem (hF n)).wrap,fun n => (unit_mem (hG n)).wrap,
    fun n => wrap_bound (hF n),fun n => wrap_bound (hG n),
    fun n => (hFm n).congr (unit_mem (hF n)).coe_wrap.symm,
    fun n => (hGm n).congr (unit_mem (hG n)).coe_wrap.symm,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht
    (tendsto_const_nhds (x := Λ a b))
  · intro n
    simp only [conv_congr (unit_mem (hF n)).coe_wrap (unit_mem (hG n)).coe_wrap]
    exact he n
  · intro n
    simp only [conv_congr (unit_mem (hF n)).coe_wrap (unit_mem (hG n)).coe_wrap]
    exact Scaling.unit_le hb (hF n) (hG n)

theorem ball_attainment (ha : 0 < a) (hb : 0 < b) :
    ∃ (u : Band (-a) a) (v : Band (-b) b),
      ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ sqNorm (conv u.val v.val) = Λ a b := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology L2R := by infer_instance
  obtain ⟨F,G,hF,hG,hFm,hGm,ht⟩ := sequence ha hb
  obtain ⟨u,hu,φ,hφ,h₁⟩ := GeneralPeak.weak_subsequence hF
  obtain ⟨v,hv,ψ,hψ,h₂⟩ := GeneralPeak.weak_subsequence (f := G ∘ φ) (fun n => hG _)
  have h₃ : WeakLimit (F ∘ (φ ∘ ψ)) u := fun y => (h₁ y).comp hψ.tendsto_atTop
  have h₄ : WeakLimit (G ∘ (φ ∘ ψ)) v := h₂
  exact ⟨u,v,hu,hv,tendsto_nhds_unique
    (h₃.value h₄ (fun n => hF _) (fun n => hG _) hv (fun n => hFm _) (fun n => hGm _))
    (ht.comp (hφ.comp hψ).tendsto_atTop)⟩

theorem attainment (ha : 0 < a) (hb : 0 < b) :
    ∃ f g, UnitProfile a f ∧ UnitProfile b g ∧ AeUnimodal 0 f ∧ AeUnimodal 0 g ∧
      sqNorm (conv f g) = Λ a b := by
  obtain ⟨u,v,hu,hv,he⟩ := ball_attainment ha hb
  have hq := Scaling.Λ_pos ha hb
  have h := Scaling.conv_le_Λ ha hb u.window v.window
  rw [he,mul_assoc] at h
  have he₁ : 1 ≤ sqNorm u.val * sqNorm v.val := by
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hq
  have hu₁ : sqNorm u.val = 1 :=
    le_antisymm (unit_bound hu) (he₁.trans
      (mul_le_of_le_one_right (sqNorm_nonneg _) (unit_bound hv)))
  have hv₁ : sqNorm v.val = 1 :=
    le_antisymm (unit_bound hv)
    (he₁.trans (mul_le_of_le_one_left (sqNorm_nonneg _) (unit_bound hu)))
  have h' := conv_unit_bound u.window v.window
  rw [he,hu₁,hv₁,one_mul,div_one] at h'
  obtain ⟨f,g,hf,hg,hfm,hgm,hi⟩ := Schwarz.symmetric_reduction
    (unit_window u.window (hu₁.symm ▸ zero_lt_one)) (unit_window v.window (hv₁.symm ▸ zero_lt_one))
  exact ⟨f,g,hf,hg,hfm,hgm,le_antisymm (Scaling.unit_le hb hf hg) (h'.trans hi)⟩

end HeineShephard.Spectral.Joint
