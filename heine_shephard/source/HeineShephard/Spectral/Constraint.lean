module

public import HeineShephard.Spectral.Projection

/-! Optimization within the cone of even decreasing profiles. The
normalized objective cannot increase to first order in any direction
entering that cone. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

def decreasingShort := {h : H | AeUnimodal 0 (profile h)}

structure RestrictedMaximum (L : ℝ) (h : H) : Prop where
  mem : h ∈ search L
  decreasing : AeUnimodal 0 (profile h)
  optimal : ∀ k ∈ search L, AeUnimodal 0 (profile k) → objective L k ≤ objective L h

theorem decreasingShort_iff (h : H) :
    h ∈ decreasingShort ↔ AeUnimodal 0 (profileLp h) :=
  ⟨fun hu => (show AeUnimodal _ _ from hu).congr (profileLp_ae h).symm,
    fun hu => hu.congr (profileLp_ae h)⟩

theorem decreasingShort_closed : IsClosed decreasingShort := by
  have he : decreasingShort = profileLp ⁻¹' {f : L2R | AeUnimodal 0 f} :=
    Set.ext decreasingShort_iff
  have hc : Continuous profileLp :=
    continuous_const.add perturbations.subtypeL.continuous
  exact he.symm ▸ (unimodal_closed _).preimage hc

theorem decreasingShort_convex : Convex ℝ decreasingShort := by
  intro f hf g hg x y hx hy he
  have hp := unimodal_convex 0 ((decreasingShort_iff f).mp hf)
    ((decreasingShort_iff g).mp hg) hx hy he
  rw [decreasingShort_iff]
  have hv : profileLp (x • f + y • g) = x • profileLp f + y • profileLp g := by
    change (Real.sqrt 2)⁻¹ • ones + (x • f.val + y • g.val) = _
    unfold profileLp
    rw [smul_add,smul_add y,add_add_add_comm,← add_smul,he,one_smul]
  rw [hv]
  exact hp

theorem zero_decreasing : AeUnimodal 0 (profile 0) :=
  uniform_unimodal.ae.congr zero_profile.symm

variable {L : ℝ} {h : H} {f : Signal L}

theorem restricted_maximum (s : SymbolLaws) (b : BaseTransform) (hL : regime L) :
    ∃ h, RestrictedMaximum L h := by
  obtain ⟨h,hh,hm⟩ := objective_maximum s b hL
    ((convex_search L).inter decreasingShort_convex)
    (Metric.isClosed_closedBall.inter decreasingShort_closed) inter_subset_left
    ⟨0,hL.large.long.zero,zero_decreasing⟩
  exact ⟨h,hh.1,hh.2,fun _ hk hu => hm _ ⟨hk,hu⟩⟩

theorem RestrictedMaximum.interior (hm : RestrictedMaximum L h)
    (s : SymbolLaws) (b : BaseTransform) (hL : large L) : ‖h‖ < 3/L := by
  have hu := hm.optimal 0 hL.long.zero zero_decreasing
  have hv := (peak_bounds s b hL.long small_zero).1
  simp only [objective,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,div_one] at hu
  have hw : objective L h * (1+‖h‖^2) ≤ 2 := by
    rw [mul_comm,← mass,mass_objective]
    linarith [(peak_bounds s b hL.long (hL.tiny hm.mem).small).2,hL.long.gap_pos]
  exact lt_search hL.long (close_of_favorable hL.long (hv.trans hu) hw)

theorem RestrictedMaximum.neighborhood (hm : RestrictedMaximum L h)
    (s : SymbolLaws) (b : BaseTransform) (hL : large L) (d : H) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, h + t • d ∈ search L := by
  have hc : Continuous (fun t : ℝ => ‖h + t • d‖) := by fun_prop
  have hx : ‖h + (0:ℝ) • d‖ < 3/L := by simpa using hm.interior s b hL
  exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hx)).mono
    (fun _ ht => mem_search.mpr ht.le)

theorem slope_scale (h d : H) (f : Signal L) (t : ℝ) :
    slope h (t • d) f = t * slope h d f := by
  rw [slope,slope,variation_scale,mul_div_assoc]

theorem RestrictedMaximum.test (hm : RestrictedMaximum L h) (hf : Principal h f)
    (s : SymbolLaws) (b : BaseTransform) (hL : large L) (d : H)
    (hd : ∀ᶠ t : ℝ in 𝓝[>] 0, AeUnimodal 0 (profile (h + t • d))) :
    slope h d f ≤ 2 * objective L h * ⟪h,d⟫ := by
  have hc : Continuous (fun t : ℝ => 2 * objective L h * ⟪h,d⟫ + t * objective L h * ‖d‖^2) :=
    by fun_prop
  have ht : Tendsto (fun t : ℝ => 2 * objective L h * ⟪h,d⟫ + t * objective L h * ‖d‖^2)
      (𝓝[>] 0) (𝓝 (2 * objective L h * ⟪h,d⟫)) := by
    simpa only [zero_mul,add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [hm.neighborhood s b hL d,hd,self_mem_nhdsWithin] with t hmem hdec ht
  change (0:ℝ) < t at ht
  have hu := (hm.optimal _ hmem hdec)
  change peak L (h+t • d) / mass (h+t • d) ≤ _ at hu
  rw [div_le_iff₀ (mass_pos _),mass_add,real_inner_smul_right h d t,norm_smul t d,
    Real.norm_of_nonneg ht.le,mul_pow] at hu
  have hv := hf.peak_support s b hL.long (hL.tiny hmem).small
  rw [add_sub_cancel_left,slope_scale] at hv
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [hu,hv,mass_objective L h]

end HeineShephard.Spectral
