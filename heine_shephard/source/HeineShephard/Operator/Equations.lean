module

public import HeineShephard.Operator.Centered

/-!
# The centered eigen-equation and the translated bilinear form

We transfer eigenvectors in both directions using the same translation
as in the variational definition. Simplicity is expressed without a sign
convention or a normalization on the comparison eigenvector.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

open GeneralPeak

variable {L : ℝ} {h : H} {t : ℝ} {u f : Signal L}

theorem Q_kernel (h : H) (u y : Signal L) :
    Q L h u y = ⟪applyKernel (profile_window h) u,y⟫ := by
  rw [Q_convolution,applyKernel,compress_inner]
  rfl

theorem Q_symmetry (h : H) (u y : Signal L) : Q L h u y = Q L h y u := by
  rw [Q_eq,Q_eq,real_inner_comm]

theorem centered_equation_iff (t : ℝ) :
    t ∈ compressedEigenvalues (L/2) (profile h) ↔
      ∃ u : Signal L, u ≠ 0 ∧ ∀ y : Signal L, Q L h u y = t * ⟪u,y⟫ := by
  constructor
  · rintro ⟨g,hg,hp,he⟩
    let u := hg.uncenter.wrap
    have hn : ‖u‖^2 = sqNorm g := by rw [show u = _ from rfl,hg.uncenter.sq_wrap,sqNorm_translate]
    have hq : ∀ᵐ x : ℝ, x ∈ Icc 0 L → conv (kernel h) u.val x = t * u.val x := by
      have hc : u.val =ᵐ[volume] translate (-(L/2)) g := hg.uncenter.coe_wrap
      rw [conv_congr (EventuallyEq.refl _ _) hc,conv_comm,conv_translate,conv_comm]
      filter_upwards [hc,ae_translate he (-(L/2))] with x hx h₁ hmem
      rw [hx]
      apply h₁
      simp only [mem_Icc] at hmem ⊢
      constructor <;> linarith
    refine ⟨u,fun h₀ => ?_,fun y => ?_⟩
    · rw [h₀,norm_zero,zero_pow (by decide)] at hn
      exact hp.ne hn
    rw [Q_convolution,← Band.inner_eq]
    unfold product
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hq,y.window.supp] with x hx hy
    by_cases hm : x ∈ Icc 0 L
    · rw [hx hm,mul_assoc]
    simp [hy hm]
  · rintro ⟨u,hu,he⟩
    have hm := (((profile_window h).convolve (profile_window h)).convolve u.window).mem
    have hq := compressed_equation hm u t (fun y => (Q_convolution h u y).symm.trans (he y))
    refine ⟨_,u.window.center,?_,?_⟩
    · rw [sqNorm_translate,Band.norm_sq]
      positivity
    rw [conv_comm,conv_translate,conv_comm]
    filter_upwards [ae_translate hq (L/2)] with x hx hmem
    apply hx
    simp only [mem_Icc] at hmem ⊢
    constructor <;> linarith

/-- The top eigenspace is spanned by the real, reflection-symmetric principal vector. -/
theorem Principal.simple_top (hf : Principal h f) (hL : long L) (hh : small h)
    (he : ∀ y : Signal L, Spectral.Q L h u y = peak L h * ⟪u,y⟫) :
    u = mean L u • f := by
  have hz : mean L (u - mean L u • f) = 0 := by
    rw [map_sub,map_smul,hf.normalized,smul_eq_mul,mul_one,sub_self]
  have hm := J_gap symbol_laws base_transform hL hh hz
  have hj (y : Signal L) : J L h u y = 0 := by rw [J_peak,he,sub_self]
  rw [map_sub (J L h),map_smul (J L h),sub_apply,smul_apply,hj,hf.eigen,smul_zero,sub_zero] at hm
  by_contra hn
  exact hm.not_gt (mul_pos (mul_pos (by norm_num) hL.gap_pos)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))))

end HeineShephard.Spectral
