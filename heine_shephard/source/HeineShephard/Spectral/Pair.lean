module

public import HeineShephard.Spectral.Stationary

/-! Centering the long interval and L² normalization of both Euler
equations. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

structure AeEquation (q r : ℝ) (f g : ℝ → ℝ) : Prop where
  window : Window (-r) r f
  decreasing : AeUnimodal 0 f
  norm_pos : 0 < sqNorm f
  equation : ∀ᵐ x : ℝ, x ∈ Icc (-r) r →
    conv (conv g g) f x = (q * sqNorm g) * f x

variable {L : ℝ} {h : H} {f : Signal L}

theorem Principal.centered (hf : Principal h f)
    (hd : AeUnimodal 0 (translate (L/2) f.val)) :
    AeEquation (objective L h) (L/2) (translate (L/2) f.val) (profile h) := by
  refine ⟨f.window.center,hd,?_,?_⟩
  · rw [sqNorm_translate,Band.norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf.nonzero)
  have he : objective L h * sqNorm (profile h) = peak L h := by
    rw [profile_sq,mul_comm,← mass,mass_objective]
  rw [he,conv_comm,conv_translate,conv_comm]
  filter_upwards [ae_translate hf.equation (L/2)] with x hx hmem
  apply hx
  simp only [mem_Icc] at hmem ⊢
  constructor <;> linarith

theorem RestrictedMaximum.equations (hm : RestrictedMaximum L h) (hf : Principal h f)
    (s : SymbolLaws) (b : BaseTransform) (hL : regime L) :
    0 < lam (L/2) ∧
    AeEquation (lam (L/2)) (L/2) (translate (L/2) f.val) (profile h) ∧
    AeEquation (lam (L/2)) 1 (profile h) (translate (L/2) f.val) := by
  have hd := hf.unimodal s b hL.large.long (hL.large.tiny hm.mem).small hm.decreasing
  obtain ⟨he,hg⟩ := hm.full hf s b hL
  rw [← he]
  refine ⟨?_,hf.centered hd,profile_window h,hm.decreasing,?_,?_⟩
  · have hp := (objective_bounds s b hL.large (search_extend hL.large.long hm.mem)).1
    linarith [hL.large.long.gap_small]
  · rw [profile_sq]
    positivity
  · rw [← corr_centered hd,sqNorm_translate,Band.norm_sq]
    exact hg

theorem optimal_equations (s : SymbolLaws) (b : BaseTransform) (hL : regime L) :
    ∃ h ∈ search L, ∃ f : Signal L, Principal h f ∧ objective L h = lam (L/2) ∧
      0 < lam (L/2) ∧
      AeEquation (lam (L/2)) (L/2) (translate (L/2) f.val) (profile h) ∧
      AeEquation (lam (L/2)) 1 (profile h) (translate (L/2) f.val) := by
  obtain ⟨h,hm⟩ := restricted_maximum s b hL
  obtain ⟨f,hf⟩ := principal_exists s b hL.large.long (hL.large.tiny hm.mem).small
  exact ⟨h,hm.mem,f,hf,(hm.full hf s b hL).1,hm.equations hf s b hL⟩

def normalize (f : ℝ → ℝ) := (Real.sqrt (sqNorm f))⁻¹ • f

structure AeUnitEquation (q r : ℝ) (u v : ℝ → ℝ) : Prop where
  window : Window (-r) r u
  decreasing : AeUnimodal 0 u
  norm : sqNorm u = 1
  equation : ∀ᵐ x : ℝ, x ∈ Icc (-r) r → conv (conv v v) u x = q * u x

variable {q r a : ℝ} {u v : ℝ → ℝ}

theorem normalize_factor (hu : 0 < sqNorm u) :
    (Real.sqrt (sqNorm u))⁻¹ ^ 2 * sqNorm u = 1 := by
  rw [inv_pow,Real.sq_sqrt hu.le,inv_mul_cancel₀ hu.ne']

theorem AeEquation.normalize_pair (hu : AeEquation q r u v) (hv : AeEquation q a v u) :
    AeUnitEquation q r (normalize u) (normalize v) := by
  refine ⟨hu.window.scale _,hu.decreasing.smul (inv_nonneg.mpr (Real.sqrt_nonneg _)),?_,?_⟩
  · rw [normalize,sqNorm_scale,normalize_factor hu.norm_pos]
  filter_upwards [hu.equation] with x hx hm
  simp only [normalize,conv_scale_left,conv_scale_right,Pi.smul_apply,smul_eq_mul,hx hm]
  calc
    _ = q * ((Real.sqrt (sqNorm u))⁻¹ * u x) *
        ((Real.sqrt (sqNorm v))⁻¹ ^ 2 * sqNorm v) := by ring
    _ = _ := by rw [normalize_factor hv.norm_pos,mul_one]

end HeineShephard.Spectral
