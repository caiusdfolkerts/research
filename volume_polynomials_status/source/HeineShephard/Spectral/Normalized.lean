module

public import HeineShephard.Spectral.Eigen

/-! Translation, normalization and taking absolute values. The short
profile need not be nonnegative to give a lower bound for λ. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace HeineShephard.Spectral

def translate (c : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+c)

def unit (f : ℝ → ℝ) (x : ℝ) := (Real.sqrt (sqNorm f))⁻¹ * |f x|

def objective (L : ℝ) (h : H) := peak L h / (1 + ‖h‖^2)

variable {a b L : ℝ} {f g : ℝ → ℝ} {h : H}

theorem Window.translate_by (hf : Window a b f) (c : ℝ) :
    Window (a-c) (b-c) (translate c f) := by
  refine ⟨hf.mem.comp_measurePreserving (measurePreserving_add_right volume c),?_⟩
  filter_upwards [ae_translate hf.supp c] with x hx h
  apply hx
  simp only [mem_Icc] at h ⊢
  grind

theorem Window.center (hf : Window 0 L f) : Window (-(L/2)) (L/2) (translate (L/2) f) := by
  simpa only [zero_sub,show L-L/2=L/2 by ring] using hf.translate_by (L/2)

theorem Window.uncenter (hf : Window (-(L/2)) (L/2) f) :
    Window 0 L (translate (-(L/2)) f) := by
  simpa only [sub_self,show L/2- -(L/2)=L by ring] using hf.translate_by (-(L/2))

theorem sqNorm_translate (c : ℝ) (f : ℝ → ℝ) : sqNorm (translate c f) = sqNorm f :=
  integral_add_right_eq_self (fun x => f x ^ 2) c

theorem conv_translate (c : ℝ) (f g : ℝ → ℝ) :
    conv (translate c f) g = translate c (conv f g) := by
  funext x
  unfold conv translate
  dsimp only
  rw [← integral_add_right_eq_self (fun y => f y * g (x+c-y)) c]
  simp only [add_sub_add_right_eq_sub]

theorem sqNorm_scale (f : ℝ → ℝ) (r : ℝ) : sqNorm (r • f) = r^2 * sqNorm f := by
  simp only [sqNorm,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]

theorem sqNorm_unit (hf : 0 < sqNorm f) : sqNorm (unit f) = 1 := by
  have he : unit f = (Real.sqrt (sqNorm f))⁻¹ • (fun x => |f x|) := rfl
  have ha : sqNorm (fun x => |f x|) = sqNorm f := by simp [sqNorm]
  rw [he,sqNorm_scale,ha,inv_pow,Real.sq_sqrt hf.le,inv_mul_cancel₀ hf.ne']

theorem unit_window (hf : Window (-a) a f) (hp : 0 < sqNorm f) : UnitProfile a (unit f) := by
  have hu : Window (-a) a (unit f) := hf.abs.scale _
  exact ⟨hu.mem, Eventually.of_forall (fun x => by unfold unit; positivity), hu.supp,
    sqNorm_unit hp⟩

theorem unit_mem {a : ℝ} (hf : UnitProfile a f) : Window (-a) a f := ⟨hf.1,hf.2.2.1⟩

theorem conv_unit_bound (hf : Window (-a) a f) (hg : Window (-b) b g) :
    sqNorm (conv f g) / (sqNorm f * sqNorm g) ≤ sqNorm (conv (unit f) (unit g)) := by
  have h₁ := hf.convolve hg
  have h₂ := hf.abs.convolve hg.abs
  have h : sqNorm (conv f g) ≤ sqNorm (conv (fun t => |f t|) (fun t => |g t|)) := by
    apply integral_mono h₁.mem.integrable_sq h₂.mem.integrable_sq
    intro x
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (conv_abs_le f g x) 2
  have he (v : ℝ → ℝ) : unit v = (Real.sqrt (sqNorm v))⁻¹ • (fun x => |v x|) := rfl
  rw [he,he,conv_scale_left,conv_scale_right,sqNorm_scale,sqNorm_scale,inv_pow,inv_pow,
    Real.sq_sqrt (sqNorm_nonneg _),Real.sq_sqrt (sqNorm_nonneg _)]
  apply (div_le_div_of_nonneg_right h (mul_nonneg (sqNorm_nonneg _) (sqNorm_nonneg _))).trans
  exact le_of_eq (by rw [div_eq_mul_inv,mul_inv]; ring)

theorem unit_norm_bound (hf : UnitProfile a f) (hg : UnitProfile 1 g) :
    sqNorm (conv f g) ≤ 2 := by
  have hu := (unit_mem hf).young_length (unit_mem hg) (by norm_num)
  have hv : sqNorm f = 1 := hf.2.2.2
  have hw : sqNorm g = 1 := hg.2.2.2
  rw [hv,hw] at hu
  linarith

theorem unit_lam_le (hf : UnitProfile a f) (hg : UnitProfile 1 g) :
    sqNorm (conv f g) ≤ lam a := by
  unfold lam Λ
  apply le_csSup (a := sqNorm (conv f g))
  · refine ⟨2,?_⟩
    rintro _ ⟨u,v,hu,hv,rfl⟩
    exact unit_norm_bound hu hv
  · exact ⟨f,g,hf,hg,rfl⟩

theorem objective_lower (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) : objective L h ≤ lam (L/2) := by
  obtain ⟨f,hf⟩ := principal_exists s b hL hh
  have hn : 0 < sqNorm f.val := by rw [Band.norm_sq];exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf.nonzero)
  have hc := f.window.center
  have hp : 0 < sqNorm (translate (L/2) f.val) := by rw [sqNorm_translate]; exact hn
  have hv : 0 < sqNorm (profile h) := by rw [profile_sq]; positivity
  have hm := (conv_unit_bound hc (profile_window h)).trans
    (unit_lam_le (unit_window hc hp) (unit_window (profile_window h) hv))
  rw [conv_translate,sqNorm_translate,sqNorm_translate,profile_sq,
    ← Q_diag,hf.diag,Band.norm_sq] at hm
  apply le_trans _ hm
  unfold objective
  have hfn := hf.nonzero
  exact le_of_eq (by field_simp)

theorem eventually_lower (s : SymbolLaws) (b : BaseTransform) :
    ∀ᶠ x in atTop ×ˢ 𝓝 (0 : H), peak x.1 x.2 / (1 + ‖x.2‖^2) ≤ lam (x.1/2) :=
  eventually_valid.mono fun _ hx => objective_lower s b hx.1 hx.2

end HeineShephard.Spectral
