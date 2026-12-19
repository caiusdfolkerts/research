module

public import HeineShephard.Planar.SmoothingPowers

/-! Uniform tail bounds for the smoothed profiles from the two moment constraints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real Scaling Spectral

variable {μ : Measure ℝ}

theorem Allowed.moment {a : ℝ} (h : Allowed μ) (ha : a ∈ Icc (-1 / 2) (1 / 2)) :
    slopeExponentialMoment μ a ≤ ENNReal.ofReal 2 := by
  have h₁ : ∀ x, exp (a*x) ≤ xVal x + yVal x := by
    intro x
    unfold xVal yVal
    rcases le_total x 0 with hx|hx
    · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonpos_right ha.1 hx))
        (exp_pos _).le
    · exact le_add_of_nonneg_of_le (exp_pos _).le
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha.2 hx))
  have hi : Integrable (fun x => exp (a*x)) μ :=
    (h.1.add h.2.1).mono_nonneg (by fun_prop) (.of_forall fun _ => (exp_pos _).le)
      (.of_forall h₁)
  rw [slopeExponentialMoment, ← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun _ => (exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  apply (integral_mono hi (h.1.add h.2.1) h₁).trans
  simp only [Pi.add_apply]
  rw [integral_add h.1 h.2.1]
  change xMass μ + yMass μ ≤ 2
  linarith [h.2.2.1,h.2.2.2]

def tailCoeff (a : ℝ) (n : ℕ) := 2 * (1 / (1/2+a) / 2)^n

theorem Allowed.smooth_moment {a : ℝ} (h : Allowed μ) (ha : a ∈ Ioo (-1 / 2) (1 / 2))
    (n : ℕ) : slopeExponentialMoment (smoothMeasure μ n) a ≤ ENNReal.ofReal (tailCoeff a n) := by
  have hp : 0 < 1/2 + a := by linarith [ha.1]
  induction n with
  | zero => simpa [tailCoeff,smoothMeasure] using h.moment (Ioo_subset_Icc_self ha)
  | succ n ih =>
    rw [smoothMeasure,slopeExponentialMoment_conv,ψ_moment ha.1,tailCoeff,pow_succ,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left ih _

variable [IsFiniteMeasure μ]

theorem Allowed.profile_tail {s : ℝ} (h : Allowed μ) (hs : s ∈ Ioo 0 (1 / 2))
    (n : ℕ) (R : ℝ) :
    (∫ x in (Icc (-R) R)ᶜ, |profile μ n x|) ≤
      (tailCoeff s (n+1) + tailCoeff (-s) (n+1)) * exp (-s*R) := by
  let u := smoothMeasure μ (n+1)
  let T := (Icc (-R) R)ᶜ
  have hT : MeasurableSet T := measurableSet_Icc.compl
  have he : (∫ x in T, |profile μ n x|) = ∫ x, T.indicator (fun _ => (1:ℝ)) x ∂u := by
    rw [show u = density (profile μ n) from (profile_density μ n).symm,
      density_integral (profile_int μ n) (.of_forall (profile_pos μ n)),
      ← integral_indicator hT]
    exact integral_congr_ae (.of_forall fun x => by
      by_cases hx : x ∈ T <;> simp [hx,abs_of_nonneg (profile_pos μ n x)])
  have haux (a : ℝ) (ha : a ∈ Ioo (-1/2) (1/2)) :
      Integrable (fun x => exp (a*x)) u ∧ (∫ x, exp (a*x) ∂u) ≤ tailCoeff a (n+1) := by
    have hm := h.smooth_moment ha (n+1)
    refine ⟨slopeExponentialMoment_integrable (hm.trans_lt ENNReal.ofReal_lt_top), ?_⟩
    rw [integral_exponential_eq_moment]
    have hp : 0 < 1/2+a := by linarith [ha.1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal (by unfold tailCoeff; positivity))
  obtain ⟨hi,hu⟩ := haux s ⟨by linarith [hs.1],hs.2⟩
  obtain ⟨hj,hv⟩ := haux (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add hu hv) (exp_pos (-s*R)).le)
  rw [← integral_add hi hj,← integral_mul_const]
  refine integral_mono ((integrable_const (1:ℝ)).indicator hT) ((hi.add hj).mul_const _) ?_
  intro x
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx]
    have ht : ¬ (-R ≤ x ∧ x ≤ R) := hx
    by_cases hx' : -R ≤ x
    · have hR := lt_of_not_ge (fun hR => ht ⟨hx',hR⟩)
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (exp_pos (-s*x)).le) (exp_pos _).le)
      rw [← exp_add,one_le_exp_iff]
      nlinarith [hs.1]
    · apply le_trans _ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (exp_pos (s*x)).le) (exp_pos _).le)
      rw [← exp_add,one_le_exp_iff]
      nlinarith [hs.1]
  · rw [Set.indicator_of_notMem hx]
    positivity

def TailBound (a e L δ : ℝ) (n : ℕ) : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → Allowed μ →
    (∫ x in (Icc (-(a * L)) (a * L))ᶜ, |profile μ n x|) ≤ δ * √(e*L)

theorem profile_tail_eventually {a c δ : ℝ} (ha : 0 < a) (hc : a < c) (hd : 0 < δ)
    (n : ℕ) : ∀ᶠ L : ℝ in atTop, TailBound c (exp (-a*L)) L δ n := by
  have hc' := ha.trans hc
  let s := (a+c) / (4*c)
  have hs : s ∈ Ioo 0 (1/2) :=
    ⟨by unfold s; positivity,(div_lt_iff₀ (by positivity : 0 < 4*c)).2 (by linarith)⟩
  let C := tailCoeff s (n+1) + tailCoeff (-s) (n+1)
  have hd' : a / 2 - s*c < 0 := by
    have he : s*c = (a+c)/4 := by unfold s; field_simp
    linarith
  have ht : Tendsto (fun L => C * exp ((a / 2 - s*c) * L)) atTop (𝓝 0) := by
    simpa only [id_eq,mul_zero,Function.comp_apply] using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hd')).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds hd), eventually_ge_atTop 1] with L hL hL'
  intro m hm h
  refine (h.profile_tail hs n (c*L)).trans ?_
  have hq : exp (-a*L/2) ≤ √(exp (-a*L)*L) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq,← exp_add,add_halves]
    exact le_mul_of_one_le_right (exp_pos _).le hL'
  calc
    C * exp (-s*(c*L)) = C * exp ((a / 2 - s*c)*L) * exp (-a*L/2) := by
      rw [mul_assoc,← exp_add]
      congr 2
      ring
    _ ≤ δ * √(exp (-a*L)*L) :=
      mul_le_mul (le_of_lt hL) hq (exp_pos _).le hd.le

end HeineShephard.Interaction
