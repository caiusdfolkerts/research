module

public import HeineShephard.Analysis.ImplicitPhase

/-! # The moving eigendata and the fixed contour

The choice of eigenfunction need not have any regularity in L. All the
bounds used below hold for every admissible normalized eigenfunction.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Filter Set Complex Poles
open scoped Topology Real ComplexConjugate

structure Scattering where
  C : Parameter → ℂ → ℂ
  Z : Parameter → ℂ
  z : ℂ
  τ : ℝ
  δ : ℝ
  sym : SymbolLaws
  fac : Factorization C
  lead : LeadingPair z τ
  branch : PoleBranch z Z
  margin : 0 < δ
  good : ∀ᶠ p in 𝓝 0, StripData p (C p) (Z p) τ δ

theorem scattering_exists (s : SymbolLaws) (b : BaseTransform)
    {C : Parameter → ℂ → ℂ} (hc : Factorization C) : Nonempty Scattering := by
  obtain ⟨z, τ, a⟩ := exists_leading_pair
  obtain ⟨Z, hz⟩ := exists_pole_branch s b a.root
  obtain ⟨δ, hd, he⟩ := eventual_strip s b hc a hz
  exact ⟨C, Z, z, τ, δ, s, hc, a, hz, hd, he⟩

def Scattering.amp (D : Scattering) (p : Parameter) := amplitude p (D.C p) (D.Z p)

theorem Scattering.tau (D : Scattering) : 0 < D.τ := D.lead.root.2.1.trans D.lead.upper

theorem Scattering.nonzero (D : Scattering) : D.amp 0 ≠ 0 := by
  rw [Scattering.amp, D.branch.at_zero]
  exact amplitude_ne D.fac.valid.self_of_nhds D.lead.root.2.1.le D.branch.simple

theorem Scattering.amp_cont (D : Scattering) : ContinuousAt D.amp 0 := by
  have hZ := D.branch.analytic.continuousAt
  have h₀ := D.branch.at_zero
  have h₁ : ContinuousAt (fun p => D.C p (D.Z p)) 0 :=
    (D.fac.continuous (D.Z 0)).comp (f := fun p => (p, D.Z p)) (continuousAt_id.prodMk_nhds hZ)
  have h₂ : ContinuousAt (fun p => deriv (denom p) (D.Z p)) 0 :=
    (partial_deriv_continuous (denom_analytic D.sym (D.Z 0)) (denom_entire D.sym)).comp
      (f := fun p => (p, D.Z p)) (continuousAt_id.prodMk_nhds hZ)
  have hn : (1 - I * D.Z 0)^2 * deriv (denom 0) (D.Z 0) ≠ 0 := by
    rw [h₀]
    exact mul_ne_zero (pow_ne_zero _ (minu_ne D.lead.root.2.1.le)) D.branch.simple
  exact (h₁.pow 2).div (((continuousAt_const.sub (continuousAt_const.mul hZ)).pow 2).mul h₂) hn


structure EigenPath where
  p : ℝ → Parameter
  f : ℝ → ℝ → ℝ
  small : Tendsto p atTop (𝓝 0)
  valid : ∀ᶠ L in atTop, EigenData L (p L) (f L)

namespace EigenPath

variable (e : EigenPath) (D : Scattering)

def E (L : ℝ) := exterior (e.p L) (e.f L)
def ratio (L : ℝ) := tailRatio (e.p L) (D.C (e.p L)) (e.E L)
def normalized (L : ℝ) (w : ℂ) := e.ratio D L w / e.ratio D L 0
def x (L : ℝ) := (e.p L).1
def u (L : ℝ) := (e.p L).2

theorem x_limit : Tendsto e.x atTop (𝓝 0) :=
  (continuous_fst.tendsto (0 : Parameter)).comp e.small

theorem u_limit : Tendsto e.u atTop (𝓝 0) :=
  (continuous_snd.tendsto (0 : Parameter)).comp e.small

theorem x_pos : ∀ᶠ L in atTop, 0 < e.x L := e.valid.mono fun _ h => h.pos

theorem data : ∀ᶠ L in atTop, StripData (e.p L) (D.C (e.p L)) (D.Z (e.p L)) D.τ D.δ :=
  e.small.eventually D.good

theorem amp_limit : Tendsto (fun L => D.amp (e.p L)) atTop (𝓝 (D.amp 0)) :=
  D.amp_cont.tendsto.comp e.small

theorem pole_limit : Tendsto (fun L => D.Z (e.p L)) atTop (𝓝 D.z) :=
  D.branch.tendsto.comp e.small

theorem origin_lower : ∀ᶠ L in atTop, 1 / (6 * L ^ 2) ≤ ‖e.ratio D L 0‖ := by
  filter_upwards [e.valid, e.data D, eventually_gt_atTop (0 : ℝ)] with L h d hL
  have hm := h.ext_mean_lower d.sym
  have hc := d.fac.upper (show 0 ≤ (0 : ℂ).im by simp)
  rw [ratio, tailRatio_origin d.fac, norm_div, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (div_le_div₀ (abs_nonneg _)
    (hm.trans (le_abs_self _)) (norm_pos_iff.mpr (d.fac.ne (by simp : 0 ≤ (0 : ℂ).im))) hc)
  field_simp
  norm_num


theorem origin_ne : ∀ᶠ L in atTop, e.ratio D L 0 ≠ 0 := by
  filter_upwards [e.origin_lower D, eventually_gt_atTop (0 : ℝ)] with L h hL
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h)

include D in
theorem norm_E : ∀ᶠ L in atTop, (∫ x, ‖e.E L x‖) ≤ 8 := by
  filter_upwards [e.valid, e.data D] with L h d
  have hh := (h.ext_window d.sym).abs.mean_bound (by norm_num)
  simp only [sqNorm, sq_abs] at hh
  have h₂ := h.ext_bound d.sym d.kbound
  unfold E
  simp only [Real.norm_eq_abs]
  unfold sqNorm at h₂
  nlinarith

theorem ratio_lower_bound : ∀ᶠ L in atTop, ∀ w : ℂ, w.im ≤ 0 →
    ‖e.ratio D L w‖ ≤ 16 * (1 + ‖w‖) := by
  filter_upwards [e.valid, e.data D, e.norm_E D] with L h d hn
  intro w hw
  have hhat : ‖hat (e.E L) w‖ ≤ 8 :=
    ((h.ext_window d.sym).norm_hat_le (decays.neg hw)).trans hn
  refine (tailRatio_bound d.fac (e.E L) hw).trans ?_
  nlinarith [norm_nonneg w]

end EigenPath
end HeineShephard.Spectral

