module

public import HeineShephard.Analysis.Contour
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The real scattering phase

The quotient on the real axis has modulus one. It equals one at zero
frequency for every nearby profile. A single logarithm near one yields
a real analytic phase with no choice of a phase modulo a period.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open Complex MeasureTheory Filter Set
open scoped Topology Real ComplexConjugate

def phaseRatio (p : Parameter) (C : ℂ → ℂ) : ℂ :=
  (1 + I * p.1) * C p.1 / ((1 - I * p.1) * C (-p.1))

def phase (C : Parameter → ℂ → ℂ) (p : Parameter) :=
  (Complex.log (phaseRatio p (C p))).im

def cis (x : ℝ) := Complex.exp (x * I)

@[simp] theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := by simp [cis]

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  rw [cis, Complex.ofReal_add, add_mul, Complex.exp_add, cis, cis]

theorem cis_sub_pi (x : ℝ) : cis (x - π) = -cis x := by
  rw [cis, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, cis]
  ring

variable {p : Parameter} {C : Parameter → ℂ → ℂ}

theorem IsFactor.neg_real {c : ℂ → ℂ} (hc : IsFactor p c) (t : ℝ) :
    c (-t) = conj (c t) := by simpa using hc.reality (t : ℂ)

theorem phaseRatio_norm {c : ℂ → ℂ} (hc : IsFactor p c) : ‖phaseRatio p c‖ = 1 := by
  have h : (1 - I * p.1) * c (-p.1) = conj ((1 + I * p.1) * c p.1) := by
    rw [hc.neg_real, map_mul, map_add, map_one, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, sub_eq_add_neg]
  have hn : (1 - I * p.1) * c (-p.1) ≠ 0 :=
    mul_ne_zero (minu_ne (by simp)) (hc.ne (by simp))
  rw [h] at hn
  rw [phaseRatio, h, norm_div, RCLike.norm_conj, div_self]
  exact norm_ne_zero_iff.mpr (fun e => hn (by rw [e, map_zero]))

theorem phaseRatio_zero {h : H} {c : ℂ → ℂ} (hc : IsFactor (0, h) c) :
    phaseRatio (0, h) c = 1 := by
  simp [phaseRatio, hc.ne (show 0 ≤ (0 : ℂ).im by simp)]

theorem phase_zero {h : H} (hc : IsFactor (0, h) (C (0, h))) : phase C (0, h) = 0 := by
  rw [phase, phaseRatio_zero hc, Complex.log_one, Complex.zero_im]


theorem phase_analytic (hc : Factorization C) : AnalyticAt ℝ (phase C) 0 := by
  have hv : IsFactor ((0 : ℝ), (0 : H)) (C 0) := hc.valid.self_of_nhds
  have ang : AnalyticAt ℝ (fun p : Parameter => (p.1 : ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt _).comp analyticAt_fst
  have hp := hc.analytic.comp_of_eq (analyticAt_id.prod ang) (by simp)
  have hm := hc.analytic.comp_of_eq (analyticAt_id.prod ang.neg) (by simp)
  have ha : AnalyticAt ℝ (fun p => phaseRatio p (C p)) 0 := by
    have hn : (1 - I * (0 : Parameter).1) * C 0 (-(0 : Parameter).1) ≠ 0 :=
      mul_ne_zero (minu_ne (by simp)) (hv.ne (by simp))
    exact ((analyticAt_const.add (analyticAt_const.mul ang)).mul hp).div
      ((analyticAt_const.sub (analyticAt_const.mul ang)).mul hm) hn
  have hl : AnalyticAt ℝ Complex.log (phaseRatio 0 (C 0)) := by
    rw [show phaseRatio 0 (C 0) = 1 from phaseRatio_zero hv]
    exact (analyticAt_clog Complex.one_mem_slitPlane).restrictScalars
  exact (Complex.imCLM.analyticAt _).comp (hl.comp_of_eq ha rfl)

theorem phase_cis (hc : IsFactor p (C p)) : cis (phase C p) = phaseRatio p (C p) := by
  let z := phaseRatio p (C p)
  have hn : ‖z‖ = 1 := phaseRatio_norm hc
  have hv : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have he := Complex.re_add_im (Complex.log z)
  rw [Complex.log_re, hn, Real.log_one, Complex.ofReal_zero, zero_add] at he
  exact (congrArg Complex.exp he).trans (Complex.exp_log hv)

def mismatch (C : Parameter → ℂ → ℂ) (L : ℝ) (p : Parameter) :=
  L * p.1 + phase C p - π

theorem at_frequency {L : ℝ} {f : ℝ → ℝ} (h : EigenData L p f) (s : SymbolLaws) :
    hat (exterior p f) p.1 = -(traveling L p.1 * hat (exterior p f) (-p.1)) := by
  have hn : (symbol p.2 p.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h.positive.ne'
  have he := h.transform s p.1
  rw [denom, s.real, div_self hn, sub_self, zero_mul, eq_comm, sub_eq_zero,
    neg_eq_iff_eq_neg] at he
  exact he


theorem phase_equation {L : ℝ} {f : ℝ → ℝ} (h : EigenData L p f) (s : SymbolLaws)
    (hc : IsFactor p (C p)) :
    tailRatio p (C p) (exterior p f) p.1 =
      cis (mismatch C L p) * tailRatio p (C p) (exterior p f) (-p.1) := by
  have he : cis (L * p.1) = traveling L p.1 := by
    rw [cis, traveling, Complex.ofReal_mul]
    congr 1
    ring
  rw [mismatch, cis_sub_pi, cis_add, he, phase_cis hc, phaseRatio,
    tailRatio_lower hc _ (by simp), tailRatio_lower hc _ (by simp),
    at_frequency h s, neg_neg, mul_neg I, ← sub_eq_add_neg]
  have h₁ : C p p.1 ≠ 0 := hc.ne (by simp)
  have h₂ : C p (-p.1) ≠ 0 := hc.ne (by simp)
  have h₃ : 1 - I * p.1 ≠ 0 := minu_ne (by simp)
  field_simp

theorem tailRatio_mirror {c : ℂ → ℂ} (hc : IsFactor p c) (E : ℝ → ℝ)
    {w : ℂ} (hw : w.im ≤ 0) :
    tailRatio p c E (-conj w) = conj (tailRatio p c E w) := by
  have he := hc.reality (-w)
  rw [map_neg, neg_neg] at he
  rw [tailRatio_lower hc _ (by simpa), tailRatio_lower hc _ hw, neg_neg, he, hat_neg_conj,
    map_div₀, map_mul, map_add, map_one, map_mul, Complex.conj_I, neg_mul, mul_neg]

theorem tailRatio_origin {c : ℂ → ℂ} (hc : IsFactor p c) (E : ℝ → ℝ) :
    tailRatio p c E 0 = ↑(∫ t, E t) / c 0 := by
  rw [tailRatio_lower hc _ (by simp), Factor.hat_zero]
  simp

end HeineShephard.Spectral

