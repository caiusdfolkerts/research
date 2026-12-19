module

public import HeineShephard.Analysis.Inputs
public import HeineShephard.Analysis.Roots
public import PaperLib.Analysis.Calculus.AnalyticImplicit
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # The base multiplier and its derivatives -/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral
open Filter Set
open scoped Topology Real ComplexConjugate

def BaseTransform : Prop :=
  ∀ w : ℂ, w ≠ 0 → hat (kernel 0) w = 2 * (Complex.sin w / w)^2

def energy (p : Parameter) : ℝ := symbol p.2 p.1

theorem symbol_even (s : SymbolLaws) (h : H) (x : ℝ) : symbol h (-x) = symbol h x := by
  unfold symbol
  rw [Complex.ofReal_neg, s.even]

theorem energy_zero (s : SymbolLaws) : energy 0 = 2 := s.mean 0

theorem energy_analytic (s : SymbolLaws) : AnalyticAt ℝ energy 0 := by
  have e : AnalyticAt ℝ (fun p : Parameter => (p.2, (p.1 : ℂ))) 0 :=
    analyticAt_snd.prod (Complex.ofRealCLM.analyticAt _ |>.comp analyticAt_fst)
  have a := (s.analytic 0).comp_of_eq e (by simp)
  exact (Complex.reCLM.analyticAt _).comp a

theorem energy_pos (s : SymbolLaws) : ∀ᶠ p in 𝓝 (0 : Parameter), 1 < energy p :=
  (energy_analytic s).continuousAt.eventually (lt_mem_nhds (by rw [energy_zero s]; norm_num))

theorem denom_analytic (s : SymbolLaws) (w : ℂ) :
    AnalyticAt ℝ (fun x : Parameter × ℂ => denom x.1 x.2) (0, w) := by
  have e : AnalyticAt ℝ (fun x : Parameter × ℂ => (x.1.2, x.2)) (0, w) :=
    (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
  have d : AnalyticAt ℝ (fun x : Parameter × ℂ => (energy x.1 : ℂ)) (0, w) :=
    (Complex.ofRealCLM.analyticAt _).comp ((energy_analytic s).comp_of_eq
      (analyticAt_fst (p := ((0 : Parameter), w))) rfl)
  have n := (s.analytic w).comp_of_eq e rfl
  exact analyticAt_const.sub (n.div d (by simp [s.mean]))

theorem denom_entire (s : SymbolLaws) (p : Parameter) : Differentiable ℂ (denom p) :=
  (differentiable_const (1 : ℂ)).sub ((s.entire p.2).div_const _)

theorem denom_even (s : SymbolLaws) (p : Parameter) (w : ℂ) :
    denom p (-w) = denom p w := by
  rw [denom, denom, s.even]

theorem symbol_deriv_zero (s : SymbolLaws) (h : H) : deriv (symbol h) 0 = 0 := by
  have e := iteratedDeriv_comp_neg 1 (symbol h) 0
  simp only [symbol_even s, iteratedDeriv_one, pow_one, neg_zero, smul_eq_mul] at e
  linarith


theorem symbol_zero_mul (b : BaseTransform) :
    (fun t : ℝ => t ^ 2 * symbol 0 t) = (fun t : ℝ => 2 * (Real.sin t * Real.sin t)) := by
  ext t
  by_cases ht : t = 0
  · simp [ht]
  have eq : hat (kernel 0) t = ↑(2 * (Real.sin t / t) ^ 2 : ℝ) := by
    rw [b t (Complex.ofReal_ne_zero.mpr ht)]
    push_cast
    rfl
  rw [symbol, eq, Complex.ofReal_re]
  field_simp

theorem symbol_second (s : SymbolLaws) (b : BaseTransform) :
    deriv (deriv (symbol 0)) 0 = -(4 : ℝ) / 3 := by
  have ha : AnalyticAt ℝ (symbol 0) 0 := (energy_analytic s).curry_left
  have hi : ContDiffAt ℝ (↑(4 : ℕ)) (fun t : ℝ => t ^ 2) 0 := by fun_prop
  have hs : ContDiffAt ℝ (↑(4 : ℕ)) Real.sin 0 := Real.contDiff_sin.contDiffAt
  have he := congrArg (fun f : ℝ → ℝ => iteratedDeriv 4 f 0) (symbol_zero_mul b)
  rw [iteratedDeriv_fun_mul hi ha.contDiffAt, iteratedDeriv_const_mul _ (hs.mul hs),
    iteratedDeriv_fun_mul hs hs] at he
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_fun_pow_zero,
    iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Real.deriv_sin,
    Real.deriv_cos] at he
  linarith


end HeineShephard.Spectral
