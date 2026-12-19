module

public import HeineShephard.Arithmetic.IntegerLaw
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The real-law variational problem

The law cost is the expectation of the sum of the two kernels for
two independent draws. We identify this expectation explicitly for
arbitrary finitely supported probabilities.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace HeineShephard.Arithmetic.Shear

def pairCost (l : ℝ) (x : ℝ × ℝ) := tent (x.1-x.2) + l * |x.1-x.2|

def lawCost (l : ℝ) (μ : Measure ℝ) := ∫ x, pairCost l x ∂μ.prod μ

variable {l : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem pairCost_integrable (hμ : Integrable (fun x => x) μ) (l : ℝ) :
    Integrable (pairCost l) (μ.prod μ) := by
  have hd : Integrable (fun x : ℝ × ℝ => |x.1-x.2|) (μ.prod μ) := ((hμ.comp_fst μ).sub (hμ.comp_snd μ)).abs
  exact (((integrable_const (1:ℝ)).sub hd).sup (integrable_const 0)).add (hd.const_mul l)

theorem lawCost_formula (hμ : Integrable (fun x => x) μ) (l : ℝ) :
    lawCost l μ = (∫ x, tent (x.1-x.2) ∂μ.prod μ) + l * ∫ x, |x.1-x.2| ∂μ.prod μ := by
  have hd : Integrable (fun x : ℝ × ℝ => |x.1-x.2|) (μ.prod μ) := ((hμ.comp_fst μ).sub (hμ.comp_snd μ)).abs
  rw [lawCost,← integral_const_mul,← integral_add _ (hd.const_mul l)]
  · rfl
  exact ((integrable_const (1:ℝ)).sub hd).sup (integrable_const 0)

variable {ι : Type} [Fintype ι] {w t : ι → ℝ}

def atomic (w t : ι → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (t i)

theorem Law.atomic_probability (h : Law w) (t : ι → ℝ) :
    IsProbabilityMeasure (atomic w t) := by
  constructor
  simp only [atomic,sum_apply,smul_apply,Measure.dirac_apply_of_mem
    (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h.1 i),h.2,ENNReal.ofReal_one]

theorem atomic_integrable (f : ℝ → ℝ) : Integrable f (atomic w t) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

theorem Law.atomic_integral (h : Law w) (t : ι → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂atomic w t = ∑ i, w i * f (t i) := by
  rw [atomic,integral_finsetSum_measure (integrable_finsetSum_measure.mp (atomic_integrable _))]
  apply sum_congr rfl
  intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h.1 i),smul_eq_mul]

theorem Law.atomic_price (h : Law w) (t : ι → ℝ) (l : ℝ) :
    lawCost l (atomic w t) = collision w t + l * energy w t := by
  let := h.atomic_probability t
  have hp : Integrable (pairCost l) ((atomic w t).prod (atomic w t)) :=
    pairCost_integrable (atomic_integrable _) _
  rw [lawCost,integral_prod _ hp,h.atomic_integral]
  simp only [h.atomic_integral,collision,energy,spacing,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold pairCost
  ring

end HeineShephard.Arithmetic.Shear
