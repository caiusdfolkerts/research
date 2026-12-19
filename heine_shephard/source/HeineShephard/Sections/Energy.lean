module

public import HeineShephard.Sections.Chord
public import HeineShephard.Arithmetic.Law

/-! # The two slope energies and translation by one -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

open HeineShephard.Arithmetic.Shear

def T (μ : Measure ℝ) := ∫ z : ℝ × ℝ, tent (z.1-z.2) ∂μ.prod μ

variable {μ ν ξ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]

def paired (μ ν : Measure ℝ) := ∫ z : ℝ × ℝ, |z.1-z.2| ∂μ.prod ν

theorem diff_integrable (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν) :
    Integrable (fun z => |z.1-z.2|) (μ.prod ν) :=
  ((hμ.comp_fst ν).sub (hν.comp_snd μ)).abs

theorem plus_integrable (hμ : Integrable (fun x => x) μ) (a : ℝ) :
    Integrable (fun x => x) (shift μ a) :=
  (integrable_map_measure (by fun_prop) (show Measurable (fun x => x+a) by fun_prop).aemeasurable).mpr
    (hμ.add (integrable_const _))

theorem shift_zero (μ : Measure ℝ) : shift μ 0 = μ := by
  simp [shift]

theorem paired_add_left (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν)
    (hξ : Integrable (fun x => x) ξ) :
    paired (μ+ν) ξ = paired μ ξ + paired ν ξ := by
  rw [paired,Measure.add_prod,integral_add_measure (diff_integrable hμ hξ)
    (diff_integrable hν hξ)]
  rfl

theorem paired_add_right (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν)
    (hξ : Integrable (fun x => x) ξ) :
    paired μ (ν+ξ) = paired μ ν + paired μ ξ := by
  rw [paired,Measure.prod_add,integral_add_measure (diff_integrable hμ hν)
    (diff_integrable hμ hξ)]
  rfl

theorem paired_shift (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    paired (shift μ a) (shift μ b) = ∫ z, |z.1-z.2+(a-b)| ∂μ.prod μ := by
  have ha : Measurable (fun x => x+a) := by fun_prop
  have hb : Measurable (fun x => x+b) := by fun_prop
  rw [paired,shift,shift,Measure.map_prod_map _ _ ha hb,
    integral_map (ha.prodMap hb).aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change |z.1+a - (z.2+b)| = |z.1-z.2+(a-b)|
  congr 1
  ring

/-- Polarization against a unit translate of the slope distribution. -/
theorem E_shift (hμ : Integrable (fun x => x) μ) :
    E (μ + shift μ 1) = 4 * E μ + 2 * T μ := by
  have hd : Integrable (fun z => z.1-z.2) (μ.prod μ) := (hμ.comp_fst μ).sub (hμ.comp_snd μ)
  have hp : Integrable (fun z => |z.1-z.2+1|) (μ.prod μ) := (hd.add (integrable_const _)).abs
  have hm : Integrable (fun z => |z.1-z.2-1|) (μ.prod μ) := (hd.sub (integrable_const _)).abs
  have h₁ := paired_shift μ 1 0
  have h₂ := paired_shift μ 0 1
  have h₃ := paired_shift μ 1 1
  simp only [shift_zero,sub_zero,zero_sub,← sub_eq_add_neg,sub_self,add_zero] at h₁ h₂ h₃
  have ht : T μ = (paired (shift μ 1) μ + paired μ (shift μ 1)) / 2 - E μ := by
    rw [h₁,h₂,T,E]
    simp_rw [tent_eq]
    have hh : Integrable (fun z => |z.1-z.2+1| + |z.1-z.2-1|) (μ.prod μ) := hp.add hm
    rw [integral_sub (hh.div_const 2) hd.abs,integral_div,integral_add hp hm]
  have hi := plus_integrable hμ 1
  change paired (μ + shift μ 1) (μ + shift μ 1) = _
  rw [paired_add_left hμ hi (integrable_add_measure.mpr ⟨hμ,hi⟩),paired_add_right hμ hμ hi,
    paired_add_right hi hμ hi,h₃,ht]
  change E μ + _ + (_ + E μ) = _
  ring

end HeineShephard.Sections
