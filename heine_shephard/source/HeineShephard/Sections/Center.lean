module

public import HeineShephard.Sections.Shear
public import HeineShephard.Arithmetic.Zonoid

/-! # Slope laws of the centered Minkowski integral -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

open HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

open HeineShephard.Arithmetic.Shear

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : K2}

def price (s x : ℝ) := (|s-x| + s) / 2

def potential (μ : Measure ℝ) (s : ℝ) := ∫ x, price s x ∂μ

theorem integrable_price (hμ : Integrable (fun x => x) μ) (s : ℝ) : Integrable (price s) μ :=
  (((integrable_const s).sub hμ).abs.add (integrable_const s)).div_const 2

theorem price_bound {s t : ℝ} (hst : s < t) (x : ℝ) :
    (Iio s).indicator (fun _ => t-s) x ≤ price t x - price s x ∧
    price t x - price s x ≤ (Iic t).indicator (fun _ => t-s) x := by
  rcases lt_or_ge x s with hx|hx
  · rw [indicator_of_mem (show x ∈ Iio s from hx),
      indicator_of_mem (show x ∈ Iic t from (hx.trans hst).le),price,price,
      abs_of_nonneg (sub_nonneg.mpr (hx.trans hst).le),abs_of_nonneg (sub_nonneg.mpr hx.le)]
    constructor <;> linarith
  rw [indicator_of_notMem (show x ∉ Iio s from not_lt.mpr hx),price,price,
    abs_of_nonpos (sub_nonpos.mpr hx)]
  rcases le_or_gt x t with hy|hy
  · rw [indicator_of_mem (show x ∈ Iic t from hy),abs_of_nonneg (sub_nonneg.mpr hy)]
    constructor <;> linarith
  rw [indicator_of_notMem (show x ∉ Iic t from not_le.mpr hy),abs_of_nonpos (sub_nonpos.mpr hy.le)]
  constructor <;> linarith

theorem potential_tracks (hμ : Integrable (fun x => x) μ) : Tracks μ (potential μ) := by
  intro s t hst
  have hi : Integrable (fun x => price t x - price s x) μ :=
    (integrable_price hμ t).sub (integrable_price hμ s)
  have h₁ := integral_mono ((integrable_const (t-s)).indicator measurableSet_Iio) hi
    (fun x => (price_bound hst x).1)
  have h₂ := integral_mono hi ((integrable_const (t-s)).indicator measurableSet_Iic)
    (fun x => (price_bound hst x).2)
  rw [integral_indicator_const _ measurableSet_Iio,smul_eq_mul] at h₁
  rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul] at h₂
  rw [potential,potential,← integral_sub (integrable_price hμ _) (integrable_price hμ _)]
  exact ⟨h₁,h₂⟩

/-- Support function of the Minkowski integral of the centered
segments with generators (x,1). -/
def Centered (K : K2) (μ : Measure ℝ) : Prop :=
  ∀ l : L2, support K l = ∫ x, |l (x,1)|/2 ∂μ

omit [IsProbabilityMeasure μ] in
theorem Centered.turn (h : Centered K μ) : Centered (turn K) μ := by
  intro l
  rw [turn_support,h]
  simp

theorem Centered.bottom_eq (h : Centered K μ) : bottom K = -(1/2) := by
  rw [bottom,h]
  norm_num

theorem Centered.height (h : Centered K μ) : ht K = 1 := by
  rw [ht,breadth,h,h]
  norm_num

theorem Centered.potential (h : Centered K μ) (hμ : Integrable (fun x => x) μ) :
    profile K = Sections.potential μ := by
  funext s
  rw [profile,h,h.bottom_eq,Sections.potential]
  simp only [direction_apply,mul_one,price]
  have ha : Integrable (fun x => |s-x|) μ := ((integrable_const s).sub hμ).abs
  rw [integral_div,integral_div,integral_add ha (integrable_const _)]
  simp
  ring

theorem Centered.left (h : Centered K μ) (hμ : Integrable (fun x => x) μ) : leftLaw K = μ := by
  have hc := left_tracks (K := K) (by rw [h.height]; norm_num)
  rw [h.potential hμ] at hc
  exact hc.unique (potential_tracks hμ)

theorem Centered.right (h : Centered K μ) (hμ : Integrable (fun x => x) μ) : rightLaw K = μ := by
  rw [right_eq_left_turn]
  exact h.turn.left hμ

/-- The actual slope laws, including atoms, for the centered integral
of any probability distribution of finite first moment. -/
theorem centered_realization (hμ : Integrable (fun x => x) μ) :
    ∃ K : K2, Centered K μ ∧ ht K = 1 ∧ leftLaw K = μ ∧ rightLaw K = μ ∧ faceLength K = 0 := by
  obtain ⟨K,hK,hs,ha,-⟩ := centered_integral hμ
  have h : Centered K μ := hs
  refine ⟨K,h,hK,h.left hμ,h.right hμ,?_⟩
  have hc := area_formula (K := K) (by rw [hK]; norm_num)
  rw [h.left hμ,h.right hμ,hK,E] at hc
  linarith

end HeineShephard.Sections
