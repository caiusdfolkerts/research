module

public import HeineShephard.Sections.Center

/-! # Horizontal-section identities in §6 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

open HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

open HeineShephard.Arithmetic.Shear

variable {K : K2}

/-- Horizontal sections at heights measured from the lower support line.
Both endpoints have ordinary derivatives almost everywhere for uniform
height. Their pushforwards are probability measures with finite first moment. -/
theorem horizontal_sections (hK : ht K = 1) :
    let m := volume.restrict (Icc (0:ℝ) 1)
    let μ₁ := m.map (deriv (lower K))
    let μ₂ := m.map (deriv (upper K))
    (∀ y ∈ Icc (0:ℝ) 1, {x : ℝ | (x,bottom K+y) ∈ K} = Icc (lower K y) (upper K y)) ∧
    (∀ᵐ y ∂m, DifferentiableAt ℝ (lower K) y ∧ DifferentiableAt ℝ (upper K) y) ∧
    IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
    Integrable (fun x => x) μ₁ ∧ Integrable (fun x => x) μ₂ := by
  have hp : 0 < ht K := by rw [hK]; norm_num
  have h₁ := (lower_curve hp).ae_diff
  have h₂ := upper_ae hp
  have h₃ := left_moment hp
  have h₄ := right_moment hp
  unfold leftLaw at h₃
  unfold rightLaw at h₄
  rw [hK] at h₁ h₂ h₃ h₄
  exact ⟨fun y hy => level_eq (by rwa [hK]),h₁.and h₂,slopes_probability _,
    slopes_probability _,h₃,h₄⟩

/-- The displayed area and shear identities of §6, with the two
horizontal support-face lengths and the pushforwards of the actual
derivatives. No interior or smoothness hypothesis is needed. -/
theorem identities (hK : ht K = 1) :
    let μ₁ := (volume.restrict (Icc (0:ℝ) 1)).map (deriv (lower K))
    let μ₂ := (volume.restrict (Icc (0:ℝ) 1)).map (deriv (upper K))
    let ℓ := volume.real {x : ℝ | (x,-support K (-yAxis)) ∈ K} +
             volume.real {x : ℝ | (x,support K yAxis) ∈ K}
    area K = (E μ₁ + E μ₂) / 4 + ℓ / 2 ∧
    mixed K - area K = (T μ₁ + T μ₂) / 4 := by
  have hp : 0 < ht K := by rw [hK]; norm_num
  have ha := area_formula hp
  have hm := mixed_formula hp
  unfold leftLaw rightLaw at ha hm
  rw [hK,one_mul,faceLength_support] at ha
  rw [hK] at hm
  exact ⟨ha,hm⟩

/-- The centered segment integral realizes the prescribed law on both
sides of one height-one body, with zero horizontal face length. -/
theorem realize_law {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) :
    ∃ K : K2, ht K = 1 ∧ (∀ l : L2, support K l = ∫ x, |l (x,1)|/2 ∂μ) ∧
      (volume.restrict (Icc (0:ℝ) 1)).map (deriv (lower K)) = μ ∧
      (volume.restrict (Icc (0:ℝ) 1)).map (deriv (upper K)) = μ ∧
      volume.real {x : ℝ | (x,-support K (-yAxis)) ∈ K} +
        volume.real {x : ℝ | (x,support K yAxis) ∈ K} = 0 := by
  obtain ⟨K,hs,hK,hl,hr,hf⟩ := centered_realization hμ
  unfold leftLaw at hl
  unfold rightLaw at hr
  rw [hK] at hl hr
  rw [faceLength_support] at hf
  exact ⟨K,hK,hs,hl,hr,hf⟩

theorem faceLength_nonnegative (K : K2) : 0 ≤ faceLength K :=
  add_nonneg measureReal_nonneg measureReal_nonneg

theorem left_probability (hK : ht K = 1) : IsProbabilityMeasure (leftLaw K) := by
  rw [leftLaw,hK]
  infer_instance

theorem right_probability (hK : ht K = 1) : IsProbabilityMeasure (rightLaw K) := by
  rw [rightLaw,hK]
  infer_instance

/-- The support values determine one centered body. Consequently the
vanishing of the horizontal faces holds for every such realization. -/
theorem Centered.zero_faces {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : Centered K μ) (hμ : Integrable (fun x => x) μ) : faceLength K = 0 := by
  obtain ⟨P,he,-,-,-,hp⟩ := centered_realization hμ
  have hk : K = P := MixedVolume.SeriesSupport.ext K P (fun l => (hs l).trans (he l).symm)
  rwa [hk]

/-- Exact cost reduction for every normalized body. -/
theorem cost_identity (hK : ht K = 1) (l : ℝ) :
    cost l K = (lawCost l (leftLaw K) + lawCost l (rightLaw K)) / 4 + l * faceLength K / 2 := by
  let := left_probability hK
  let := right_probability hK
  have hp : 0 < ht K := by rw [hK]; norm_num
  have ha := area_formula hp
  rw [hK,one_mul] at ha
  have h₁ : lawCost l (leftLaw K) = T (leftLaw K) + l * E (leftLaw K) :=
    lawCost_formula (left_moment hp) l
  have h₂ : lawCost l (rightLaw K) = T (rightLaw K) + l * E (rightLaw K) :=
    lawCost_formula (right_moment hp) l
  rw [h₁,h₂,cost,mixed_formula hp,ha]
  ring

/-- Equality at positive price forces both derivative laws to minimize
the real-law objective, and both horizontal faces to have length zero. -/
theorem cost_minimum_iff (hK : ht K = 1) {l : ℝ} (hl : 0 < l) :
    cost l K = g l ↔
      lawCost l (leftLaw K) = 2 * g l ∧ lawCost l (rightLaw K) = 2 * g l ∧ faceLength K = 0 := by
  let := left_probability hK
  let := right_probability hK
  have hp : 0 < ht K := by rw [hK]; norm_num
  rw [cost_identity hK]
  constructor
  · intro he
    have h₁ := lawCost_lower hl (left_moment hp)
    have h₂ := lawCost_lower hl (right_moment hp)
    have h₃ := mul_nonneg hl.le (faceLength_nonnegative K)
    refine ⟨by linarith,by linarith,?_⟩
    exact (mul_eq_zero.mp (show l * faceLength K = 0 by linarith)).resolve_left hl.ne'
  · rintro ⟨h₁,h₂,h₃⟩
    rw [h₁,h₂,h₃]
    ring

end HeineShephard.Sections
