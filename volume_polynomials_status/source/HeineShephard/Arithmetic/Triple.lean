module

public import HeineShephard.Arithmetic.Transport
public import VolumePolynomials.TrivariateMixedVolume

/-! Trilinear mixed volume normalized as the coefficient of three
distinct variables in dimension three. -/

@[expose] public section
noncomputable section

open Module VolumePolynomials MeasureTheory
open scoped Pointwise

namespace HeineShephard.Arithmetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def triple (A B C : ConvexBody E) : ℝ := 6 * mixedVolume3 volume A B C

theorem triple_nonneg (A B C : ConvexBody E) : 0 ≤ triple A B C :=
  mul_nonneg (by norm_num) (mixedVolume_nonnegative volume _)

theorem triple_swap (A B C : ConvexBody E) : triple A B C = triple B A C := by
  rw [triple, triple, mixedVolume3_swap_first]

theorem triple_flip (A B C : ConvexBody E) : triple A B C = triple A C B := by
  rw [triple, triple, mixedVolume3_swap_last]

theorem triple_cycle (A B C : ConvexBody E) : triple A B C = triple B C A := by
  rw [triple, triple, mixedVolume3_cycle volume A B C]

theorem triple_diag (hdim : finrank ℝ E = 3) (A : ConvexBody E) :
    triple A A A = 6 * volume.real (A : Set E) := by
  rw [triple, mixedVolume3_diagonal _ hdim]

theorem triple_translations (A B C : ConvexBody E) (x y z : E) :
    triple (translateBody x A) (translateBody y B) (translateBody z C) = triple A B C := by
  have h := mixedVolume_translate volume ![A,B,C] ![x,y,z]
  have he : (fun i : Fin 3 => translateBody (![x,y,z] i) (![A,B,C] i)) =
      ![translateBody x A, translateBody y B, translateBody z C] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  exact congrArg (fun r : ℝ => 6*r) h

@[simp] theorem triple_translate₁ (A B C : ConvexBody E) (x : E) :
    triple (translateBody x A) B C = triple A B C := by
  simpa using triple_translations A B C x 0 0

@[simp] theorem triple_translate₂ (A B C : ConvexBody E) (x : E) :
    triple A (translateBody x B) C = triple A B C := by
  simpa using triple_translations A B C 0 x 0

@[simp] theorem triple_translate₃ (A B C : ConvexBody E) (x : E) :
    triple A B (translateBody x C) = triple A B C := by
  simpa using triple_translations A B C 0 0 x

theorem triple_add₁ (A B C D : ConvexBody E) :
    triple (A+B) C D = triple A C D + triple B C D := by
  have h := mixedVolume_add volume ![A,C,D] 0 A B
  simp only [triple, mixedVolume3]
  simpa only [Matrix.vecCons, Fin.update_cons_zero, mul_add] using
    congrArg (fun r : ℝ => 6*r) h

theorem triple_add₂ (A B C D : ConvexBody E) :
    triple A (B+C) D = triple A B D + triple A C D := by
  rw [triple_swap, triple_add₁, triple_swap B, triple_swap C]

theorem triple_add₃ (A B C D : ConvexBody E) :
    triple A B (C+D) = triple A B C + triple A B D := by
  rw [triple_flip, triple_add₂, triple_flip A C, triple_flip A D]

@[simp] theorem triple_zero₁ (B C : ConvexBody E) : triple 0 B C = 0 := by
  have h := triple_add₁ 0 0 B C
  rw [add_zero] at h
  linarith

@[simp] theorem triple_zero₂ (A C : ConvexBody E) : triple A 0 C = 0 := by
  rw [triple_swap, triple_zero₁]

@[simp] theorem triple_zero₃ (A B : ConvexBody E) : triple A B 0 = 0 := by
  rw [triple_flip, triple_zero₂]

theorem triple_sum₁ {ι : Type*} (s : Finset ι) (K : ι → ConvexBody E) (B C : ConvexBody E) :
    triple (∑ i ∈ s, K i) B C = ∑ i ∈ s, triple (K i) B C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, triple_add₁, ih]

theorem triple_sum₂ {ι : Type*} (s : Finset ι) (A : ConvexBody E) (K : ι → ConvexBody E)
    (C : ConvexBody E) :
    triple A (∑ i ∈ s, K i) C = ∑ i ∈ s, triple A (K i) C := by
  rw [triple_swap, triple_sum₁]
  exact Finset.sum_congr rfl (fun i _ => triple_swap _ _ _)

theorem triple_sum₃ {ι : Type*} (s : Finset ι) (A B : ConvexBody E) (K : ι → ConvexBody E) :
    triple A B (∑ i ∈ s, K i) = ∑ i ∈ s, triple A B (K i) := by
  rw [triple_flip, triple_sum₂]
  exact Finset.sum_congr rfl (fun i _ => triple_flip _ _ _)

theorem triple_difference (hdim : finrank ℝ E = 3) (A B C : ConvexBody E) :
    triple A B C =
      volume.real ((A+B+C : ConvexBody E) : Set E) -
      volume.real ((A+B : ConvexBody E) : Set E) -
      volume.real ((A+C : ConvexBody E) : Set E) -
      volume.real ((B+C : ConvexBody E) : Set E) +
      volume.real (A : Set E) + volume.real (B : Set E) + volume.real (C : Set E) := by
  have h (K : ConvexBody E) : volume.real (K : Set E) = triple K K K / 6 := by
    rw [triple_diag hdim]; ring
  simp only [h, triple_add₁, triple_add₂, triple_add₃]
  simp only [triple_swap, triple_flip]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

theorem triple_map (hdim : finrank ℝ E = 3) (hdim' : finrank ℝ F = 3)
    (T : E →L[ℝ] F) {r : ℝ}
    (hT : ∀ K : ConvexBody E, volume.real (K : Set E) = r * volume.real (T '' (K : Set E)))
    (A B C : ConvexBody E) :
    triple A B C = r * triple (mapBody T A) (mapBody T B) (mapBody T C) := by
  rw [triple_difference hdim, triple_difference hdim']
  simp only [hT, ← mapBody_add, coe_mapBody]
  ring

theorem triple_frame (hdim : finrank ℝ E = 3) (T : E ≃L[ℝ] F) (A B C : ConvexBody E) :
    triple A B C = (LinearFrame.volumeFactor T : ℝ) *
      triple (mapBody T.toContinuousLinearMap A) (mapBody T.toContinuousLinearMap B)
        (mapBody T.toContinuousLinearMap C) :=
  triple_map hdim (T.toLinearEquiv.finrank_eq.symm.trans hdim) _
    (fun _ => LinearFrame.realVolume_eq_factor_mul_image T _) _ _ _

end HeineShephard.Arithmetic
