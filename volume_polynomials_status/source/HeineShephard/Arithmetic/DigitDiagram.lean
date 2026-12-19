module

public import HeineShephard.Arithmetic.Slide
public import HeineShephard.Arithmetic.FiniteCriterion

/-! The numerical table for four digits and six states. -/

@[expose] public section
noncomputable section
open VolumePolynomials MixedVolume MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.Six

abbrev Variables := Label State Letter

def coordinates : Fin 17 ≃ Variables :=
  (Fintype.equivFinOfCardEq (by rw [Label.card]; simp)).symm

def numerical (e : Program) : Diagram State Letter ℚ where
  q := 5
  label := number
  height := heightQ e
  mix := areaQ e
  breadth := widthQ e
  cross := crossQ e

def target (e : Program) : Diagram State Letter ℝ where
  q := 5
  label := digit
  height i := heightQ e i
  mix i j := areaQ e i j
  breadth a i := widthQ e a i
  cross i a j := crossQ e i a j

theorem numerical_cast (e : Program) (i j k : Variables) :
    ((numerical e).table i j k : ℝ) = (target e).table i j k := by
  cases i <;> cases j <;> cases k <;> simp [Diagram.table,numerical,target]

theorem numerical_primrec (i j k : Variables) :
    RationalPrimrec (fun e => (numerical e).table i j k) := by
  cases i <;> cases j <;> cases k <;>
    simp only [Diagram.table,numerical] <;> first
      | exact const _
      | exact areaQ_primrec _ _
      | exact crossQ_primrec _ _ _
      | exact widthQ_primrec _ _
      | exact (areaQ_primrec _ _).mul (heightQ_primrec _)
      | exact (const _).mul (areaQ_primrec _ _)
      | exact (const _).mul (heightQ_primrec _)
      | exact (const _).mul ((const _).mul (heightQ_primrec _))

theorem target_symm {e : Program} (hv : Valid e) (i j : State) :
    (target e).mix i j = (target e).mix j i := by
  obtain ⟨-,-,-,-,h,-⟩ := hv
  exact congrArg (fun q : ℚ => (q : ℝ)) (h i j)

theorem target_area {e : Program} (hv : Valid e) : 0 < (target e).mix anchor anchor :=
  Rat.cast_pos.mpr hv.1

theorem target_height {e : Program} (hv : Valid e) : 0 < (target e).height anchor :=
  Rat.cast_pos.mpr hv.2.1

theorem target_data {e : Program} (hv : Valid e) (Z : State → K2) :
    (target e).Data Z ↔ MixedData e Z := by
  have hw (a : Letter) : detDir (-(target e).label a,1-(target e).q) = normal a := by
    apply ContinuousLinearMap.ext
    intro x
    simp [target]
    ring
  constructor
  · intro h
    refine ⟨linear_of_known hv h.h ?_, h.m, ?_⟩
    · intro a i
      have h' := h.w a i
      rw [hw] at h'
      exact h'
    · intro i a j
      rw [image, branch_tilt]
      exact h.x i a j
  · intro h
    refine ⟨h.h,h.area,?_,?_⟩
    · intro a i
      rw [hw]
      exact h.w a i
    · intro i a j
      have h' := h.cross i a j
      rw [image, branch_tilt] at h'
      exact h'

end HeineShephard.Arithmetic.Six
