module

public import HeineShephard.Arithmetic.General.Criterion

/-! # The rational cubic table with two states per index and one reference per letter -/

@[expose] public section
noncomputable section
open VolumePolynomials MixedVolume MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

abbrev Variables (s m : ℕ) := Label (State m) (Letter s)
abbrev size (s m : ℕ) : ℕ := 2 * (m+2) + (s+3) + 1

def coordinates : Fin (size s m) ≃ Variables s m :=
  (Fintype.equivFinOfCardEq (by rw [Label.card]; simp [State,Letter,size])).symm

def numerical (e : Program s m) : Diagram (State m) (Letter s) ℚ where
  q := qQ s
  label := number
  height := heightQ e
  mix := areaQ e
  breadth := widthQ e
  cross := crossQ e

def target (e : Program s m) : Diagram (State m) (Letter s) ℝ where
  q := General.q s
  label := digit
  height i := heightQ e i
  mix i j := areaQ e i j
  breadth a i := widthQ e a i
  cross i a j := crossQ e i a j

theorem numerical_cast (e : Program s m) (i j k : Variables s m) :
    ((numerical e).table i j k : ℝ) = (target e).table i j k := by
  cases i <;> cases j <;> cases k <;> simp [Diagram.table,numerical,target]

theorem numerical_primrec (i j k : Variables s m) :
    RationalPrimrec (fun e : Program s m => (numerical e).table i j k) := by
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

theorem target_symm {e : Program s m} (hv : Valid e) (i j : State m) :
    (target e).mix i j = (target e).mix j i := by
  obtain ⟨-,-,-,-,h,-⟩ := hv
  exact congrArg (fun q : ℚ => (q : ℝ)) (h i j)

theorem target_area {e : Program s m} (hv : Valid e) : 0 < (target e).mix (anchor e) (anchor e) :=
  Rat.cast_pos.mpr hv.1

theorem target_height {e : Program s m} (hv : Valid e) : 0 < (target e).height (anchor e) :=
  Rat.cast_pos.mpr hv.2.1

theorem target_data {e : Program s m} (hv : Valid e) (Z : State m → K2) :
    (target e).Data Z ↔ MixedData e Z := by
  have hw (a : Letter s) : detDir (-(target e).label a,1-(target e).q) = normal a := by
    apply ContinuousLinearMap.ext
    intro x
    simp [target, q]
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

end HeineShephard.Arithmetic.General
