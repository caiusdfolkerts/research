module

public import HeineShephard.Arithmetic.General.Determinants
public import HeineShephard.Arithmetic.General.PrintedCubic
public import HeineShephard.Sign.Single

/-!
# Reading off the positive-body cubic from the finite sign calculations

Every diagram entry is given by an explicit rational one- or two-tape
calculation. We identify those values with the actual volumes of the
original bodies before the linear substitution.
-/

@[expose] public section
noncomputable section
open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding

namespace HeineShephard.Arithmetic.General.Printed

variable {s m : ℕ}

def integerDigit (a : Letter s) : ℤ := a.val + 1
def integerR (s : ℕ) : ℤ := s + 3
def integerQ (s : ℕ) : ℤ := integerR s + 1

@[simp] theorem cast_integerDigit (a : Letter s) :
    (integerDigit a : ℝ) = digit a := by simp [integerDigit,digit]

@[simp] theorem cast_integerR (s : ℕ) : (integerR s : ℝ) = r s := by
  simp [integerR,r]

@[simp] theorem cast_integerQ (s : ℕ) : (integerQ s : ℝ) = q s := by
  simp [integerQ,q]

variable (e : Program s m) (h : StrictRow e)

/-- Use the adjusted row p on each tape, with all words admissible. -/
def tapes : HeineShephard.Sign.Source s m :=
  ⟨normalizedCode e,(normalized_strict e h).toStochastic,rho e,rho_pos e,small e⟩

theorem tapes_mass (i : State m) (w : Word s) :
    (tapes e h).mass i w = atom e i w := rfl

def signDiagram : Diagram (State m) (Letter s) ℚ where
  q := qQ s
  label := number
  height i := (tapes e h).single 1 0 i
  mix i j := (tapes e h).total 0 1 (-1) i j
  breadth a i := (tapes e h).single (-integerDigit a) (integerR s) i
  cross i a j := (tapes e h).total (-integerDigit a) (integerQ s) (-1) i j

def realDiagram {σ τ : Type} (D : Diagram σ τ ℚ) : Diagram σ τ ℝ where
  q := D.q
  label a := D.label a
  height i := D.height i
  mix i j := D.mix i j
  breadth a i := D.breadth a i
  cross i a j := D.cross i a j

theorem real_table {σ τ : Type} (D : Diagram σ τ ℚ) (i j k : Label σ τ) :
    (D.table i j k : ℝ) = (realDiagram D).table i j k := by
  cases i <;> cases j <;> cases k <;> simp [Diagram.table,realDiagram]

variable [Proper e]

theorem sign_height (i : State m) :
    ((signDiagram e h).height i : ℝ) = ht (K e i) := by
  apply HasSum.unique _ (height_sum e h i)
  simpa only [Int.cast_one,Int.cast_zero,zero_mul,add_zero,abs_one,one_mul,
    tapes_mass,signDiagram] using (tapes e h).single_abs 1 0 i

theorem sign_mix (i j : State m) :
    ((signDiagram e h).mix i j : ℝ) = polar (K e i) (K e j) := by
  apply HasSum.unique _ (mix_sum e h i j)
  simpa only [Int.cast_one,Int.cast_zero,Int.cast_neg,zero_add,one_mul,neg_mul,
    ← sub_eq_add_neg,tapes_mass,signDiagram] using (tapes e h).absolute_sum 0 1 (-1) i j

theorem sign_width (a : Letter s) (i : State m) :
    ((signDiagram e h).breadth a i : ℝ) = W (K e i) a := by
  apply HasSum.unique _ (width_sum e h a i)
  simpa only [Int.cast_neg,cast_integerR,cast_integerDigit,tapes_mass,signDiagram]
    using (tapes e h).single_abs (-integerDigit a) (integerR s) i

theorem sign_cross (i : State m) (a : Letter s) (j : State m) :
    ((signDiagram e h).cross i a j : ℝ) = polar (K e i) (image a (K e j)) := by
  apply HasSum.unique _ (cross_sum e h i a j)
  simpa only [Int.cast_neg,Int.cast_one,cast_integerQ,cast_integerDigit,neg_mul,one_mul,
    ← sub_eq_add_neg,tapes_mass,signDiagram]
    using (tapes e h).absolute_sum (-integerDigit a) (integerQ s) (-1) i j

theorem sign_data : (realDiagram (signDiagram e h)).Data (K e) := by
  refine ⟨sign_height e h,sign_mix e h,?_,?_⟩
  · intro a i
    have hw : detDir (-(realDiagram (signDiagram e h)).label a,
        1-(realDiagram (signDiagram e h)).q) = normal a := by
      apply ContinuousLinearMap.ext
      intro x
      simp [realDiagram,signDiagram,q]
      ring
    rw [hw]
    exact sign_width e h a i
  · intro i a j
    have hc := sign_cross e h i a j
    rw [image,branch_tilt] at hc
    simpa only [realDiagram,signDiagram,number_cast,qQ_cast] using hc

theorem sign_table (i j k : Variables s m) :
    ((signDiagram e h).table i j k : ℝ) = bodyTable (bodies e) i j k := by
  have hq : 1 ≤ (realDiagram (signDiagram e h)).q := by
    simpa only [realDiagram,signDiagram,qQ_cast] using q_ge s
  have hp := (Diagram.placement hq (sign_data e h) i j k).symm
  have hl : (realDiagram (signDiagram e h)).label = digit := by
    funext a
    exact number_cast _
  have hc : (realDiagram (signDiagram e h)).q = q s := qQ_cast _
  rw [real_table]
  rw [hl,hc] at hp
  exact hp

omit [Proper e] in
theorem cast_cubic {ι : Type} {n : ℕ} (u : Fin n ≃ ι) (B : Table ι ℚ) (U : Table ι ℝ)
    (he : ∀ i j k, (B i j k : ℝ) = U i j k) :
    realArray (cubic u B) = cubic u U := by
  funext β
  simp only [realArray,cubic,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rw [Rat.cast_div,Rat.cast_ofNat,he]
  · exact Rat.cast_zero

theorem original_realized :
    Realizes (bodies e ∘ coordinates) (realArray (cubic coordinates (signDiagram e h).table)) := by
  rw [cast_cubic _ _ _ (sign_table e h)]
  exact reference_volume e

end HeineShephard.Arithmetic.General.Printed
