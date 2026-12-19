module

public import HeineShephard.Arithmetic.Widths
public import HeineShephard.Arithmetic.Recurrence

/-!
# A rational linear system for the mixed areas

For unequal initial letters the order of the slopes determines the sign
of every determinant. For equal letters the common linear map multiplies
a mixed area by five. This yields a system on pairs of states without any
need to search for a bound on word lengths.
-/

@[expose] public section
noncomputable section

open MatrixMortality.Undecidability MixedVolume MixedVolume.RationalSystems
open MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.Six

abbrev Pair := State × State

/-- All data here have degree one in the planar state. -/
structure LinearData (e : Program) (Z : State → K2) : Prop where
  cone : ∀ i, Cone (Z i)
  h : ∀ i, (heightQ e i : ℝ) = ht (Z i)
  m : ∀ i, (momentQ e i : ℝ) = M (Z i)
  w : ∀ a i, (widthQ e a i : ℝ) = W (Z i) a

theorem states_linear {e : Program} (he : ¬ CodeHalts e) : LinearData e (states e) :=
  ⟨states_cone he, heightQ_eq he, momentQ_eq he, widthQ_eq he⟩

def seedQ (e : Program) (i : State) : ℚ := widthQ e 1 i / 4
def seedImageQ (e : Program) (a : Letter) (i : State) : ℚ := widthImage e 1 a i / 4

def orderedQ (e : Program) (a : Letter) (i : State) (b : Letter) (j : State) : ℚ :=
  5 * ((number b - number a) * heightQ e i * heightQ e j +
    heightQ e i * momentQ e j - heightQ e j * momentQ e i)

def outsideQ (e : Program) (a : Letter) (i : State) (b : Letter) (j : State) : ℚ :=
  if a = b then 0 else if a < b then orderedQ e a i b j else orderedQ e b j a i

def crossSource (e : Program) (i : State) (b : Letter) (j : State) : ℚ :=
  source e i * seedImageQ e b j +
    ∑ a, ∑ k, coeff e a i k * outsideQ e a k b j

def crossFactor (e : Program) (b : Letter) (i k : State) : ℚ := 5 * coeff e b i k

def areaSource (e : Program) (p : Pair) : ℚ :=
  source e p.2 * seedQ e p.1 +
    ∑ b, ∑ l, coeff e b p.2 l * crossSource e p.1 b l

def areaMatrix (e : Program) : Matrix Pair Pair ℚ :=
  Matrix.of fun p q => ∑ b, coeff e b p.2 q.2 * crossFactor e b p.1 q.1

/-- These entries are twice the mixed areas. -/
def areaQ (e : Program) (i j : State) : ℚ :=
  RationalSystems.rationalSolution (areaMatrix e) (areaSource e) (i, j)

def crossQ (e : Program) (i : State) (b : Letter) (j : State) : ℚ :=
  crossSource e i b j + ∑ k, crossFactor e b i k * areaQ e k j

def doubleQ (e : Program) (a : Letter) (i : State) (b : Letter) (j : State) : ℚ :=
  outsideQ e a i b j + if a = b then 5 * areaQ e i j else 0

theorem seedQ_primrec (i : State) : RationalPrimrec (fun e => seedQ e i) :=
  (widthQ_primrec 1 i).div (const _)

theorem seedImageQ_primrec (a : Letter) (i : State) :
    RationalPrimrec (fun e => seedImageQ e a i) := (widthImage_primrec 1 a i).div (const _)

theorem orderedQ_primrec (a : Letter) (i : State) (b : Letter) (j : State) :
    RationalPrimrec (fun e => orderedQ e a i b j) :=
  (const _).mul (((((const _).mul (heightQ_primrec i)).mul (heightQ_primrec j)).add
    ((heightQ_primrec i).mul (momentQ_primrec j))).sub
    ((heightQ_primrec j).mul (momentQ_primrec i)))

theorem outsideQ_primrec (a : Letter) (i : State) (b : Letter) (j : State) :
    RationalPrimrec (fun e => outsideQ e a i b j) := by
  unfold outsideQ
  by_cases h : a = b
  · simp only [ite_eq_left h]
    exact const _
  · simp only [ite_eq_right h]
    by_cases ha : a < b
    · simp only [ite_eq_left ha]
      exact orderedQ_primrec _ _ _ _
    · simp only [ite_eq_right ha]
      exact orderedQ_primrec _ _ _ _

theorem crossSource_primrec (i : State) (b : Letter) (j : State) :
    RationalPrimrec (fun e => crossSource e i b j) :=
  ((source_primrec i).mul (seedImageQ_primrec b j)).add (finite_sum fun a => finite_sum fun k =>
    (coeff_primrec a i k).mul (outsideQ_primrec a k b j))

theorem crossFactor_primrec (b : Letter) (i k : State) :
    RationalPrimrec (fun e => crossFactor e b i k) :=
  (const _).mul (coeff_primrec b i k)

theorem areaSource_primrec (p : Pair) : RationalPrimrec (fun e => areaSource e p) :=
  ((source_primrec p.2).mul (seedQ_primrec p.1)).add (finite_sum fun b => finite_sum fun l =>
    (coeff_primrec b p.2 l).mul (crossSource_primrec p.1 b l))

theorem areaMatrix_primrec (p q : Pair) : RationalPrimrec (fun e => areaMatrix e p q) :=
  finite_sum fun b => (coeff_primrec b p.2 q.2).mul (crossFactor_primrec b p.1 q.1)

theorem areaQ_primrec (i j : State) : RationalPrimrec (fun e => areaQ e i j) :=
  RationalPrimrec.rationalSolution areaMatrix_primrec areaSource_primrec (i,j)

theorem crossQ_primrec (i : State) (b : Letter) (j : State) :
    RationalPrimrec (fun e => crossQ e i b j) :=
  (crossSource_primrec i b j).add (finite_sum fun k =>
    (crossFactor_primrec b i k).mul (areaQ_primrec k j))

theorem doubleQ_primrec (a : Letter) (i : State) (b : Letter) (j : State) :
    RationalPrimrec (fun e => doubleQ e a i b j) := by
  apply (outsideQ_primrec a i b j).add
  by_cases h : a = b
  · simp only [ite_eq_left h]
    exact (const _).mul (areaQ_primrec i j)
  · simp only [ite_eq_right h]
    exact const _

theorem areaMatrix_bound (e : Program) (p q : Pair) : |(areaMatrix e p q : ℝ)| ≤ 1/100 := by
  simp only [areaMatrix, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul, crossFactor,
    Rat.cast_ofNat]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _b : Letter, (1/10000:ℝ) * (5 * (1/10000)) := by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<5)]
      exact mul_le_mul (coeff_real_bound _ _ _ _)
        (mul_le_mul_of_nonneg_left (coeff_real_bound _ _ _ _) (by norm_num))
        (by positivity) (by norm_num)
    _ ≤ _ := by norm_num [Letter]

theorem areaRow_bound (e : Program) (p : Pair) :
    (∑ q, |(areaMatrix e p q : ℝ)|) ≤ 1/2 := by
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun q _ => areaMatrix_bound e p q))
  norm_num [Pair, State]

end HeineShephard.Arithmetic.Six
