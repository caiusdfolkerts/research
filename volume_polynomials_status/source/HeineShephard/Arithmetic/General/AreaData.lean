module

public import HeineShephard.Arithmetic.General.Widths
public import HeineShephard.Arithmetic.General.Recurrence

/-! # A rational system on pairs of states for all planar mixed areas -/

@[expose] public section
noncomputable section
open MixedVolume MixedVolume.RationalSystems MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

abbrev Pair (m : ℕ) := State m × State m

/-- All data here have degree one in the planar state. -/
structure LinearData (e : Program s m) (Z : State m → K2) : Prop where
  cone : ∀ i, Cone s (Z i)
  h : ∀ i, (heightQ e i : ℝ) = ht (Z i)
  moment : ∀ i, (momentQ e i : ℝ) = M s (Z i)
  w : ∀ a i, (widthQ e a i : ℝ) = W (Z i) a

theorem states_linear {e : Program s m} [Proper e] (he : Empty e) : LinearData e (states e) :=
  ⟨states_cone he, heightQ_eq he, momentQ_eq he, widthQ_eq he⟩

def seedQ (e : Program s m) (i : State m) : ℚ := widthQ e 1 i / rQ s
def seedImageQ (e : Program s m) (a : Letter s) (i : State m) : ℚ := widthImage e 1 a i / rQ s

def orderedQ (e : Program s m) (a : Letter s) (i : State m) (b : Letter s) (j : State m) : ℚ :=
  qQ s * ((number b - number a) * heightQ e i * heightQ e j +
    heightQ e i * momentQ e j - heightQ e j * momentQ e i)

def outsideQ (e : Program s m) (a : Letter s) (i : State m) (b : Letter s) (j : State m) : ℚ :=
  if a = b then 0 else if a < b then orderedQ e a i b j else orderedQ e b j a i

def crossSource (e : Program s m) (i : State m) (b : Letter s) (j : State m) : ℚ :=
  source e i * seedImageQ e b j +
    ∑ a, ∑ k, coeff e a i k * outsideQ e a k b j

def crossFactor (e : Program s m) (b : Letter s) (i k : State m) : ℚ := qQ s * coeff e b i k

def areaSource (e : Program s m) (p : Pair m) : ℚ :=
  source e p.2 * seedQ e p.1 +
    ∑ b, ∑ l, coeff e b p.2 l * crossSource e p.1 b l

def areaMatrix (e : Program s m) : Matrix (Pair m) (Pair m) ℚ :=
  Matrix.of fun p q => ∑ b, coeff e b p.2 q.2 * crossFactor e b p.1 q.1

/-- These entries are twice the mixed areas. -/
def areaQ (e : Program s m) (i j : State m) : ℚ :=
  RationalSystems.rationalSolution (areaMatrix e) (areaSource e) (i, j)

def crossQ (e : Program s m) (i : State m) (b : Letter s) (j : State m) : ℚ :=
  crossSource e i b j + ∑ k, crossFactor e b i k * areaQ e k j

def doubleQ (e : Program s m) (a : Letter s) (i : State m) (b : Letter s) (j : State m) : ℚ :=
  outsideQ e a i b j + if a = b then qQ s * areaQ e i j else 0

theorem seedQ_primrec (i : State m) : RationalPrimrec (fun e : Program s m => seedQ e i) :=
  (widthQ_primrec 1 i).div (const _)

theorem seedImageQ_primrec (a : Letter s) (i : State m) :
    RationalPrimrec (fun e : Program s m => seedImageQ e a i) := (widthImage_primrec 1 a i).div (const _)

theorem orderedQ_primrec (a : Letter s) (i : State m) (b : Letter s) (j : State m) :
    RationalPrimrec (fun e : Program s m => orderedQ e a i b j) :=
  (const _).mul (((((const _).mul (heightQ_primrec i)).mul (heightQ_primrec j)).add
    ((heightQ_primrec i).mul (momentQ_primrec j))).sub
    ((heightQ_primrec j).mul (momentQ_primrec i)))

theorem outsideQ_primrec (a : Letter s) (i : State m) (b : Letter s) (j : State m) :
    RationalPrimrec (fun e : Program s m => outsideQ e a i b j) := by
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

theorem crossSource_primrec (i : State m) (b : Letter s) (j : State m) :
    RationalPrimrec (fun e : Program s m => crossSource e i b j) :=
  ((source_primrec i).mul (seedImageQ_primrec b j)).add (finite_sum fun a => finite_sum fun k =>
    (coeff_primrec a i k).mul (outsideQ_primrec a k b j))

theorem crossFactor_primrec (b : Letter s) (i k : State m) :
    RationalPrimrec (fun e : Program s m => crossFactor e b i k) :=
  (const _).mul (coeff_primrec b i k)

theorem areaSource_primrec (p : Pair m) : RationalPrimrec (fun e : Program s m => areaSource e p) :=
  ((source_primrec p.2).mul (seedQ_primrec p.1)).add (finite_sum fun b => finite_sum fun l =>
    (coeff_primrec b p.2 l).mul (crossSource_primrec p.1 b l))

theorem areaMatrix_primrec (p q : Pair m) : RationalPrimrec (fun e : Program s m => areaMatrix e p q) :=
  finite_sum fun b => (coeff_primrec b p.2 q.2).mul (crossFactor_primrec b p.1 q.1)

theorem areaQ_primrec (i j : State m) : RationalPrimrec (fun e : Program s m => areaQ e i j) :=
  RationalPrimrec.rationalSolution areaMatrix_primrec areaSource_primrec (i,j)

theorem crossQ_primrec (i : State m) (b : Letter s) (j : State m) :
    RationalPrimrec (fun e : Program s m => crossQ e i b j) :=
  (crossSource_primrec i b j).add (finite_sum fun k =>
    (crossFactor_primrec b i k).mul (areaQ_primrec k j))

theorem doubleQ_primrec (a : Letter s) (i : State m) (b : Letter s) (j : State m) :
    RationalPrimrec (fun e : Program s m => doubleQ e a i b j) := by
  apply (outsideQ_primrec a i b j).add
  by_cases h : a = b
  · simp only [ite_eq_left h]
    exact (const _).mul (areaQ_primrec i j)
  · simp only [ite_eq_right h]
    exact const _

theorem areaMatrix_bound (e : Program s m) (u v : Pair m) :
    |(areaMatrix e u v : ℝ)| ≤ r s * ((delta s m : ℝ)*(q s * (delta s m : ℝ))) := by
  simp only [areaMatrix, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul, crossFactor, qQ_cast]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _b : Letter s, (delta s m : ℝ) * (q s * (delta s m : ℝ)) := by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul, abs_mul, abs_of_pos (q_pos s)]
      exact mul_le_mul (coeff_real_bound _ _ _ _)
        (mul_le_mul_of_nonneg_left (coeff_real_bound _ _ _ _) (q_pos s).le)
        (mul_nonneg (q_pos s).le (abs_nonneg _)) (delta_real _ _).le
    _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, r_card, le_refl]

theorem areaRow_bound (e : Program s m) (u : Pair m) :
    (∑ v, |(areaMatrix e u v : ℝ)|) ≤ 1/2 := by
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun v _ => areaMatrix_bound e u v))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,Pair,Fintype.card_prod,State,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  exact rate_pair _ _

end HeineShephard.Arithmetic.General
