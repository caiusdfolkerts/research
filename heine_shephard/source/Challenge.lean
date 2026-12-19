module

public import Mathlib

/-!
# The Heine–Shephard problem

Independent statements for a single Palomar entry. The realizations below
are literal Lebesgue volumes of weighted Minkowski sums. The theorem
placeholders are confined to this file. Solution imports no part of it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
open MeasureTheory Set
open scoped Topology Real

namespace VolumePolynomials
/-- Exactly the multi-indices of total degree `d`. The coordinate bound is
redundant mathematically, and makes the finiteness instance explicit. -/
abbrev MultiIndex (n d : ℕ) :=
  {α : Fin n → Fin (d + 1) // ∑ i, (α i : ℕ) = d}

/-- Ordinary monomial coefficients of a homogeneous form in n variables. -/
abbrev Coefficients (n d : ℕ) := MultiIndex n d → ℝ

/-- The exponent vector as a finitely supported function for polynomial operations. -/
def exponent {n d : ℕ} (α : MultiIndex n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (α.1 i : ℕ))
end VolumePolynomials

open VolumePolynomials (MultiIndex Coefficients exponent)

namespace HeineShephard.Entry
/-! ## Realizations and the elementary cases -/

/-- Real coordinate space of dimension d with product Lebesgue measure. -/
abbrev Space (d : ℕ) := Fin d → ℝ

/-- A nonempty compact convex set. Empty interior is allowed. -/
abbrev Body (d : ℕ) := ConvexBody (Space d)

/-- Evaluate the homogeneous form without inserting any factorials. -/
def evaluate {n d : ℕ} (c : Coefficients n d) (t : Fin n → ℝ) : ℝ :=
  ∑ α, c α * ∏ i, t i ^ (α.1 i : ℕ)

/-- Minkowski sum after dilation by the respective scalar weights. -/
def weightedSum {n d : ℕ} (K : Fin n → Body d) (t : Fin n → ℝ) : Body d :=
  ∑ i, t i • K i

/-- The d-dimensional Lebesgue measure as a real number. -/
def bodyVolume {d : ℕ} (K : Body d) : ℝ := volume.real (K : Set (Space d))

/-- The volume of the weighted Minkowski sum in (1.1). -/
def volumeFunction {n d : ℕ} (K : Fin n → Body d) (t : Fin n → ℝ) : ℝ :=
  bodyVolume (weightedSum K t)

/-- The paper's realization condition, with every nonnegative real weight
universally quantified. This does not mean merely matching finitely many samples. -/
def Realizes {n d : ℕ} (K : Fin n → Body d) (c : Coefficients n d) : Prop :=
  ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → evaluate c t = volumeFunction K t

/-- Arrays realized by at least one tuple of bodies in dimension d. -/
def VolumeLocus (n d : ℕ) : Set (Coefficients n d) := {c | ∃ K, Realizes K c}

/-- The exponent pair (d − i, i). -/
def binaryIndex (d : ℕ) (i : Fin (d + 1)) : MultiIndex 2 d :=
  ⟨![⟨d - i.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, i], by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)⟩

/-- Divide the coefficient of x^(d−i)y^i by the binomial coefficient. -/
def binaryNormalizedSequence {d : ℕ} (c : Coefficients 2 d) (i : ℕ) : ℝ :=
  if hi : i ≤ d then c (binaryIndex d ⟨i, Nat.lt_succ_of_le hi⟩) / (d.choose i : ℝ) else 0

/-- Convex hull of a finite set of points, possibly of smaller affine dimension. -/
def IsFiniteHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) : Prop := ∃ S : Set E, S.Finite ∧ C = convexHull ℝ S

/-- Hull of d+1 vertices. Repetitions and affine dependence are permitted. -/
def Simplex {d : ℕ} (K : Body d) : Prop :=
  ∃ v : Fin (d + 1) → Space d, (K : Set (Space d)) = convexHull ℝ (range v)

/-- A real vector indexed by the bodies. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- A square matrix indexed by pairs of bodies. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Number of slots for the two chains in Theorem 3.2. -/
def N (n : ℕ) : ℕ := (n + 1).choose 2 + n - 1

/-- Equations (3.2) and (3.3), allowing empty blocks and zero slots. -/
def OrderedGram {n : ℕ} (B : Mat n) : Prop :=
  ∃ split : Fin (N n + 1), ∃ m : Vec n, ∃ h : Vec (N n), ∃ v : Fin (N n) → Vec n,
    ∃ δ : ℝ,
    (∀ i, 0 ≤ m i) ∧ (∀ k, 0 ≤ h k) ∧ -1 ≤ δ ∧ δ ≤ 1 ∧
    (∑ k, h k ^ 2) = 1 ∧
    (∀ k i, -h k * m i ≤ v k i ∧ v k i ≤ h k * m i) ∧
    (∀ k l : Fin (N n), k < l → (k.val < split.val ↔ l.val < split.val) →
      ∀ i, h l * v k i ≤ h k * v l i) ∧
    (∀ i j, 4 * B i j = m i * m j - ∑ k, v k i * v k j) ∧
    (∀ i, (∑ k, h k * v k i) = δ * m i)

variable {n d : ℕ}
/-- Ordinary quadratic evaluation. Off-diagonal coefficients occur twice. -/
def quad (B : Mat n) (t : Vec n) := ∑ i, ∑ j, t i * B i j * t j

/-- Mixed-area realization by actual nonempty compact convex sets. -/
def IsMixedArea (B : Mat n) : Prop :=
  ∃ K : Fin n → Body 2, ∀ t : Vec n, (∀ i, 0 ≤ t i) → quad B t = volumeFunction K t

/-- The linear functional exposing the oriented edge in direction d. -/
def faceValue (d x : Space 2) : ℝ := d 1 * x 0 - d 0 * x 1

/-- There is a common list of at most k oriented boundary directions. -/
def HasCommonDirections (K : Fin n → Body 2) (k : ℕ) : Prop :=
  ∃ E : Finset (Space 2), E.card ≤ k ∧
    ∀ i (d : Space 2), d ≠ 0 →
      (∃ p ∈ K i, ∃ q ∈ K i, p ≠ q ∧ ∀ x ∈ K i,
        faceValue d x ≤ faceValue d p ∧ faceValue d x ≤ faceValue d q) →
      ∃ f ∈ E, ∃ a : ℝ, 0 < a ∧ f = a • d

/-- A polygonal realization using at most k common oriented edge directions. -/
def PolygonWitness (B : Mat n) (k : ℕ) : Prop :=
  ∃ K : Fin n → Body 2, (∀ t, (∀ i, 0 ≤ t i) → quad B t = volumeFunction K t) ∧
    (∀ i, IsFiniteHull (K i : Set (Space 2))) ∧ HasCommonDirections K k

namespace Results

/-- Equation (1.1), including bodies of empty interior. -/
theorem minkowski (K : Fin n → Body d) :
    ∃ c, Realizes K c ∧ (∀ a, 0 ≤ c a) ∧ ∀ c', Realizes K c' → c' = c := by sorry

/-- Theorem 1(i) in one variable or one dimension. -/
theorem elementary (hd : 0 < d) (h : n = 1 ∨ d = 1) (c : Coefficients n d) :
    c ∈ VolumeLocus n d ↔ ∀ a, 0 ≤ c a := by sorry

/-- Theorem 3.1. No missing interior indices are allowed. -/
theorem binary (hd : 0 < d) (c : Coefficients 2 d) :
    c ∈ VolumeLocus 2 d ↔
      let a := binaryNormalizedSequence c
      (∀ i ≤ d, 0 ≤ a i) ∧
        ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < d → a (i - 1) * a (j + 1) ≤ a i * a j := by sorry

/-- The simplex assertion in Theorem 3.1, including the zero form. -/
theorem simplex_witness (hd : 0 < d) {c : Coefficients 2 d} (hc : c ∈ VolumeLocus 2 d) :
    ∃ K : Fin 2 → Body d, Realizes K c ∧ ∀ i, Simplex (K i) := by sorry

/-- Theorem 3.2, with oriented directions. A segment has two opposite edges. -/
theorem planar (hn : 0 < n) (B : Mat n) (hb : B.IsSymm) :
    (IsMixedArea B ↔ OrderedGram B) ∧
    (IsMixedArea B → B ≠ 0 → PolygonWitness B ((B.rank + 2).choose 2)) := by sorry

/-- The decision criterion on the coefficient array of a symmetric form. -/
theorem planar_array (hn : 0 < n) {B : Mat n} (hb : B.IsSymm)
    (c : Coefficients n 2) (hc : ∀ t, evaluate c t = quad B t) :
    c ∈ VolumeLocus n 2 ↔ OrderedGram B := by sorry

/-- Four bodies need at most fifteen common oriented directions. -/
theorem fifteen {B : Mat 4} (hb : B.IsSymm) (h : IsMixedArea B) :
    PolygonWitness B 15 := by sorry

end Results
end HeineShephard.Entry

/-! ## Definability

The Boolean algebra definition is due to the Tau Ceti contributors (2026).
The real expansion and o-minimality definitions follow Google DeepMind's
PaperLib. Both are stated here directly using Mathlib. See the source notices.
-/

namespace Real

/-- A collection of real functions in each finite arity. -/
abbrev FunctionFamily : Type := ∀ n : ℕ, Set ((Fin n → ℝ) → ℝ)
end Real

namespace Set
variable {M : Type*} [LinearOrder M]

/-- An open interval, allowing infinite ends and the empty set. -/
def IsOpenIntervalOrRay (I : Set M) : Prop :=
  I = ∅ ∨ I = Set.univ ∨ (∃ b : M, I = Set.Iio b) ∨ (∃ a : M, I = Set.Ioi a) ∨
    ∃ a b : M, I = Set.Ioo a b

/-- A finite union of points and open intervals or rays. -/
def IsFiniteUnionOfPointsAndIntervals (S : Set M) : Prop :=
  ∃ (P : Set M) (ℐ : Set (Set M)),
    P.Finite ∧ ℐ.Finite ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧ S = P ∪ ⋃₀ ℐ
end Set

namespace FirstOrder.Language

/-- Field operations, all real constants and the specified functions. -/
inductive RealExpansionFunc (F : Real.FunctionFamily) : ℕ → Type
  | constSym (r : ℝ) : RealExpansionFunc F 0
  | addSym : RealExpansionFunc F 2
  | mulSym : RealExpansionFunc F 2
  | familySym {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : f ∈ F n) : RealExpansionFunc F n

/-- The binary relation symbol for the real order. -/
inductive RealExpansionRel : ℕ → Type
  | leSym : RealExpansionRel 2

/-- The language expanding the real field by every function in F. -/
def realExpansion (F : Real.FunctionFamily) : FirstOrder.Language := ⟨RealExpansionFunc F, RealExpansionRel⟩

/-- Every unary set definable with parameters is a finite union of points and intervals. -/
class IsOMinimal (L : Language) (M : Type*) [LinearOrder M] [L.Structure M] : Prop where
  isFiniteUnionOfPointsAndIntervals_of_definable₁ :
    ∀ ⦃s : Set M⦄, (Set.univ : Set M).Definable₁ L s → s.IsFiniteUnionOfPointsAndIntervals
end FirstOrder.Language

namespace HeineShephard
open FirstOrder FirstOrder.Language

/-- The ordered field operations and order are definable over the parameter set A. -/
class FieldDefs (L : FirstOrder.Language) [L.Structure ℝ] (A : Set ℝ) : Prop where
  zero : A.DefinableFun L (fun _ : Fin 0 → ℝ => (0 : ℝ))
  one : A.DefinableFun L (fun _ : Fin 0 → ℝ => (1 : ℝ))
  add : A.DefinableFun L (fun x : Fin 2 → ℝ => x 0 + x 1)
  mul : A.DefinableFun L (fun x : Fin 2 → ℝ => x 0 * x 1)
  le : A.Definable L {x : Fin 2 → ℝ | x 0 ≤ x 1}

/- No real constants other than 0,1. The option adds at most one unary symbol. -/
namespace Predicate

/-- Symbols for 0, 1, addition and multiplication, with at most one extra function. -/
inductive Op (extra : Bool) : ℕ → Type
  | zero : Op extra 0
  | one : Op extra 0
  | add : Op extra 2
  | mul : Op extra 2
  | unary (h : extra = true) : Op extra 1

/-- Order and a single relation of arity m for the coefficient locus. -/
inductive Rel (m : ℕ) : ℕ → Type
  | le : Rel m 2
  | locus : Rel m m

variable {ι : Type} [Fintype ι]

/-- Language with a predicate and an optional unary function. No parameters are named. -/
def language (_P : Set (ι → ℝ)) (G : Option (ℝ → ℝ)) : FirstOrder.Language :=
  ⟨Op G.isSome, Rel (Fintype.card ι)⟩

end Predicate
end HeineShephard

namespace HeineShephard.Entry
open MvPolynomial
variable {σ R : Type*} [CommRing R] [LinearOrder R]

/-- Finite Boolean combinations of polynomial equations and strict inequalities. -/
def IsSemialgebraic (s : Set (σ → R)) : Prop :=
  s ∈ generateSetAlgebra
    (range (fun p : MvPolynomial σ R => {x | eval x p = 0}) ∪
      range (fun p : MvPolynomial σ R => {x | 0 < eval x p}))

open FirstOrder FirstOrder.Language

/-- The closed cube with coordinates between −1 and 1. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1

/-- Restrictions of functions analytic near the cube, extended by zero. -/
def restrictedAnalyticFamily : Real.FunctionFamily :=
  fun n ↦ {f | ∃ g : (Fin n → ℝ) → ℝ,
    AnalyticOnNhd ℝ g (unitCube n) ∧ f = (unitCube n).indicator g}

/-- The ordinary exponential applied to the unique coordinate. -/
def expUnaryFun (x : Fin 1 → ℝ) := Real.exp (x 0)

/-- The family with just the exponential in arity one. -/
def expFunctionFamily : Real.FunctionFamily | 1 => {expUnaryFun} | _ => ∅

/-- All restricted analytic functions together with the unrestricted exponential. -/
def anExpFamily : Real.FunctionFamily := fun n => restrictedAnalyticFamily n ∪ expFunctionFamily n

/-- Interpret the specified functions on the reals with their usual field and order. -/
@[instance_reducible] def interpretExpansion (F : Real.FunctionFamily) : (realExpansion F).Structure ℝ where
  funMap
    | .constSym r, _ => r | .addSym, x => x 0 + x 1
    | .mulSym, x => x 0 * x 1 | .familySym f _, x => f x
  RelMap | .leSym, x => x 0 ≤ x 1

/-- Each restricted analytic function, in every arity, has a definable graph. -/
def DefinesAn (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), f ∈ restrictedAnalyticFamily n →
    (Set.univ : Set ℝ).DefinableFun L f

/-- The unary version, including the zero extension off the closed interval. -/
def RestrictedAnalytic (g : ℝ → ℝ) : Prop :=
  ∃ h : ℝ → ℝ, AnalyticOnNhd ℝ h (Icc (-1) 1) ∧ g = (Icc (-1) 1).indicator h

variable {ι : Type} [Fintype ι]
variable (P : Set (ι → ℝ)) (G : Option (ℝ → ℝ))

/-- Interpret the tuple predicate via a coordinate bijection and the optional G. -/
@[instance_reducible] def interpretPredicate : (Predicate.language P G).Structure ℝ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
    | .unary _, x => G.getD 0 (x 0)
  RelMap
    | .le, x => x 0 ≤ x 1
    | .locus, x => x ∘ Fintype.equivFin ι ∈ P

variable {n d : ℕ}

namespace Results

/-- Theorem 1(ii), finite Boolean combinations of real polynomial signs. -/
theorem semialgebraic (hn : 0 < n) (hd : 0 < d) :
    IsSemialgebraic (VolumeLocus n d) ↔ min n d ≤ 2 := by sorry

/-- Quantification over auxiliary reals leaves the threshold unchanged. -/
theorem ordered_field (hn : 0 < n) (hd : 0 < d) :
    letI := Ring.compatibleRingOfRing ℝ
    letI := Language.orderStructure ℝ
    (univ : Set ℝ).Definable (Language.ring.sum Language.order) (VolumeLocus n d) ↔ min n d ≤ 2 := by sorry

/-- Theorem 2 for four or more bodies. There is no extra function in this language. -/
theorem predicate_alone (hn : 4 ≤ n) (hd : 3 ≤ d) :
    letI := interpretPredicate (VolumeLocus n d) none
    (∅ : Set ℝ).Definable₁ (Predicate.language (VolumeLocus n d) none)
      (range (Int.cast : ℤ → ℝ)) := by sorry

/-- Theorem 1(ii) for the restricted analytic field with exponential, with real parameters. -/
theorem analytic_threshold (hn : 0 < n) (hd : 0 < d) :
    letI := interpretExpansion anExpFamily
    (univ : Set ℝ).Definable (realExpansion anExpFamily) (VolumeLocus n d) ↔ min n d ≤ 2 := by sorry

/-- A single restricted analytic cutoff works simultaneously in every dimension. -/
theorem one_function :
    ∃ g : ℝ → ℝ, RestrictedAnalytic g ∧ ∀ n d : ℕ, 3 ≤ n → 3 ≤ d →
      letI := interpretPredicate (VolumeLocus n d) (some g)
      (∅ : Set ℝ).Definable₁ (Predicate.language (VolumeLocus n d) (some g))
        (range (Int.cast : ℤ → ℝ)) := by sorry

/-- Proposition 5.7 for arbitrary o-minimal expansions, allowing all real parameters. -/
theorem obstruction (hn : 3 ≤ n) (hd : 3 ≤ d)
    (L : FirstOrder.Language) [L.Structure ℝ] [FieldDefs L univ] [L.IsOMinimal ℝ]
    (hL : DefinesAn L) : ¬ (univ : Set ℝ).Definable L (VolumeLocus n d) := by sorry

end Results
end HeineShephard.Entry



namespace HeineShephard.Entry
/-! ## The convolution asymptotic (5.1) and Theorem 5.5 -/

/-- A nonnegative unit L² profile supported almost everywhere in [−a,a]. -/
def UnitProfile (a : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧
    (∀ᵐ x ∂volume, x ∉ Set.Icc (-a) a → f x = 0) ∧ (∫ x, (f x)^2) = 1

/-- Ordinary convolution for Lebesgue measure on the real line. -/
def conv (f g : ℝ → ℝ) : ℝ → ℝ := fun x => ∫ t, f t * g (x-t)

/-- Equation (5.1) on a pair of intervals with half-lengths a and b. -/
def Λ (a b : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ f g, UnitProfile a f ∧ UnitProfile b g ∧ v = ∫ x, (conv f g x)^2}

/-- The one-parameter function λ(r) = Λ(r,1). -/
def lam (r : ℝ) : ℝ := Λ r 1

/-- First-quadrant zero of sin z + z with smallest imaginary part. -/
def IsFirstRoot (z : ℂ) : Prop :=
  0 < z.re ∧ 0 < z.im ∧ Complex.sin z = -z ∧
    ∀ w : ℂ, 0 < w.re → 0 < w.im → Complex.sin w = -w → z.im ≤ w.im

open Filter

namespace Results

/-- Proposition 5.4. A may be empty. -/
theorem convolution_and_exp {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d)
    (L : FirstOrder.Language) [L.Structure ℝ] (A : Set ℝ) [FieldDefs L A]
    (hv : A.Definable L (VolumeLocus n d)) :
    A.Definable L {x : Fin 3 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ Λ (x 0) (x 1) = x 2} ∧
    A.Definable L {x : Fin 2 → ℝ | 0 < x 0 ∧ lam (x 0) = x 1} ∧
    A.Definable L {x : Fin 2 → ℝ | Real.exp (x 0) = x 1} := by sorry

/-- The leading root in Theorem 5.5 exists and is uniquely specified. -/
theorem leading_root : ∃! z : ℂ, IsFirstRoot z := by sorry

/-- The error is inside the braces. It tends to zero in absolute value.
The amplitude is independent of L and cannot vanish. -/
theorem oscillatory_term {z : ℂ} (hz : IsFirstRoot z) :
    ∃ (G : ℝ → ℝ) (a : ℂ) (e : ℝ → ℝ), AnalyticAt ℝ G 0 ∧ a ≠ 0 ∧
      Tendsto e atTop (𝓝 0) ∧ ∀ᶠ L in atTop,
        lam (L / 2) - G (1 / L) =
          -(16 * π ^ 2) / (3 * L ^ 3) * Real.exp (-z.im * L) *
            ((a * Complex.exp (↑(z.re * L) * Complex.I)).im + e L) := by sorry

end Results
end HeineShephard.Entry



namespace HeineShephard.Entry
/-! ## The normalized slice, equation (1.2) and computability -/

/-- Base-(d+2) integer with the exponents as digits, first coordinate least significant. -/
def coefficientCode {n d : ℕ} (α : MultiIndex n d) : ℕ :=
  Nat.ofDigits (d + 2) (List.ofFn fun i => (α.1 i : ℕ))
namespace QuadraticSeparation
variable {ι : Type*} [Fintype ι]

/-- Euclidean coefficient space for the closed balls of Theorem 3. -/
abbrev Space (ι : Type*) := PiLp 2 (fun _ : ι => ℝ)

/-- Include a rational array in Euclidean coefficient space. -/
def ofRat (a : ι → ℚ) : Space ι := WithLp.toLp 2 (fun i => (a i : ℝ))
end QuadraticSeparation

namespace RationalCode

/-- A numerator difference and denominator predecessor, all natural numbers. -/
abbrev Code := ℕ × ℕ × ℕ

/-- The denominator is positive, even at code zero. -/
def denominator (c : Code) : ℕ := c.2.2 + 1

/-- Decode a rational triple as the first two entries' difference divided by the denominator. -/
def eval (c : Code) : ℚ := ((c.1 : ℚ) - c.2.1) / denominator c
end RationalCode
namespace CoefficientCoding

/-- Number of ordinary coefficients of the degree-d form. -/
def coordinateCount (n d : ℕ) : ℕ := Fintype.card (MultiIndex n d)

/-- A fixed bijection from multi-indices to input positions. -/
def coordinateEquiv (n d : ℕ) : MultiIndex n d ≃ Fin (coordinateCount n d) :=
  Fintype.equivFin _

/-- One independent rational triple per coefficient. -/
abbrev ArrayCode (n d : ℕ) := Fin (coordinateCount n d) → RationalCode.Code

/-- Rational values indexed by the total-degree multi-indices. -/
abbrev RationalArray (n d : ℕ) := MultiIndex n d → ℚ

/-- Decode all entries, indexed by their exponents. -/
def rationalDecode {n d : ℕ} (c : ArrayCode n d) : RationalArray n d :=
  fun a => RationalCode.eval (c (coordinateEquiv n d a))

/-- View the decoded coefficients in the real field. -/
def realDecode {n d : ℕ} (c : ArrayCode n d) : Coefficients n d :=
  fun a => (rationalDecode c a : ℝ)

/-- Exact geometric membership on the coded rational inputs. -/
def Realizable {n d : ℕ} (c : ArrayCode n d) : Prop :=
  realDecode c ∈ VolumeLocus n d
end CoefficientCoding

open MvPolynomial Metric QuadraticSeparation
variable {n d : ℕ}

/-- The compact slice of realizable arrays with coefficient sum one. -/
def Normalized (n d : ℕ) : Set (Coefficients n d) :=
  {c | c ∈ VolumeLocus n d ∧ ∑ i, c i = 1}

/-- A rational ball center, with no positivity or normalization restriction. -/
abbrev Center (n d : ℕ) := MultiIndex n d → ℚ

/-- Disjointness from the closed Euclidean ball, including its boundary. -/
def ExteriorBall (a : Center n d) (r : ℚ) : Prop :=
  0 < r ∧ Disjoint (closedBall (ofRat a) (r : ℝ))
    ((WithLp.toLp 2) '' Normalized n d)

/-- Squared Euclidean distance to a minus the squared radius. -/
def ballPolynomial (a : Center n d) (r : ℚ) : MvPolynomial (MultiIndex n d) ℚ :=
  (∑ i, (X i - C (a i)) ^ 2) - C (r ^ 2)

namespace BallInput
/-- A list indexed by base-(d+2) exponent codes, padded by zero. -/
def coefficients (n d : ℕ) (l : List ℚ) (a : MultiIndex n d) : ℚ :=
  l.getD (coefficientCode a) 0

/-- Variable n and d, followed by a rational coefficient list and radius. -/
abbrev BallCode := ℕ × ℕ × List RationalCode.Code × RationalCode.Code

/-- The uniform predicate for positive-dimensional exterior balls. -/
def InFamily (p : BallCode) : Prop :=
  0 < p.1 ∧ 0 < p.2.1 ∧
  ExteriorBall (coefficients p.1 p.2.1 (p.2.2.1.map RationalCode.eval))
    (RationalCode.eval p.2.2.2)
end BallInput

namespace IntegerInput

/-- Finite sum of integer monomials. Variable indices may repeat. -/
abbrev Equation := List (ℤ × List ℕ)

/-- The polynomial in countably many variables represented by the finite input. -/
noncomputable def polynomial (q : Equation) : MvPolynomial ℕ ℤ :=
  (q.map fun t => C t.1 * (t.2.map X).prod).sum

/-- An assignment of integers makes the input polynomial vanish. -/
def Solvable (q : Equation) : Prop := ∃ x : ℕ → ℤ, eval x (polynomial q) = 0
end IntegerInput

open CoefficientCoding

namespace Results

/-- Every real array, including zero. -/
theorem quadratics (hd : 0 < d) (c : Coefficients n d) :
    c ∈ VolumeLocus n d ↔ (∀ i, 0 ≤ c i) ∧
      ∀ (a : Center n d) (r : ℚ), ExteriorBall a r →
        (r : ℝ) ^ 2 * (∑ i, c i) ^ 2 ≤ ∑ i, (c i - (∑ j, c j) * (a i : ℝ)) ^ 2 := by sorry

/-- One semidecision procedure, with both n and d as inputs. -/
theorem uniform_enumeration : REPred BallInput.InFamily := by sorry

/-- The varying-dimension format includes every rational center and radius. -/
theorem covers_all_balls (a : Center n d) (r : ℚ) :
    ∃ l : List RationalCode.Code, ∃ t : RationalCode.Code,
      BallInput.coefficients n d (l.map RationalCode.eval) = a ∧ RationalCode.eval t = r := by sorry

/-- Every rational array has a code for the fixed-dimension problem. -/
theorem covers_all_arrays (n d : ℕ) :
    Function.Surjective (rationalDecode (n := n) (d := d)) := by sorry

/-- In each of the semialgebraic cases rational membership is primitive recursive. -/
theorem small_decision (hn : 0 < n) (hd : 0 < d) (h : min n d ≤ 2) :
    PrimrecPred (fun c : ArrayCode n d => Realizable c) := by sorry

/-- Theorem 6.4, for the full rational input space. -/
theorem membership (hn : 17 ≤ n) (hd : 3 ≤ d) :
    REPred (fun c : ArrayCode n d => ¬Realizable c) ∧
    (∀ p : ℕ → Prop, REPred (fun i => ¬p i) → p ≤₀ (fun c : ArrayCode n d => Realizable c)) ∧
    ¬ ComputablePred (fun c : ArrayCode n d => Realizable c) := by sorry

/-- The bounds following Question 2. -/
theorem cubic_threshold :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 17 ∧ ∀ n, (¬ ComputablePred (fun c : ArrayCode n 3 => Realizable c)) ↔ m ≤ n := by sorry

/-- Every integer polynomial in finitely many indexed variables has a code. -/
theorem covers_all_polynomials : Function.Surjective IntegerInput.polynomial := by sorry

/-- Undecidability in both directions, with integer solutions and unbounded arity. -/
theorem hilbert (hn : 17 ≤ n) (hd : 3 ≤ d) :
    (IntegerInput.Solvable ≤₀ (fun c : ArrayCode n d => ¬Realizable c)) ∧
    ((fun c : ArrayCode n d => ¬Realizable c) ≤₀ IntegerInput.Solvable) := by sorry

end Results
end HeineShephard.Entry

/-! ## Finite curvature systems (4.4)–(4.9)

The tables contain rational data. Theorems below require a harmonic
basis, a dense sequence of unit vectors, and the Haar multipliers.
Each system is a finite list of rational polynomials.
-/

namespace HeineShephard.Curvature
open MvPolynomial

/-- The common outer radius in the normalized position (4.3). -/
def radius (d : ℕ) : ℚ := 4 * d ^ 2

/-- The dimension-dependent coefficient error constant in the volume test. -/
def tolerance (d : ℕ) : ℚ :=
  2 ^ d * d * (d * radius d) ^ d * (1 + 2 * d) ^ (d - 1)

/-- Eigenvalue of the spherical Laplacian plus d−1 on degree ℓ harmonics. -/
def traceFactor (d ℓ : ℕ) : ℚ := (d : ℚ) - 1 - ℓ * ((ℓ : ℚ) + d - 2)

/-- Integral of a monomial against spherical probability measure. -/
def sphereMonomial {d : ℕ} (a : Fin d →₀ ℕ) : ℚ :=
  if ∀ j, Even (a j) then
    (∏ j, ∏ l ∈ Finset.range (a j / 2), (2 * (l : ℚ) + 1)) /
      ∏ l ∈ Finset.range (∑ j, a j / 2), ((d : ℚ) + 2 * l)
  else 0
variable {d n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A]

/-- Integrate in the sphere variables, leaving coefficient parameters formal. -/
def sphereMean (p : MvPolynomial (Fin d) A) : A :=
  ∑ m ∈ p.support, p.coeff m * algebraMap ℚ A (sphereMonomial m)

/-- Sum of absolute coefficients, bounding the absolute value on the unit sphere. -/
def coeffNorm (p : MvPolynomial (Fin d) ℚ) : ℚ :=
  ∑ m ∈ p.support, |p.coeff m|

/-- Rational harmonic bases, Haar normalizations, multipliers and test directions. -/
structure Tables (d : ℕ) where
  count : ℕ → ℕ
  H : ℕ → ℕ → MvPolynomial (Fin d) ℚ
  mass : ℕ → ℚ
  multiplier : ℕ → ℕ → ℚ
  probe : ℕ → Fin d → ℚ
namespace Tables
variable (B : Tables d)

/-- A harmonic index with degree one removed for translation invariance. -/
abbrev Mode := {a : ℕ × ℕ // a.1 ≠ 1 ∧ a.2 < B.count a.1}

/-- Modes of degrees at most s, excluding degree one. -/
def active (s : ℕ) : Finset B.Mode :=
  ((Finset.range (s + 1)).biUnion fun ℓ =>
    (Finset.range (B.count ℓ)).image fun b => (ℓ, b)).subtype
      (fun a => a.1 ≠ 1 ∧ a.2 < B.count a.1)

/-- The rational harmonic representing this mode. -/
def basisPoly (a : B.Mode) := B.H a.1.1 a.1.2

/-- Squared norm of the basis polynomial for spherical probability measure. -/
def gamma (a : B.Mode) : ℚ := sphereMean (B.basisPoly a ^ 2)

/-- Coordinate bound on an individual curvature moment. -/
def bound (a : B.Mode) : ℚ :=
  ((d : ℚ) - 1) * radius d * coeffNorm (B.basisPoly a)

/-- Squared approximation scale from consecutive rotation integrals. -/
def errorSq (k : ℕ) : ℚ := 2 * (d : ℚ) * (2 - B.mass (k + 1) / B.mass k)

/-- Harmonic reconstruction multiplier divided by the norm square and trace factor. -/
def weight (k : ℕ) (a : B.Mode) : ℚ :=
  B.multiplier k a.1.1 / (B.gamma a * traceFactor d a.1.1)

/-- Truncated smoothed support polynomial associated to the moment data y. -/
def candidate (y : B.Mode → A) (k : ℕ) : MvPolynomial (Fin d) A :=
  ∑ a ∈ B.active k, C (algebraMap ℚ A (B.weight k a) * y a) *
    MvPolynomial.map (algebraMap ℚ A) (B.basisPoly a)
end Tables

/-- The rank-one matrix u uᵀ in the formal direction variables. -/
def radial (d : ℕ) (A : Type) [CommRing A] :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) A) :=
  Matrix.of fun i j => X i * X j

/-- Euler derivative of a polynomial in the radial direction. -/
def radialDeriv (p : MvPolynomial (Fin d) A) : MvPolynomial (Fin d) A :=
  ∑ i, X i * pderiv i p

/-- Matrix of ordinary second partial derivatives. -/
def hessian (p : MvPolynomial (Fin d) A) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) A) :=
  Matrix.of fun i j => pderiv i (pderiv j p)

/-- Tangential Hessian plus support times the tangent projection, in ambient coordinates. -/
def curvature (p : MvPolynomial (Fin d) A) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) A) :=
  let P := 1 - radial d A
  P * hessian p * P + (p - radialDeriv p) • P

/-- Evaluate the curvature matrix at the direction u. -/
def curvatureAt (p : MvPolynomial (Fin d) A) (u : Fin d → A) :
    Matrix (Fin d) (Fin d) A :=
  (eval u).mapMatrix (curvature p)

/-- Normalized volume integral with the radial direction restored in the determinant. -/
def determinantIntegral (p : MvPolynomial (Fin d) A) : A :=
  sphereMean (p * (curvature p + radial d A).det)

/-- Weighted sum of support polynomials with independent formal weights. -/
def combine (p : Fin n → MvPolynomial (Fin d) A) :
    MvPolynomial (Fin d) (MvPolynomial (Fin n) A) :=
  ∑ i, C (X i) * MvPolynomial.map (C : A →+* MvPolynomial (Fin n) A) (p i)

/-- Coefficient at exponent a of the normalized determinant integral. -/
def predicted (p : Fin n → MvPolynomial (Fin d) A) (a : Fin n →₀ ℕ) : A :=
  (determinantIntegral (combine p)).coeff a
end HeineShephard.Curvature

namespace HeineShephard.Curvature
open MvPolynomial
variable {d n s : ℕ} {A : Type} [CommRing A] [Algebra ℚ A]

/-- Determinant of a principal submatrix, including the empty minor. -/
def principalMinor (M : Matrix (Fin d) (Fin d) A) (s : Finset (Fin d)) : A :=
  (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det
namespace Tables
variable (B : Tables d)

/-- Finite list of variables for coefficients and active moments at level s. -/
abbrev Var (n s : ℕ) := MultiIndex n d ⊕ (Fin n × ↥(B.active s))

/-- Full moment sequences for n bodies, indexed by all nontranslational modes. -/
abbrev Moments (n : ℕ) := Fin n → B.Mode → ℝ

/-- Scalar tests at one level, with opposite signs for equality constraints. -/
inductive Test (n s : ℕ) where
  | coeff (a : MultiIndex n d)
  | sumLow
  | sumHigh
  | momentLow (i : Fin n) (a : ↥(B.active s))
  | momentHigh (i : Fin n) (a : ↥(B.active s))
  | supportLow (i : Fin n) (k j : Fin s)
  | supportHigh (i : Fin n) (k j : Fin s)
  | minor (i : Fin n) (k j : Fin s) (S : Finset (Fin d))
  | volume (k : Fin s) (a : MultiIndex n d)
  deriving Fintype

/-- The j-th rational probe, interpreted in the coefficient algebra. -/
def point (A : Type) [CommRing A] [Algebra ℚ A] (j : ℕ) : Fin d → A :=
  fun a => algebraMap ℚ A (B.probe j a)

/-- Left side of the selected inequality in nonnegative form. -/
def test (c : MultiIndex n d → A) (y : Fin n → B.Mode → A) : B.Test n s → A
  | .coeff a => c a
  | .sumLow => (∑ a, c a) - 1
  | .sumHigh => 1 - ∑ a, c a
  | .momentLow i a => algebraMap ℚ A (B.bound a) + y i a
  | .momentHigh i a => algebraMap ℚ A (B.bound a) - y i a
  | .supportLow i k j => eval (B.point A (j.val + 1)) (B.candidate (y i) (k.val + 1))
  | .supportHigh i k j =>
      algebraMap ℚ A (radius d) - eval (B.point A (j.val + 1)) (B.candidate (y i) (k.val + 1))
  | .minor i k j S =>
      principalMinor (curvatureAt (B.candidate (y i) (k.val + 1)) (B.point A (j.val + 1))) S
  | .volume k a =>
      algebraMap ℚ A (tolerance d ^ 2 * B.errorSq (k.val + 1)) -
        (c a - predicted (fun i => B.candidate (y i) (k.val + 1)) (exponent a)) ^ 2

/-- A test written as a rational polynomial in the finite level variables. -/
def generator (r : B.Test n s) : MvPolynomial (B.Var n s) ℚ :=
  B.test (fun a => X (.inl a))
    (fun i a => if h : a ∈ B.active s then X (.inr (i, ⟨a, h⟩)) else 0) r

/-- Restrict an infinite moment assignment and the coefficients to one level. -/
def restrict (s : ℕ) (c : MultiIndex n d → A) (y : Fin n → B.Mode → A) :
    B.Var n s → A :=
  Sum.elim c (fun ia => y ia.1 ia.2)
end Tables
end HeineShephard.Curvature

namespace HeineShephard.Curvature.Tables
open MvPolynomial
variable {n d s : ℕ} (B : Tables d)

/-- Read off the ordinary coefficients from a finite assignment. -/
def coeffPart (w : B.Var n s → ℝ) : Coefficients n d := fun a => w (.inl a)

/-- Rational absolute bound for each variable. -/
def coordBound : B.Var n s → ℚ
  | .inl _ => 1
  | .inr (_, a) => B.bound a.val

/-- An integer strictly larger than the sum of squared coordinate bounds. -/
def cap (n s : ℕ) : ℕ := ⌈∑ r : B.Var n s, B.coordBound r ^ 2⌉₊ + 1

/-- The polynomial generators, with the redundant bounding ball indexed by none. -/
def system (n s : ℕ) : Option (B.Test n s) → MvPolynomial (B.Var n s) ℚ
  | none => C (↑(B.cap n s) : ℚ) - ∑ i, (X i) ^ 2
  | some r => B.generator r
end HeineShephard.Curvature.Tables

namespace HeineShephard.Certificates
open MvPolynomial
variable {ι J : Type} [Fintype J]

/-- Exact identity as a sum of squares plus generators times sums of squares. -/
def Represented (g : J → MvPolynomial ι ℚ) (p : MvPolynomial ι ℚ) : Prop :=
  ∃ (σ₀ : MvPolynomial ι ℚ) (σ : J → MvPolynomial ι ℚ),
    IsSumSq σ₀ ∧ (∀ j, IsSumSq (σ j)) ∧ p = σ₀ + ∑ j, σ j * g j

/-- A positive rational margin can be subtracted before representation. -/
def Certified (g : J → MvPolynomial ι ℚ) (p : MvPolynomial ι ℚ) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ Represented g (p - C δ)

/-- In dimension one the coefficient simplex and its bounding ball suffice. -/
def linearSystem (n : ℕ) : Option (MultiIndex n 1 ⊕ Bool) → MvPolynomial (MultiIndex n 1) ℚ
  | none => C ((Fintype.card (MultiIndex n 1) + 1 : ℕ) : ℚ) - ∑ i, (X i) ^ 2
  | some (.inl i) => X i
  | some (.inr true) => (∑ i, X i) - 1
  | some (.inr false) => 1 - ∑ i, X i
end HeineShephard.Certificates

namespace HeineShephard.Curvature.Tables
open Certificates MvPolynomial
variable {n d : ℕ} (B : Tables d)

/-- The identity (4.9) holds in the full polynomial ring at some finite order. -/
def HasCertificate (p : MvPolynomial (MultiIndex n d) ℚ) : Prop :=
  ∃ s, Certified (B.system n s) (rename Sum.inl p)
end HeineShephard.Curvature.Tables

namespace HeineShephard.Entry
open MvPolynomial Filter Curvature Certificates
open scoped Matrix

variable {n d : ℕ}

/-- The basis size, polynomial coefficients, mass, multiplier and probe coordinate
are all obtained from a single program. Polynomial coefficients use the same
base-(l+2) addresses as the degree-l arrays in the ball problem. -/
def ComputableTables (F : ∀ d, Tables d) : Prop :=
  ∃ f : ℕ × ℕ × ℕ × ℕ → ℕ × List RationalCode.Code ×
      RationalCode.Code × RationalCode.Code × RationalCode.Code,
    Computable f ∧ ∀ d k l b, 2 ≤ d →
      let r := f (d,k,l,b)
      r.1 = (F d).count l ∧
      (∑ a : MultiIndex d l, monomial (exponent a)
        (BallInput.coefficients d l (r.2.1.map RationalCode.eval) a)) = (F d).H l b ∧
      RationalCode.eval r.2.2.1 = (F d).mass k ∧
      RationalCode.eval r.2.2.2.1 = (F d).multiplier k l ∧
      ∀ hb : b < d, RationalCode.eval r.2.2.2.2 = (F d).probe k ⟨b,hb⟩

/-- Euclidean d-space, for its inner product and its unit sphere. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Unit sphere in the Euclidean ambient space. -/
abbrev UnitVectors (d : ℕ) := Metric.sphere (0 : Ambient d) 1

/-- Full orthogonal group, including orientation-reversing matrices. -/
abbrev Orthogonal (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ

/-- The rational polynomials are a full orthogonal harmonic basis in
each degree. Harmonics are numbered starting at zero. -/
def HarmonicTables (B : Tables d) : Prop :=
  B.H 0 0 = 1 ∧ ∀ l,
    B.count l = (if l ≤ 1 then d.multichoose l else d.multichoose l - d.multichoose (l-2)) ∧
    (∀ b < B.count l, B.H l b ≠ 0 ∧ (B.H l b).IsHomogeneous l ∧
      ∑ i, pderiv i (pderiv i (B.H l b)) = 0) ∧
    ∀ b c, b < B.count l → c < B.count l → b ≠ c → sphereMean (B.H l b * B.H l c) = 0

/-- Rational unit vectors whose positive-indexed terms are dense in the sphere. -/
def Probes (B : Tables d) : Prop :=
  (∀ j, WithLp.toLp 2 (B.point ℝ j) ∈ UnitVectors d) ∧
    ∀ u : UnitVectors d, u.val.ofLp ∈ closure (range (fun j : ℕ => B.point ℝ (j+1)))

/-- Mass and multiplier formulas for Haar probability on O(d). -/
def RotationLaw (B : Tables d) : Prop :=
  ∃ η : Measure (Orthogonal d), IsProbabilityMeasure η ∧ η.IsMulLeftInvariant ∧
    ∀ k, (B.mass k : ℝ) = (∫ U : Orthogonal d, (1 + U.val.trace / (d : ℝ)) ^ k ∂η) ∧
    ∀ l (b : Fin (B.count l)) (u : UnitVectors d),
      let q := MvPolynomial.map (algebraMap ℚ ℝ) (B.H l b)
      (B.mass k : ℝ)⁻¹ * (∫ U : Orthogonal d, (1 + U.val.trace / (d : ℝ)) ^ k *
        eval (U.val *ᵥ u.val.ofLp) q ∂η) = (B.multiplier k l : ℝ) * eval u.val q

/-- Every generator at the specified level evaluates to a nonnegative real number. -/
def Accepted (B : Tables d) {s : ℕ} (w : B.Var n s → ℝ) : Prop :=
  ∀ r, 0 ≤ eval₂ (algebraMap ℚ ℝ) w (B.system n s r)

/-- A finite assignment satisfies the system for the prescribed coefficients. -/
def AtOrder (B : Tables d) (c : Coefficients n d) (s : ℕ) : Prop :=
  ∃ w : B.Var n s → ℝ, B.coeffPart w = c ∧ Accepted B w

/-- One infinite array passes every restricted finite system for c. -/
def Completion (B : Tables d) (c : Coefficients n d) (y : B.Moments n) : Prop :=
  ∀ s, Accepted B (B.restrict s c y)

/-- Spherical probability measure specified by all its polynomial moments. -/
def SphereLaw (σ : Measure (UnitVectors d)) : Prop :=
  IsProbabilityMeasure σ ∧ ∀ p : MvPolynomial (Fin d) ℝ,
    (∫ u : UnitVectors d, eval u.val p ∂σ) = sphereMean p

/-- A nonempty compact convex set in Euclidean d-space. -/
abbrev Shape (d : ℕ) := ConvexBody (Ambient d)

/-- The support function, the supremum of scalar products in direction u. -/
def h (K : Shape d) (u : UnitVectors d) : ℝ :=
  sSup ((fun x : Ambient d => inner ℝ x u.val) '' (K : Set (Ambient d)))

/-- Formula (4.2), evaluated on every real homogeneous harmonic polynomial. -/
def TraceLaw (σ : Measure (UnitVectors d)) (K : Shape d) (μ : FiniteMeasure (UnitVectors d)) :
    Prop := ∀ (l : ℕ) (q : MvPolynomial (Fin d) ℝ), q.IsHomogeneous l →
      (∑ i, pderiv i (pderiv i q)) = 0 →
      (∫ u, eval u.val q ∂(μ : Measure (UnitVectors d))) =
        (traceFactor d l : ℝ) * ∫ u : UnitVectors d, eval u.val q * h K u ∂σ

/-- The volume in (4.3), centering, true measure moments and the limit of (4.6). -/
def Recovers (B : Tables d) (σ : Measure (UnitVectors d)) (c : Coefficients n d)
    (y : B.Moments n) (K : Fin n → Shape d) : Prop :=
  (∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → evaluate c t =
    (volume.real (Metric.closedBall (0 : Ambient d) 1))⁻¹ *
      volume.real ((∑ i, t i • K i : Shape d) : Set (Ambient d))) ∧
  (∀ i, ((0 : Ambient d) ∈ K i ∧
    (K i : Set (Ambient d)) ⊆ Metric.closedBall 0 (radius d : ℝ)) ∧
    (d : ℝ) • (∫ u : UnitVectors d, h (K i) u • u.val ∂σ) = 0 ∧
    ∃ μ : FiniteMeasure (UnitVectors d), TraceLaw σ (K i) μ ∧
      ∀ a : B.Mode, (∫ u, eval u.val (MvPolynomial.map (algebraMap ℚ ℝ) (B.basisPoly a))
        ∂(μ : Measure (UnitVectors d))) = y i a) ∧
  (∀ i k (u : UnitVectors d), |eval u.val (B.candidate (y i) k) - h (K i) u| ≤
    (radius d : ℝ) * Real.sqrt (B.errorSq k : ℝ)) ∧
  TendstoUniformly (fun k (x : Fin n × UnitVectors d) => eval x.2.val (B.candidate (y x.1) k))
    (fun x => h (K x.1) x.2) atTop

namespace Results

/-- Theorems 1(iii), 4.2 and 3. One fixed system in each dimension, before
the number of bodies, input array, polynomial or level is supplied. -/
theorem hierarchy :
    ∃ F : ∀ d, Tables d, ComputableTables F ∧
    (∃ f : ℕ × ℕ × ℕ → RationalCode.Code, Computable f ∧ ∀ d k l, 2 ≤ d →
      RationalCode.eval (f (d,k,l)) = (F d).multiplier k l) ∧
    ∀ d, 2 ≤ d →
    let B := F d
    HarmonicTables B ∧ Probes B ∧ RotationLaw B ∧
    (∀ k, 0 < (B.mass k : ℝ) ∧ 0 ≤ (B.errorSq k : ℝ)) ∧
    Tendsto (fun k => (B.errorSq k : ℝ)) atTop (𝓝 0) ∧
    (∀ l, (∀ k, k < l → B.multiplier k l = 0) ∧
      Tendsto (fun k => (B.multiplier k l : ℝ)) atTop (𝓝 1)) ∧
    ∃ σ : Measure (UnitVectors d), SphereLaw σ ∧ ∀ n,
      (∀ c : Coefficients n d, (∀ i, 0 ≤ c i) → c ≠ 0 →
        (c ∈ VolumeLocus n d ↔ ∀ s, AtOrder B ((∑ i, c i)⁻¹ • c) s)) ∧
      (∀ c : Coefficients n d,
        (c ∈ Normalized n d ↔ ∀ s, AtOrder B c s) ∧
        ((∀ s, AtOrder B c s) ↔ ∃ y, Completion B c y) ∧
        ∀ y, Completion B c y ↔ c ∈ Normalized n d ∧ ∃! K, Recovers B σ c y K) ∧
      (∀ p : MvPolynomial (MultiIndex n d) ℚ, B.HasCertificate p ↔
        ∀ c ∈ Normalized n d, 0 < eval₂ (algebraMap ℚ ℝ) c p) ∧
      (∀ (a : Center n d) (r : ℚ), ExteriorBall a r ↔
        0 < r ∧ B.HasCertificate (ballPolynomial a r)) ∧
      (∀ q : Center n d, (fun i => (q i : ℝ)) ∉ VolumeLocus n d ↔ (∃ i, q i < 0) ∨
        ∃ (a : Center n d) (r : ℚ), 0 < r ∧ B.HasCertificate (ballPolynomial a r) ∧
          ∑ i, (q i - (∑ j, q j) * a i) ^ 2 < r ^ 2 * (∑ j, q j) ^ 2) := by sorry

/-- Theorem 3 in dimension one, with the simplex and redundant ball. -/
theorem linear_positivity (p : MvPolynomial (MultiIndex n 1) ℚ) :
    Certified (linearSystem n) p ↔
      ∀ c ∈ Normalized n 1, 0 < eval₂ (algebraMap ℚ ℝ) c p := by sorry

/-- Closed-ball disjointness for the degree-one simplex has a rational certificate. -/
theorem linear_ball (a : Center n 1) (r : ℚ) :
    ExteriorBall a r ↔ 0 < r ∧ Certified (linearSystem n) (ballPolynomial a r) := by sorry

/-- A negative coefficient or a strict violation of a certified inequality detects rejection. -/
theorem linear_rejection (q : Center n 1) :
    (fun i => (q i : ℝ)) ∉ VolumeLocus n 1 ↔ (∃ i, q i < 0) ∨
      ∃ (a : Center n 1) (r : ℚ), 0 < r ∧ Certified (linearSystem n) (ballPolynomial a r) ∧
        ∑ i, (q i - (∑ j, q j) * a i) ^ 2 < r ^ 2 * (∑ j, q j) ^ 2 := by sorry

end Results
end HeineShephard.Entry
