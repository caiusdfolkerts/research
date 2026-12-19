module

public import Mathlib
public import HeineShephard

/-! # Proofs of the statements in the independent Challenge -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Topology Real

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
    ∃ c, Realizes K c ∧ (∀ a, 0 ≤ c a) ∧ ∀ c', Realizes K c' → c' = c := by
  obtain ⟨c, hn, hc⟩ := VolumePolynomials.exists_nonnegative_volume_polynomial K
  exact ⟨c, hc, hn, fun _ h => VolumePolynomials.Realizes.unique h hc⟩

/-- Theorem 1(i) in one variable or one dimension. -/
theorem elementary (hd : 0 < d) (h : n = 1 ∨ d = 1) (c : Coefficients n d) :
    c ∈ VolumeLocus n d ↔ ∀ a, 0 ≤ c a := elementary_cases hd h c

/-- Theorem 3.1. No missing interior indices are allowed. -/
theorem binary (hd : 0 < d) (c : Coefficients 2 d) :
    c ∈ VolumeLocus 2 d ↔
      let a := binaryNormalizedSequence c
      (∀ i ≤ d, 0 ≤ a i) ∧
        ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < d → a (i - 1) * a (j + 1) ≤ a i * a j := binary_criterion hd c

/-- The simplex assertion in Theorem 3.1, including the zero form. -/
theorem simplex_witness (hd : 0 < d) {c : Coefficients 2 d} (hc : c ∈ VolumeLocus 2 d) :
    ∃ K : Fin 2 → Body d, Realizes K c ∧ ∀ i, Simplex (K i) := binary_simplices hd hc

/-- Theorem 3.2, with oriented directions. A segment has two opposite edges. -/
theorem planar (hn : 0 < n) (B : Mat n) (hb : B.IsSymm) :
    (IsMixedArea B ↔ OrderedGram B) ∧
    (IsMixedArea B → B ≠ 0 → PolygonWitness B ((B.rank + 2).choose 2)) := ordered_gram_and_rank hn B hb

/-- The decision criterion on the coefficient array of a symmetric form. -/
theorem planar_array (hn : 0 < n) {B : Mat n} (hb : B.IsSymm)
    (c : Coefficients n 2) (hc : ∀ t, evaluate c t = quad B t) :
    c ∈ VolumeLocus n 2 ↔ OrderedGram B := Planar.ordered_gram_locus hn hb c hc

/-- Four bodies need at most fifteen common oriented directions. -/
theorem fifteen {B : Mat 4} (hb : B.IsSymm) (h : IsMixedArea B) :
    PolygonWitness B 15 := Planar.four_body_bound hb h

end Results
end HeineShephard.Entry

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
    IsSemialgebraic (VolumeLocus n d) ↔ min n d ≤ 2 := (TauCeti.isSemialgebraic_def (s := VolumeLocus n d)).symm.trans (semialgebraic_iff hn hd)

/-- Quantification over auxiliary reals leaves the threshold unchanged. -/
theorem ordered_field (hn : 0 < n) (hd : 0 < d) :
    letI := Ring.compatibleRingOfRing ℝ
    letI := Language.orderStructure ℝ
    (univ : Set ℝ).Definable (Language.ring.sum Language.order) (VolumeLocus n d) ↔ min n d ≤ 2 := ordered_field_iff hn hd

/-- Theorem 2 for four or more bodies. There is no extra function in this language. -/
theorem predicate_alone (hn : 4 ≤ n) (hd : 3 ≤ d) :
    letI := interpretPredicate (VolumeLocus n d) none
    (∅ : Set ℝ).Definable₁ (Predicate.language (VolumeLocus n d) none)
      (range (Int.cast : ℤ → ℝ)) := predicate_defines_integers hn hd

/-- Theorem 1(ii) for the restricted analytic field with exponential, with real parameters. -/
theorem analytic_threshold (hn : 0 < n) (hd : 0 < d) :
    letI := interpretExpansion anExpFamily
    (univ : Set ℝ).Definable (realExpansion anExpFamily) (VolumeLocus n d) ↔ min n d ≤ 2 := anExp_iff hn hd

/-- A single restricted analytic cutoff works simultaneously in every dimension. -/
theorem one_function :
    ∃ g : ℝ → ℝ, RestrictedAnalytic g ∧ ∀ n d : ℕ, 3 ≤ n → 3 ≤ d →
      letI := interpretPredicate (VolumeLocus n d) (some g)
      (∅ : Set ℝ).Definable₁ (Predicate.language (VolumeLocus n d) (some g))
        (range (Int.cast : ℤ → ℝ)) := single_cutoff

/-- Proposition 5.7 for arbitrary o-minimal expansions, allowing all real parameters. -/
theorem obstruction (hn : 3 ≤ n) (hd : 3 ≤ d)
    (L : FirstOrder.Language) [L.Structure ℝ] [FieldDefs L univ] [L.IsOMinimal ℝ]
    (hL : DefinesAn L) : ¬ (univ : Set ℝ).Definable L (VolumeLocus n d) := no_ominimal_expansion hn hd L hL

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
    A.Definable L {x : Fin 2 → ℝ | Real.exp (x 0) = x 1} := ⟨Interaction.Λ_definable hn hd hv, Interaction.lam_definable hn hd hv,
  Interaction.exp_definable hn hd hv⟩

/-- The leading root in Theorem 5.5 exists and is uniquely specified. -/
theorem leading_root : ∃! z : ℂ, IsFirstRoot z := first_root_unique

/-- The error is inside the braces. It tends to zero in absolute value.
The amplitude is independent of L and cannot vanish. -/
theorem oscillatory_term {z : ℂ} (hz : IsFirstRoot z) :
    ∃ (G : ℝ → ℝ) (a : ℂ) (e : ℝ → ℝ), AnalyticAt ℝ G 0 ∧ a ≠ 0 ∧
      Tendsto e atTop (𝓝 0) ∧ ∀ᶠ L in atTop,
        lam (L / 2) - G (1 / L) =
          -(16 * π ^ 2) / (3 * L ^ 3) * Real.exp (-z.im * L) *
            ((a * Complex.exp (↑(z.re * L) * Complex.I)).im + e L) := by
  obtain ⟨G,a,hG,ha,e,he,h⟩ := convolution_asymptotics hz
  exact ⟨G,a,e,hG,ha,he,h⟩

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
        (r : ℝ) ^ 2 * (∑ i, c i) ^ 2 ≤ ∑ i, (c i - (∑ j, c j) * (a i : ℝ)) ^ 2 := equation_1_2 hd c

/-- One semidecision procedure, with both n and d as inputs. -/
theorem uniform_enumeration : REPred BallInput.InFamily := Curvature.Checker.exterior_balls_re

/-- The varying-dimension format includes every rational center and radius. -/
theorem covers_all_balls (a : Center n d) (r : ℚ) :
    ∃ l : List RationalCode.Code, ∃ t : RationalCode.Code,
      BallInput.coefficients n d (l.map RationalCode.eval) = a ∧ RationalCode.eval t = r := Uniform.all_centers a r

/-- Every rational array has a code for the fixed-dimension problem. -/
theorem covers_all_arrays (n d : ℕ) :
    Function.Surjective (rationalDecode (n := n) (d := d)) := MixedVolume.CoefficientCoding.rationalDecode_surjective n d

/-- In each of the semialgebraic cases rational membership is primitive recursive. -/
theorem small_decision (hn : 0 < n) (hd : 0 < d) (h : min n d ≤ 2) :
    PrimrecPred (fun c : ArrayCode n d => Realizable c) := Decision.small_primrec hn hd h

/-- Theorem 6.4, for the full rational input space. -/
theorem membership (hn : 17 ≤ n) (hd : 3 ≤ d) :
    REPred (fun c : ArrayCode n d => ¬Realizable c) ∧
    (∀ p : ℕ → Prop, REPred (fun i => ¬p i) → p ≤₀ (fun c : ArrayCode n d => Realizable c)) ∧
    ¬ ComputablePred (fun c : ArrayCode n d => Realizable c) := by
  have h := Arithmetic.General.Printed.signed_complete hn hd
  exact ⟨h.1,h.2,Arithmetic.many_undecidable hn hd⟩

/-- The bounds following Question 2. -/
theorem cubic_threshold :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 17 ∧ ∀ n, (¬ ComputablePred (fun c : ArrayCode n 3 => Realizable c)) ↔ m ≤ n := Arithmetic.question_two_bounds

/-- Every integer polynomial in finitely many indexed variables has a code. -/
theorem covers_all_polynomials : Function.Surjective IntegerInput.polynomial := Hilbert.polynomial_surjective

/-- Undecidability in both directions, with integer solutions and unbounded arity. -/
theorem hilbert (hn : 17 ≤ n) (hd : 3 ≤ d) :
    (IntegerInput.Solvable ≤₀ (fun c : ArrayCode n d => ¬Realizable c)) ∧
    ((fun c : ArrayCode n d => ¬Realizable c) ≤₀ IntegerInput.Solvable) := hilbert_equivalence hn hd

end Results
end HeineShephard.Entry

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
          ∑ i, (q i - (∑ j, q j) * a i) ^ 2 < r ^ 2 * (∑ j, q j) ^ 2) := by
  refine ⟨Curvature.Data.tables, ?_, ?_, fun d hd => ?_⟩
  · obtain ⟨f, hf, he⟩ := Curvature.Data.query_computable
    refine ⟨fun x => let u := f x
                     (u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1), ?_, ?_⟩
    · exact (Computable.fst.comp hf).pair
        ((Computable.fst.comp (Computable.snd.comp hf)).pair
        ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hf))).pair
        ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.snd.comp hf)))).pair
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.snd.comp (Computable.snd.comp hf))))))))
    · intro d k l b _
      obtain ⟨hQ, hrow, hprobe⟩ := Curvature.Data.query_spec d k l b
      have eq := (he (d,k,l,b)).trans hQ
      let u := f (d,k,l,b)
      have h : (u.1, u.2.1.map RationalCode.eval, RationalCode.eval u.2.2.1,
          RationalCode.eval u.2.2.2.1, RationalCode.eval u.2.2.2.2.1) =
          ((Curvature.Data.tables d).count l, Curvature.Data.row d l b,
           (Curvature.Data.tables d).mass k, (Curvature.Data.tables d).multiplier k l,
           Curvature.Data.probeCoordinate d k b) :=
        congrArg (fun v : Curvature.Data.Response =>
          (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1)) eq
      simp only [Prod.mk.injEq] at h
      refine ⟨h.1, ?_, h.2.2.1, h.2.2.2.1, fun hb => h.2.2.2.2.trans (hprobe hb)⟩
      exact (congrArg (Curvature.Data.polynomial d l) h.2.1).trans hrow
  · obtain ⟨f, hf, he⟩ := Curvature.Data.multiplier_computable
    refine ⟨f, hf, fun d k l hd => ?_⟩
    have hb := Curvature.Data.tables_valid hd
    exact_mod_cast (he d k l hb.pos).trans (hb.multiplier k l).symm
  let B := Curvature.Data.tables d
  have hb : B.Valid := Curvature.Data.tables_valid hd
  refine ⟨?_, ⟨hb.unit, hb.dense⟩, ?_, ?_, hb.tendsto_errorSq, ?_, σ d,
    ⟨sphere_probability hb.pos, integral_sphere_eval hb.pos⟩, fun n => ?_⟩
  · refine ⟨(hb.basis 0).constant rfl, fun l =>
      ⟨(hb.basis l).cardinal, fun b hbl => ?_, (hb.basis l).orthogonal⟩⟩
    have hh := mem_harmonicSubmodule_iff.mp ((hb.basis l).harmonic b hbl)
    exact ⟨(hb.basis l).nonzero b hbl, hh.1, (laplacian_apply _).symm.trans hh.2⟩
  · exact ⟨haar d, inferInstance, inferInstance, fun k => ⟨hb.mass k, hb.harmonic_average k⟩⟩
  · intro k
    rw [hb.mass, hb.errorSq]
    exact ⟨mass_pos hb.pos k, errorSq_nonneg hb.pos k⟩
  · refine fun l => ⟨fun k hkl => ?_, hb.tendsto_multiplier l⟩
    exact_mod_cast (hb.multiplier k l).trans (multiplier_cutoff hd hkl)
  · have hlevels (c : Coefficients n d) : c ∈ Normalized n d ↔ ∀ s, AtOrder B c s :=
      (all_levels hb c).symm.trans (forall_congr' (B.feasible_iff_finite c))
    refine ⟨hb.normalized_criterion, fun c => ⟨hlevels c, B.finite_completion c, fun y => ?_⟩,
      basis_certificate_iff hb, fun a r => ?_, fun q => ?_⟩
    · constructor
      · intro hy
        have hrec := hb.of_restricted c y hy
        simp only [trace_iff_pairings, steiner, Curvature.support,
          ConvexBody.innerSupportFun_def] at hrec
        exact ⟨(hlevels c).mpr ((B.finite_completion c).mpr ⟨y, hy⟩), hrec⟩
      · rintro ⟨hc, K, ⟨he, hm, -⟩, -⟩
        have hk : B.RealizesMoments c y K := by
          constructor
          · apply VolumePolynomials.coefficients_eq_of_evaluate_nonneg
            intro t ht
            exact (eval_normalized K t ht).trans (he t ht).symm
          · intro i
            obtain ⟨hr, h0, μ, hμ, hy⟩ := hm i
            refine ⟨hr, (centered_iff hb.pos _).mpr ?_, μ, (trace_iff_pairings _ _).mpr ?_, hy⟩
            · simp only [steiner, Curvature.support, ConvexBody.innerSupportFun_def]
              exact h0
            · simp only [Curvature.support, ConvexBody.innerSupportFun_def]
              exact hμ
        obtain ⟨hk,hm'⟩ := hb.realizesMoments_iff.mp hk
        have hy : (fun i => B.bodyMoments (K i)) = y := funext fun i => (hm' i).2.2
        rw [← hy]
        intro s
        apply B.passes_iff_allowed.mp
        exact hb.compatible_of_normalized (mem_normalized.mp hc).1 hk
          (fun i => ⟨(hm' i).2.1, (hm' i).1⟩) s
    · exact (certified_ball_iff hb.pos a r).trans
        (and_congr Iff.rfl (any_valid_basis hb _))
    · have hq := rational_nonmember_iff hb.pos q
      simp only [any_valid_basis hb] at hq
      exact hq

/-- Theorem 3 in dimension one, with the simplex and redundant ball. -/
theorem linear_positivity (p : MvPolynomial (MultiIndex n 1) ℚ) :
    Certified (linearSystem n) p ↔
      ∀ c ∈ Normalized n 1, 0 < eval₂ (algebraMap ℚ ℝ) c p := linear_certificate_iff p

/-- Closed-ball disjointness for the degree-one simplex has a rational certificate. -/
theorem linear_ball (a : Center n 1) (r : ℚ) :
    ExteriorBall a r ↔ 0 < r ∧ Certified (linearSystem n) (ballPolynomial a r) := certified_ball_iff (by decide : 0 < 1) a r

/-- A negative coefficient or a strict violation of a certified inequality detects rejection. -/
theorem linear_rejection (q : Center n 1) :
    (fun i => (q i : ℝ)) ∉ VolumeLocus n 1 ↔ (∃ i, q i < 0) ∨
      ∃ (a : Center n 1) (r : ℚ), 0 < r ∧ Certified (linearSystem n) (ballPolynomial a r) ∧
        ∑ i, (q i - (∑ j, q j) * a i) ^ 2 < r ^ 2 * (∑ j, q j) ^ 2 := rational_nonmember_iff (by decide : 0 < 1) q

end Results
end HeineShephard.Entry
