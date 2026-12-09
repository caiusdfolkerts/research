module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Matrix
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Tauto
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.Nat.Find
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Topology.Order.Compact
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Order.Filter.Finite
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Algebra.BigOperators.Finsupp.Fin
public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.List.FinRange
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.List.Sublists
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Volume polynomials and the Heine–Shephard problem

A homogeneous real polynomial is a volume polynomial if it is the volume of a
nonnegative Minkowski combination of compact convex sets at every weight. These
statements express the characterization using the normalized mixed entries, the
attained sharp constants, their finite grid bounds, and the rational inequalities
returned by the executable enumerator.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Finset Filter
open scoped Pointwise BigOperators ENNReal Topology

namespace VolumePolynomials

/-- The Euclidean coordinate space of dimension d. -/
abbrev Space (d : ℕ) := Fin d → ℝ

/-- A nonempty compact convex set in the coordinate space. -/
abbrev Body (d : ℕ) := ConvexBody (Space d)

/-- An exponent vector of total degree d with n coordinates. -/
abbrev MultiIndex (n d : ℕ) :=
  {α : Fin n → Fin (d + 1) // ∑ i, (α i : ℕ) = d}

/-- Real arrays indexed by those exponent vectors. -/
abbrev Coefficients (n d : ℕ) := MultiIndex n d → ℝ

/-- The same exponent vector as a finitely supported function. -/
def exponent {n d : ℕ} (α : MultiIndex n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (α.1 i : ℕ))

/-- Evaluation of the monomial expansion of an ordinary coefficient array. -/
def evaluate {n d : ℕ} (c : Coefficients n d) (t : Fin n → ℝ) : ℝ :=
  ∑ α, c α * ∏ i, t i ^ (α.1 i : ℕ)

/-- The Minkowski sum of the bodies with the given scalar weights. -/
def weightedSum {n d : ℕ} (K : Fin n → Body d) (t : Fin n → ℝ) : Body d :=
  ∑ i, t i • K i

/-- Lebesgue volume of a compact convex set. -/
def bodyVolume {d : ℕ} (K : Body d) : ℝ := volume.real (K : Set (Space d))

/-- The volume of the weighted Minkowski sum. -/
def volumeFunction {n d : ℕ} (K : Fin n → Body d) (t : Fin n → ℝ) : ℝ :=
  bodyVolume (weightedSum K t)

/-- Every nonnegative weight gives the volume specified by the ordinary coefficients. -/
def Realizes {n d : ℕ} (K : Fin n → Body d) (c : Coefficients n d) : Prop :=
  ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → evaluate c t = volumeFunction K t

/-- Ordinary coefficient arrays realized by tuples of convex bodies. -/
def VolumeLocus (n d : ℕ) : Set (Coefficients n d) := {c | ∃ K, Realizes K c}

/-- The coefficients of the homogeneous monomials. -/
def coefficientsOfPolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) : Coefficients n d :=
  fun α => p.coeff (exponent α)
end VolumePolynomials
namespace Diagonal.Separation
variable {ι : Type*} [Fintype ι]
/-- The sum of weights times the squares of the mixed entries. -/
def energy (w x : ι → ℝ) : ℝ := ∑ i, w i * (x i)^2
end Diagonal.Separation
namespace Diagonal.GridBounds
open Diagonal.Separation (energy)
variable {ι : Type*} [Fintype ι]
/-- The weighted linear numerator on an ordinary coefficient array. -/
def linearValue (ℓ p : ι → ℝ) : ℝ := ∑ i, ℓ i * p i

/-- The square of the linear numerator divided by weighted energy. -/
noncomputable def ratio (h ℓ p : ι → ℝ) : ℝ := (linearValue ℓ p)^2 / energy h p

/-- The maximum among the finitely many weights. -/
noncomputable def maxWeight [Nonempty ι] (h : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h

/-- The integer ceiling of the square root of the maximum weight times the sum of reciprocal weights. -/
noncomputable def errorCoefficient [Nonempty ι] (h : ι → ℝ) : ℕ :=
  ⌈Real.sqrt (maxWeight h * ∑ i, (h i)⁻¹)⌉₊

/-- The supremum of the weighted ratio on a set of ordinary coefficient arrays. -/
noncomputable def best (h ℓ : ι → ℝ) (S : Set (ι → ℝ)) : ℝ :=
  sSup (ratio h ℓ '' S)
end Diagonal.GridBounds
namespace Diagonal.Geometry.RationalTests
open VolumePolynomials
/-- Exponent vectors indexing the mixed volumes. -/
abbrev Labels (n d : ℕ) := MultiIndex n d

/-- A selected numerator, rational weights, an upper bound, and a finite certificate level. -/
abbrev Descriptor (n d : ℕ) := Finset (Labels n d) × (Labels n d → ℚ) × ℚ × ℕ

/-- The executable rational test enumerator, supplied in the Solution and compared as a definition.
It decodes a descriptor and accepts it only if its finite rational certificate bounds the sharp constant.
The recognition theorem constrains its output in positive degree with at least one variable, for every homogeneous polynomial and every exponent. -/
def enumerate (n d : ℕ) (k : ℕ) : Option (Descriptor n d) := by sorry
end Diagonal.Geometry.RationalTests
namespace Diagonal.Geometry
open VolumePolynomials
open Diagonal.Separation (energy)
/-- The multinomial coefficient that converts a mixed entry to an ordinary coefficient. -/
def multiplicity {n d : ℕ} (α : MultiIndex n d) : ℕ :=
  Nat.multinomial Finset.univ (fun i => (α.val i : ℕ))

/-- The ordinary polynomial coefficients corresponding to the given mixed entries. -/
def ordinary {n d : ℕ} (v : Coefficients n d) : Coefficients n d :=
  fun α => (multiplicity α : ℝ) * v α

/-- Mixed entries whose corresponding ordinary coefficients are realizable. -/
def mixedLocus (n d : ℕ) : Set (Coefficients n d) :=
  ordinary ⁻¹' VolumeLocus n d

/-- The mixed-locus section on which the sum of the entries is one. -/
def mixedSlice (n d : ℕ) : Set (Coefficients n d) :=
  {v | v ∈ mixedLocus n d ∧ ∑ α, v α = 1}

/-- The selected square numerator divided by the weighted diagonal energy. -/
def ratio {ι : Type*} [Fintype ι] (J : Finset ι) (w v : ι → ℝ) : ℝ :=
  (∑ i ∈ J, v i)^2 / energy w v

/-- The supremum of the ratio over the normalized realizable mixed arrays. -/
def sharpConstant (n d : ℕ) (J : Finset (MultiIndex n d)) (w : Coefficients n d) : ℝ :=
  sSup (ratio J w '' mixedSlice n d)

/-- Remove the multinomial factors from the ordinary coefficient array. -/
def fromOrdinary {n d : ℕ} (p : Coefficients n d) : Coefficients n d :=
  fun i => p i / (multiplicity i : ℝ)

/-- Convert the quadratic denominator to ordinary coefficient coordinates. -/
def meshWeight {n d : ℕ} (w : Coefficients n d) : Coefficients n d :=
  fun i => w i / (multiplicity i : ℝ)^2

/-- Convert the selected-sum numerator to ordinary coefficient coordinates. -/
def meshNumerator {n d : ℕ} (J : Finset (MultiIndex n d)) : Coefficients n d :=
  fun i => if i ∈ J then (multiplicity i : ℝ)⁻¹ else 0

/-- The finite lattice points of mesh 1/m in the closed coordinate box from zero to two. -/
def gridPoints (d m : ℕ) : Finset (Fin d → ℝ) := by
  classical
  exact Finset.univ.image (fun a : Fin d → Fin (2*m+1) => fun i => (a i : ℝ) / m)

/-- Every body in the tuple is a convex hull of a nonempty finite set of grid points. -/
def IsGridTuple {n d : ℕ} (m : ℕ) (P : Fin n → Body d) : Prop :=
  ∀ i, ∃ V : Finset (Space d), V.Nonempty ∧ V ⊆ gridPoints d m ∧
    (P i : Set (Space d)) = convexHull ℝ (V : Set (Space d))

/-- The multiplicative volume rounding factor for mesh 1/m. -/
def meshRho (n d m : ℕ) : ℝ := (1 + Nat.cast (R := ℝ) 2 * (d : ℝ) * n / m)^d

/-- Normalize every nonzero ordinary coefficient array of a tuple of grid polytopes. -/
def ordinaryGridSlice (n d m : ℕ) : Set (Coefficients n d) :=
  {q | ∃ (P : Fin n → Body d) (e : Coefficients n d),
    IsGridTuple m P ∧ Realizes P e ∧ 0 < ∑ α, e α ∧ q = (∑ α, e α)⁻¹ • e}

/-- There is an exponent vector when the number of variables is positive. -/
theorem positive_labels_index_nonempty (n d : ℕ) (hn : 0 < n) :
    Nonempty (MultiIndex n d) := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let f : Fin n → Fin (d+1) := fun j => if i = j then ⟨d, Nat.lt_succ_self _⟩ else 0
  refine ⟨⟨f, ?_⟩⟩
  have he (j) : (f j : ℕ) = if i = j then d else 0 := by
    by_cases h : i = j <;> simp [f, h]
  simp [he]

/-- The largest weighted ratio on normalized arrays arising from the finite grid. -/
def gridConstant (n d m : ℕ) (J : Finset (MultiIndex n d)) (w : Coefficients n d) : ℝ :=
  GridBounds.best (meshWeight w) (meshNumerator J) (ordinaryGridSlice n d m)

/-- The grid lower bound inflated by the explicit error coefficient. -/
def upperGridConstant {n d : ℕ} (hn : 0 < n) (m : ℕ) (J : Finset (MultiIndex n d))
    (w : Coefficients n d) : ℝ :=
  letI := positive_labels_index_nonempty n d hn
  (1 + (GridBounds.errorCoefficient (meshWeight w) : ℝ) * (meshRho n d m - 1))^2 *
    gridConstant n d m J w

/-- The polynomial agrees with Minkowski volume on every nonnegative weight vector. -/
def IsVolumePolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ K : Fin n → Body d, ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
    MvPolynomial.eval t p = bodyVolume (weightedSum K t)

/-- The normalized mixed-volume entries of the polynomial. -/
def mixedEntries {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Coefficients n d :=
  fromOrdinary (coefficientsOfPolynomial p)

/-- Theorem 1: all sharp diagonal inequalities and nonnegative mixed entries characterize realizability. -/
theorem polynomial_iff_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔
      (∀ α, 0 ≤ mixedEntries d p α) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ i, 0 < w i) →
        (∑ i ∈ J, mixedEntries d p i)^2 ≤ sharpConstant n d J (fun i => (w i : ℝ)) *
          Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) := by sorry

/-- Theorem 1: a realizable mixed array attains the sharp constant. -/
theorem sharpConstant_attained (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ α, 0 < w α) :
    ∃ z ∈ mixedSlice n d, sharpConstant n d J w = ratio J w z ∧
      ∀ y ∈ mixedSlice n d, ratio J w y ≤ ratio J w z := by sorry

/-- Theorem 1: the inequalities with the full numerator already characterize the mixed locus. -/
theorem mixedLocus_iff_full_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    v ∈ mixedLocus n d ↔ (∀ α, 0 ≤ v α) ∧
      ∀ w : MultiIndex n d → ℚ, (∀ α, 0 < w α) →
        (∑ α, v α)^2 ≤ sharpConstant n d Finset.univ (fun α => (w α : ℝ)) *
          energy (fun α => (w α : ℝ)) v := by sorry

/-- The finite lower estimate and the explicit inflated upper estimate bound the sharp constant. -/
theorem geometric_grid_bracket {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ i, 0 < w i) :
    gridConstant n d m J w ≤ sharpConstant n d J w ∧
      sharpConstant n d J w ≤ upperGridConstant hn m J w := by sorry

/-- Both estimates converge to the sharp constant as the mesh tends to zero. -/
theorem geometric_grid_limits {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ i, 0 < w i) :
    Tendsto (fun m => gridConstant n d (m+1) J w) atTop (𝓝 (sharpConstant n d J w)) ∧
    Tendsto (fun m => upperGridConstant hn (m+1) J w) atTop (𝓝 (sharpConstant n d J w)) := by sorry

/-- Replacing the sharp constants by their finite-grid upper bounds preserves the characterization. -/
theorem realizes_iff_upper_grid_tests {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    (∃ K : Fin n → Body d, Realizes K (ordinary v)) ↔ (∀ i, 0 ≤ v i) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ i, 0 < w i) →
        ∀ m : ℕ, (∑ i ∈ J, v i)^2 ≤ upperGridConstant hn (m+1) J (fun i => (w i : ℝ)) *
          Separation.energy (fun i => (w i : ℝ)) v := by sorry

/-- The rational test family characterizes realizability, including zero degree and zero variables. -/
theorem polynomial_iff {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔
      if d = 0 then p = 1 else if n = 0 then p = 0 else
        (∀ i, 0 ≤ mixedEntries d p i) ∧
        ∀ (k : ℕ) (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ) (a : ℚ) (l : ℕ),
          RationalTests.enumerate n d k = some (J,w,a,l) →
          (∑ i ∈ J, mixedEntries d p i)^2 ≤ (a : ℝ) *
            Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) := by sorry
end Diagonal.Geometry
