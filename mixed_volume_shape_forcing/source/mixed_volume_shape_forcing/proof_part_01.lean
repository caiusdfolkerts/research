module

/- Candidate source-preserving assembly. This file is not a verification report. -/
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.FieldSimp
public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.NormCast
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.Abel
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Tactic.Tauto
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Data.Nat.Find
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.BigOperators.Finsupp.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Data.List.Range
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Matrix
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Data.List.SignVariations
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.SetNotation
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.Sign
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Order.Fin.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Finsupp.Fin
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Multiset.UnionInter
public import Mathlib.Data.Fintype.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.FinRange
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Tactic.GCongr
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.Order.Zorn
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Tactic.ByContra
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.Algebra.Order.Group.Finset
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Order
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.NumberTheory.Niven
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Sublists
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Logic.Encodable.Pi
public meta import Lean.Elab.Command
public meta import Lean.AddDecl
public meta import Lean.Data.Json
public meta import Lean.Util.FoldConsts
public meta import Lean.Meta.Tactic.AuxLemma
meta import all Lean.Meta.Match.Match
public meta import Lean.Util.CollectAxioms
public meta import Lean.Meta.Basic
public meta import Lean.Meta.RecExt
public meta import Lean.Compiler.Old


set_option Elab.async false

/- BEGIN SOURCE: VolumePolynomials/Definitions.lean -/
section

@[expose] public section

/-!
# Literal geometric semantics for volume-polynomial coefficients

The carrier is the actual set of points in `ℝᵈ`, with Mathlib's product Lebesgue
measure. `ConvexBody` means nonempty, compact, convex; it does not require
nonempty interior. No mixed-volume axioms or realization hypotheses are built
into the definitions below.
-/

noncomputable section

open Set MeasureTheory Finset
open scoped Pointwise BigOperators ENNReal

namespace VolumePolynomials

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Body (d : ℕ) := ConvexBody (Space d)

/-- Exactly the multi-indices of total degree `d`. The coordinate bound is
redundant mathematically, and makes the finiteness instance explicit. -/
abbrev MultiIndex (n d : ℕ) :=
  {α : Fin n → Fin (d + 1) // ∑ i, (α i : ℕ) = d}

abbrev Coefficients (n d : ℕ) := MultiIndex n d → ℝ

def exponent {n d : ℕ} (α : MultiIndex n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (α.1 i : ℕ))

@[simp] theorem exponent_apply {n d : ℕ} (α : MultiIndex n d) (i : Fin n) :
    exponent α i = (α.1 i : ℕ) := by simp [exponent]

theorem exponent_injective {n d : ℕ} : Function.Injective (exponent (n := n) (d := d)) := by
  intro α β h
  apply Subtype.ext
  funext i
  apply Fin.ext
  simpa using congrArg (fun e : Fin n →₀ ℕ => e i) h

def coefficientPolynomial {n d : ℕ} (c : Coefficients n d) : MvPolynomial (Fin n) ℝ :=
  ∑ α, MvPolynomial.monomial (exponent α) (c α)

def evaluate {n d : ℕ} (c : Coefficients n d) (t : Fin n → ℝ) : ℝ :=
  ∑ α, c α * ∏ i, t i ^ (α.1 i : ℕ)

theorem evaluate_eq_polynomial_eval {n d : ℕ} (c : Coefficients n d) (t : Fin n → ℝ) :
    evaluate c t = MvPolynomial.eval t (coefficientPolynomial c) := by
  classical
  simp only [evaluate, coefficientPolynomial, MvPolynomial.eval_sum,
    MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [exponent_apply]

@[simp] theorem coefficientPolynomial_coeff {n d : ℕ} (c : Coefficients n d)
    (α : MultiIndex n d) : (coefficientPolynomial c).coeff (exponent α) = c α := by
  classical
  simp [coefficientPolynomial, MvPolynomial.coeff_monomial, exponent_injective.eq_iff]

theorem coefficientPolynomial_injective {n d : ℕ} :
    Function.Injective (coefficientPolynomial (n := n) (d := d)) := by
  intro c e h
  funext α
  simpa using congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff (exponent α)) h

/-- The geometric definition determines every coefficient, even though weights
are only required to be nonnegative. The proof uses the infinite positive
orthant, not a finite-instance check. -/
theorem coefficients_eq_of_evaluate_nonneg {n d : ℕ} {c e : Coefficients n d}
    (h : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → evaluate c t = evaluate e t) : c = e := by
  apply coefficientPolynomial_injective
  apply MvPolynomial.funext_set (fun _ => Set.Ici (0 : ℝ)) (fun _ => Set.Ici_infinite 0)
  intro t ht
  simpa only [← evaluate_eq_polynomial_eval] using h t (fun i => ht i (Set.mem_univ i))

@[simp] theorem degree_exponent {n d : ℕ} (α : MultiIndex n d) :
    (exponent α).degree = d := by
  simpa only [Finsupp.degree_eq_sum, exponent_apply] using α.2

theorem coefficientPolynomial_homogeneous {n d : ℕ} (c : Coefficients n d) :
    (coefficientPolynomial c).IsHomogeneous d := by
  apply MvPolynomial.IsHomogeneous.sum
  intro α _
  exact MvPolynomial.isHomogeneous_monomial (c α) (degree_exponent α)

def weightedSum {n d : ℕ} (K : Fin n → Body d) (t : Fin n → ℝ) : Body d :=
  ∑ i, t i • K i

def bodyVolume {d : ℕ} (K : Body d) : ℝ := volume.real (K : Set (Space d))

def volumeFunction {n d : ℕ} (K : Fin n → Body d) (t : Fin n → ℝ) : ℝ :=
  bodyVolume (weightedSum K t)

/-- The paper's realization condition, with every nonnegative real weight
universally quantified. This does not mean merely matching finitely many samples. -/
def Realizes {n d : ℕ} (K : Fin n → Body d) (c : Coefficients n d) : Prop :=
  ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → evaluate c t = volumeFunction K t

def VolumeLocus (n d : ℕ) : Set (Coefficients n d) := {c | ∃ K, Realizes K c}

@[simp] theorem mem_volumeLocus {n d : ℕ} {c : Coefficients n d} :
    c ∈ VolumeLocus n d ↔ ∃ K, Realizes K c := Iff.rfl

theorem bodyVolume_nonneg {d : ℕ} (K : Body d) : 0 ≤ bodyVolume K :=
  ENNReal.toReal_nonneg

theorem bodyVolume_finite {d : ℕ} (K : Body d) : volume (K : Set (Space d)) ≠ ∞ :=
  K.isCompact.measure_lt_top.ne

theorem bodyVolume_smul {d : ℕ} (K : Body d) {r : ℝ} (hr : 0 ≤ r) :
    bodyVolume (r • K) = r ^ d * bodyVolume K := by
  simp only [bodyVolume, Measure.real, ConvexBody.coe_smul]
  rw [Measure.addHaar_smul_of_nonneg volume hr]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal, pow_nonneg hr]

@[simp] theorem evaluate_one {n d : ℕ} (c : Coefficients n d) :
    evaluate c (fun _ => 1) = ∑ α, c α := by simp [evaluate]

@[simp] theorem weightedSum_one {n d : ℕ} (K : Fin n → Body d) :
    weightedSum K (fun _ => 1) = ∑ i, K i := by simp [weightedSum]

theorem Realizes.sum_coefficients {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (h : Realizes K c) :
    ∑ α, c α = bodyVolume (∑ i, K i) := by
  simpa [volumeFunction] using h (fun _ => 1) (fun _ => zero_le_one)

theorem Realizes.sum_coefficients_nonneg {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (h : Realizes K c) : 0 ≤ ∑ α, c α := by
  rw [h.sum_coefficients]
  exact bodyVolume_nonneg _

theorem Realizes.evaluate_nonneg {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (h : Realizes K c) {t : Fin n → ℝ}
    (ht : ∀ i, 0 ≤ t i) : 0 ≤ evaluate c t := by
  rw [h t ht]
  exact bodyVolume_nonneg _

theorem Realizes.unique {n d : ℕ} {K : Fin n → Body d} {c e : Coefficients n d}
    (hc : Realizes K c) (he : Realizes K e) : c = e := by
  apply coefficients_eq_of_evaluate_nonneg
  intro t ht
  exact (hc t ht).trans (he t ht).symm

end VolumePolynomials
end -- closes the original EOF section from source line 20
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/Definitions.lean -/

/- BEGIN SOURCE: VolumePolynomials/Holonomy.lean -/
section


@[expose] public section
noncomputable section

/-!
Algebraic lemmas for Section 7 of Volume polynomials and the Heine–Shephard problem.
This file does not assert the geometric realization theorem or the natural-boundary theorem.
-/

namespace VolumePolynomials.Holonomy

/-- The return map in equation (7.1), expressed in planar coordinates. -/
def returnMap (p : ℝ × ℝ) : ℝ × ℝ := (p.2, -p.1 + (2 / 3 : ℝ) * p.2)

/-- The positive quadratic form preserved by the return map, equation (7.9). -/
def preservedForm (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - (2 / 3 : ℝ) * p.1 * p.2 + p.2 ^ 2

theorem preservedForm_eq_squares (p : ℝ × ℝ) :
    preservedForm p = (p.1 - p.2 / 3)^2 + (8 / 9 : ℝ) * p.2^2 := by
  dsimp [preservedForm]
  ring

theorem preservedForm_nonneg (p : ℝ × ℝ) : 0 ≤ preservedForm p := by
  rw [preservedForm_eq_squares]
  positivity

theorem preservedForm_eq_zero_iff (p : ℝ × ℝ) : preservedForm p = 0 ↔ p = 0 := by
  constructor
  · intro h
    rw [preservedForm_eq_squares] at h
    have hy : p.2 = 0 := by nlinarith [sq_nonneg (p.1 - p.2 / 3), sq_nonneg p.2]
    have hx : p.1 = 0 := by simpa [hy] using h
    exact Prod.ext hx hy
  · rintro rfl
    norm_num [preservedForm]

theorem preservedForm_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < preservedForm p := by
  exact lt_of_le_of_ne (preservedForm_nonneg p)
    (fun h => hp ((preservedForm_eq_zero_iff p).mp h.symm))

theorem returnMap_preserves (p : ℝ × ℝ) :
    preservedForm (returnMap p) = preservedForm p := by
  dsimp [returnMap, preservedForm]
  ring

/-- `I - lam M` has positive determinant for every real parameter lam. -/
theorem fixed_translation_determinant_pos (lam : ℝ) :
    0 < 1 - (2 / 3 : ℝ) * lam + lam ^ 2 := by
  nlinarith [sq_nonneg (lam - 1/3)]

/-- Integral recurrence obtained from `3 M`; `b(n+1)` has no factors of three. -/
def b : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * b (n + 1) - 9 * b n

@[simp] theorem b_zero : b 0 = 0 := rfl
@[simp] theorem b_one : b 1 = 1 := rfl
@[simp] theorem b_recurrence (n : ℕ) : b (n + 2) = 2 * b (n + 1) - 9 * b n := rfl

theorem b_mod_three (n : ℕ) : (b (n + 1) : ZMod 3) = (2 : ZMod 3)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [show n + 1 + 1 = n + 2 by omega, b_recurrence]
      push_cast
      rw [show (9 : ZMod 3) = 0 by decide, zero_mul, sub_zero, ih, pow_succ]
      ring

theorem b_succ_ne_zero (n : ℕ) : b (n + 1) ≠ 0 := by
  intro h
  have hm := b_mod_three n
  rw [h] at hm
  simp only [Int.cast_zero] at hm
  have hunit : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  exact (hunit.pow n).ne_zero hm.symm

/-- The return map bundled as a continuous linear map. -/
def returnContinuous : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) where
  toFun := returnMap
  map_add' := by
    intro p q
    ext <;> simp only [returnMap, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' := by
    intro c p
    ext <;> simp only [returnMap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply] <;> ring
  cont := continuous_snd.prodMk
    (continuous_fst.neg.add (continuous_const.mul continuous_snd))

@[simp] theorem returnContinuous_apply (p : ℝ × ℝ) : returnContinuous p = returnMap p := rfl

/-- Orbit of the generating vector e₁ under the actual matrix M. -/
def orbit : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 => returnMap (orbit n)

@[simp] theorem orbit_zero : orbit 0 = (1, 0) := rfl
@[simp] theorem orbit_succ (n : ℕ) : orbit (n + 1) = returnMap (orbit n) := rfl

theorem orbit_form (n : ℕ) : preservedForm (orbit n) = 1 := by
  induction n with
  | zero => norm_num [orbit, preservedForm]
  | succ n ih => rw [orbit_succ, returnMap_preserves, ih]

theorem orbit_norm_le (n : ℕ) : ‖orbit n‖ ≤ 2 := by
  have hq := orbit_form n
  have hx : (8/9 : ℝ) * (orbit n).1^2 ≤ preservedForm (orbit n) := by
    dsimp [preservedForm]
    nlinarith [sq_nonneg ((orbit n).2 - (orbit n).1/3)]
  have hy : (8/9 : ℝ) * (orbit n).2^2 ≤ preservedForm (orbit n) := by
    dsimp [preservedForm]
    nlinarith [sq_nonneg ((orbit n).1 - (orbit n).2/3)]
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

theorem orbit_eq_rational (n : ℕ) :
    orbit (n + 1) =
      (-3 * (b n : ℝ) / (3 : ℝ)^n, -(b (n + 1) : ℝ) / (3 : ℝ)^n) := by
  induction n with
  | zero => norm_num [orbit, returnMap, b]
  | succ n ih =>
      rw [orbit_succ, ih]
      ext <;> simp only [returnMap, Prod.fst, Prod.snd]
      · rw [pow_succ]
        field_simp
      · rw [show n + 1 + 1 = n + 2 by omega, b_recurrence, pow_succ]
        push_cast
        field_simp
        ring

theorem orbit_succ_snd_ne_zero (n : ℕ) : (orbit (n + 1)).2 ≠ 0 := by
  rw [orbit_eq_rational]
  dsimp
  exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast b_succ_ne_zero n))
    (pow_ne_zero n (by norm_num))

/-- The standard oriented determinant on the plane. -/
def det (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

theorem det_returnMap (p q : ℝ × ℝ) :
    det (returnMap p) (returnMap q) = det p q := by
  dsimp [returnMap, det]
  ring

theorem det_orbit_add (i n : ℕ) : det (orbit i) (orbit (i + n)) = (orbit n).2 := by
  induction i with
  | zero => simp [det, orbit_zero]
  | succ i ih =>
      rw [show i + 1 + n = (i + n) + 1 by omega, orbit_succ, orbit_succ,
        det_returnMap, ih]

theorem det_orbit_ne_zero {i j : ℕ} (hij : i ≠ j) : det (orbit i) (orbit j) ≠ 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    simpa [Nat.add_assoc] using
      (show det (orbit i) (orbit (i + (n + 1))) ≠ 0 by
        rw [det_orbit_add]
        exact orbit_succ_snd_ne_zero n)
  · have hswap : det (orbit j) (orbit i) ≠ 0 := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      simpa [Nat.add_assoc] using
        (show det (orbit j) (orbit (j + (n + 1))) ≠ 0 by
          rw [det_orbit_add]
          exact orbit_succ_snd_ne_zero n)
    intro h
    apply hswap
    dsimp [det] at *
    linarith

#print axioms returnMap_preserves
#print axioms b_succ_ne_zero
#print axioms det_orbit_ne_zero

end VolumePolynomials.Holonomy
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 16
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/Holonomy.lean -/

/- BEGIN SOURCE: VolumePolynomials/HolonomyCoordinates.lean -/
section


@[expose] public section
noncomputable section

namespace VolumePolynomials.Holonomy

abbrev Plane := ℝ × ℝ

/-- Coordinate form of projection from the xy-plane to the xz-plane along v. -/
def transport01 : Plane ≃L[ℝ] Plane where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

/-- Coordinate form of projection from the xz-plane to the yz-plane along w. -/
def transport12 : Plane ≃L[ℝ] Plane where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd

/-- Coordinate form of projection from the yz-plane to the xy-plane along z. -/
def transport20 : Plane ≃L[ℝ] Plane where
  toFun p := (-p.2, p.1 - (2 / 3 : ℝ) * p.2)
  invFun p := (p.2 - (2 / 3 : ℝ) * p.1, -p.1)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> simp only [Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, RingHom.id_apply] <;> ring
  continuous_toFun := continuous_snd.neg.prodMk
    (continuous_fst.sub (continuous_const.mul continuous_snd))
  continuous_invFun := (continuous_snd.sub (continuous_const.mul continuous_fst)).prodMk
    continuous_fst.neg

@[simp] theorem transport01_apply (p : Plane) : transport01 p = (p.1, -p.2) := rfl
@[simp] theorem transport12_apply (p : Plane) : transport12 p = (-p.1, p.2) := rfl
@[simp] theorem transport20_apply (p : Plane) :
    transport20 p = (-p.2, p.1 - (2 / 3 : ℝ) * p.2) := rfl

@[simp] theorem transport_cycle (p : Plane) :
    transport20 (transport12 (transport01 p)) = returnMap p := by
  first
  | ext <;> simp [returnMap] <;> ring

/-- The unique center that absorbs an affine translation in the return equation.
The determinant is positive for every real parameter, not just the contracting
range used in Theorem 1.2. -/
def translationCenter (lam : ℝ) (q : Plane) : Plane :=
  (((1 - (2 / 3 : ℝ) * lam) * q.1 + lam * q.2) /
      (1 - (2 / 3 : ℝ) * lam + lam ^ 2),
    (-lam * q.1 + q.2) / (1 - (2 / 3 : ℝ) * lam + lam ^ 2))

theorem translationCenter_equation (lam : ℝ) (q : Plane) :
    translationCenter lam q - lam • returnMap (translationCenter lam q) = q := by
  first
  | have hd := ne_of_gt (fixed_translation_determinant_pos lam)
    have hd₃ : (3 - lam * 2 + lam ^ 2 * 3 : ℝ) ≠ 0 := by
      have hpos := fixed_translation_determinant_pos lam
      nlinarith
    ext <;> dsimp [translationCenter, returnMap] <;> field_simp [hd, hd₃] <;>
      ring_nf <;> field_simp [hd₃] <;> ring

theorem translationCenter_fixed (lam : ℝ) (q : Plane) :
    translationCenter lam q = q + lam • returnMap (translationCenter lam q) := by
  first
  | exact sub_eq_iff_eq_add.mp (translationCenter_equation lam q)

theorem translationCenter_unique (lam : ℝ) (q c : Plane)
    (hc : c - lam • returnMap c = q) : c = translationCenter lam q := by
  first
  | have hc₁ := congrArg Prod.fst hc
    have hc₂ := congrArg Prod.snd hc
    have ht := translationCenter_equation lam q
    have ht₁ := congrArg Prod.fst ht
    have ht₂ := congrArg Prod.snd ht
    dsimp [returnMap] at hc₁ hc₂ ht₁ ht₂
    have hd := ne_of_gt (fixed_translation_determinant_pos lam)
    have hx : lam * (c.1 - (translationCenter lam q).1) =
        lam ^ 2 * (c.2 - (translationCenter lam q).2) := by
      calc
        _ = lam * (lam * (c.2 - (translationCenter lam q).2)) := by
          congr 1
          linarith
        _ = _ := by ring
    have hy : (1 - (2 / 3 : ℝ) * lam + lam ^ 2) *
        (c.2 - (translationCenter lam q).2) = 0 := by
      nlinarith
    have hy' := (mul_eq_zero.mp hy).resolve_left hd
    have hcy := sub_eq_zero.mp hy'
    apply Prod.ext
    · rw [hcy] at hc₁
      linarith
    · exact hcy

/-- The final determinant distinguishes the four remaining sign patterns. -/
theorem final_calibration_signs {s t : ℝ} (hs : |s| = 1)
    (ht : |t| = (2 / 3 : ℝ)) (hd : |t - s - 1| = (4 / 3 : ℝ)) :
    s = 1 ∧ t = (2 / 3 : ℝ) := by
  first
  | rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl <;>
      norm_num at hd
    all_goals norm_num

/-- Complete scalar sign calibration for Lemma 7.1 at τ = 2/3.

The conclusion supplies two coordinate reflections (the middle coordinate is
fixed) and three independent segment orientations.  The hypotheses are exactly
the absolute coordinates and absolute triple determinant read from the volume
tests.  The finite sign split exhausts all real solutions of those hypotheses.
-/
theorem calibration_signs
    (vy vz wx wy zx zy zz : ℝ)
    (hvy : |vy| = 1) (hvz : |vz| = 1)
    (hwx : |wx| = 1) (hwy : |wy| = 1)
    (hzx : |zx| = 1) (hzy : |zy| = (2 / 3 : ℝ)) (hzz : |zz| = 1)
    (hdet : |-wx * vy * zz + wx * vz * zy - zx * vz * wy| = (4 / 3 : ℝ)) :
    ∃ σ₁ σ₃ rv rw rz : ℝ,
      |σ₁| = 1 ∧ |σ₃| = 1 ∧ |rv| = 1 ∧ |rw| = 1 ∧ |rz| = 1 ∧
      rv * vy = 1 ∧ rv * σ₃ * vz = 1 ∧
      rw * σ₁ * wx = 1 ∧ rw * wy = 1 ∧
      rz * σ₁ * zx = 1 ∧ rz * zy = (2 / 3 : ℝ) ∧ rz * σ₃ * zz = 1 := by
  first
  | refine ⟨wx * wy, vy * vz, vy, wy, vy * vz * zz, ?_⟩
    rcases eq_or_eq_neg_of_abs_eq hvy with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hvz with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hwx with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hwy with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hzx with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hzy with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hzz with rfl | rfl <;>
      norm_num at hdet
    all_goals norm_num


end VolumePolynomials.Holonomy
end -- closes the original EOF section from source line 7
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/HolonomyCoordinates.lean -/

/- BEGIN SOURCE: VolumePolynomials/ProjectionCoordinates.lean -/
section


@[expose] public section
noncomputable section

open MeasureTheory

namespace VolumePolynomials.Holonomy

abbrev ThreeSpace := Fin 3 → ℝ

def directionV : ThreeSpace := ![0, 1, 1]
def directionW : ThreeSpace := ![1, 1, 0]
def directionZ : ThreeSpace := ![1, (2 / 3 : ℝ), 1]

/-- Extract one coordinate, retaining the other two in their original order. -/
def coordinateExtract (i : Fin 3) : ThreeSpace ≃ₗ[ℝ] ℝ × Plane where
  toEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).toEquiv.trans
    (Equiv.prodCongr (Equiv.refl ℝ) (finTwoArrowEquiv ℝ))
  map_add' x y := by ext <;> rfl
  map_smul' c x := by ext <;> rfl

@[simp] theorem coordinateExtract_apply (i : Fin 3) (x : ThreeSpace) :
    coordinateExtract i x = (x i, (x (i.succAbove 0), x (i.succAbove 1))) := rfl

theorem coordinateExtract_measurePreserving (i : Fin 3) :
    MeasurePreserving (coordinateExtract i) volume volume := by
  first
  | have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    have h₂ : MeasurePreserving
        (Prod.map (id : ℝ → ℝ) (@MeasurableEquiv.finTwoArrow ℝ _)) volume volume :=
      (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
    exact h₂.comp h₁

/-- A shear that subtracts a fixed multiple of the extracted coordinate. -/
def projectionShear (u : Plane) : (ℝ × Plane) ≃ₗ[ℝ] ℝ × Plane where
  toFun p := (p.1, p.2 - p.1 • u)
  invFun p := (p.1, p.2 + p.1 • u)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring

@[simp] theorem projectionShear_apply (u : Plane) (p : ℝ × Plane) :
    projectionShear u p = (p.1, p.2 - p.1 • u) := rfl

/-- Product-measure invariance of the shear follows directly from translation
invariance of each planar fiber.  No determinant convention across different
coordinate types is assumed. -/
theorem projectionShear_measurePreserving (u : Plane) :
    MeasurePreserving (projectionShear u) volume volume := by
  first
  | haveI : Measure.IsAddLeftInvariant (volume : Measure Plane) := by
      change Measure.IsAddLeftInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ))
      infer_instance
    change MeasurePreserving (fun p : ℝ × Plane => (p.1, p.2 - p.1 • u)) volume volume
    simp only [Measure.volume_eq_prod ℝ Plane]
    have hm : Measurable
        (Function.uncurry (fun (t : ℝ) (p : Plane) => -(t • u) + p)) := by
      exact ((continuous_fst.smul continuous_const).neg.add continuous_snd).measurable
    have ht : ∀ᵐ t ∂(volume : Measure ℝ),
        Measure.map (fun p : Plane => -(t • u) + p) volume = volume :=
      Filter.Eventually.of_forall (fun t => map_add_left_eq_self (volume : Measure Plane) (-(t • u)))
    simpa only [id_eq, sub_eq_add_neg, add_comm] using
      (MeasurePreserving.id (volume : Measure ℝ)).skew_product hm ht

def projectionFrame (i : Fin 3) (u : Plane) : ThreeSpace ≃L[ℝ] ℝ × Plane :=
  ((coordinateExtract i).trans (projectionShear u)).toContinuousLinearEquiv

@[simp] theorem projectionFrame_apply (i : Fin 3) (u : Plane) (x : ThreeSpace) :
    projectionFrame i u x =
      (x i, (x (i.succAbove 0), x (i.succAbove 1)) - x i • u) := rfl

theorem projectionFrame_measurePreserving (i : Fin 3) (u : Plane) :
    MeasurePreserving (projectionFrame i u) volume volume :=
  (projectionShear_measurePreserving u).comp (coordinateExtract_measurePreserving i)

theorem transport01_measurePreserving : MeasurePreserving transport01 volume volume := by
  first
  | exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem transport12_measurePreserving : MeasurePreserving transport12 volume volume := by
  first
  | exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))

@[simp] theorem area_transport01 (A : Set Plane) :
    volume.real (transport01 '' A) = volume.real A := by
  first
  | have h := transport01_measurePreserving.measure_preimage_emb
      transport01.toHomeomorph.measurableEmbedding (transport01 '' A)
    rw [Set.preimage_image_eq A transport01.injective] at h
    simpa only [measureReal_def] using congrArg ENNReal.toReal h.symm

@[simp] theorem area_transport12 (A : Set Plane) :
    volume.real (transport12 '' A) = volume.real A := by
  first
  | have h := transport12_measurePreserving.measure_preimage_emb
      transport12.toHomeomorph.measurableEmbedding (transport12 '' A)
    rw [Set.preimage_image_eq A transport12.injective] at h
    simpa only [measureReal_def] using congrArg ENNReal.toReal h.symm

def frameV : ThreeSpace ≃L[ℝ] ℝ × Plane := projectionFrame 2 (0, 1)
def frameW : ThreeSpace ≃L[ℝ] ℝ × Plane := projectionFrame 1 (1, 0)
def frameZ : ThreeSpace ≃L[ℝ] ℝ × Plane := projectionFrame 2 (1, (2 / 3 : ℝ))

@[simp] theorem frameV_apply (x : ThreeSpace) :
    frameV x = (x 2, (x 0, x 1 - x 2)) := by
  first
  | simp [frameV, projectionFrame_apply,
      show (2 : Fin 3).succAbove (1 : Fin 2) = 1 by decide]

@[simp] theorem frameW_apply (x : ThreeSpace) :
    frameW x = (x 1, (x 0 - x 1, x 2)) := by
  first
  | simp [frameW, projectionFrame_apply]

@[simp] theorem frameZ_apply (x : ThreeSpace) :
    frameZ x = (x 2, (x 0 - x 2, x 1 - (2 / 3 : ℝ) * x 2)) := by
  first
  | simp [frameZ, projectionFrame_apply, mul_comm,
      show (2 : Fin 3).succAbove (1 : Fin 2) = 1 by decide]

theorem frameV_measurePreserving : MeasurePreserving frameV volume volume :=
  projectionFrame_measurePreserving 2 (0, 1)

theorem frameW_measurePreserving : MeasurePreserving frameW volume volume :=
  projectionFrame_measurePreserving 1 (1, 0)

theorem frameZ_measurePreserving : MeasurePreserving frameZ volume volume :=
  projectionFrame_measurePreserving 2 (1, (2 / 3 : ℝ))

@[simp] theorem frameV_direction : frameV directionV = (1, 0) := by
  first
  | norm_num [frameV_apply, directionV]

@[simp] theorem frameW_direction : frameW directionW = (1, 0) := by
  first
  | norm_num [frameW_apply, directionW]

@[simp] theorem frameZ_direction : frameZ directionZ = (1, 0) := by
  first
  | norm_num [frameZ_apply, directionZ]

def projectionV : ThreeSpace →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ Plane).comp frameV.toContinuousLinearMap

def projectionW : ThreeSpace →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ Plane).comp frameW.toContinuousLinearMap

def projectionZ : ThreeSpace →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ Plane).comp frameZ.toContinuousLinearMap

@[simp] theorem projectionV_apply (x : ThreeSpace) :
    projectionV x = (x 0, x 1 - x 2) := by simp [projectionV]

@[simp] theorem projectionW_apply (x : ThreeSpace) :
    projectionW x = (x 0 - x 1, x 2) := by simp [projectionW]

@[simp] theorem projectionZ_apply (x : ThreeSpace) :
    projectionZ x = (x 0 - x 2, x 1 - (2 / 3 : ℝ) * x 2) := by simp [projectionZ]

def embedXY : Plane →L[ℝ] ThreeSpace where
  toFun p := ![p.1, p.2, 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  cont := by apply continuous_pi; intro i; fin_cases i <;> fun_prop

def embedXZ : Plane →L[ℝ] ThreeSpace where
  toFun p := ![p.1, 0, p.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  cont := by apply continuous_pi; intro i; fin_cases i <;> fun_prop

def embedYZ : Plane →L[ℝ] ThreeSpace where
  toFun p := ![0, p.1, p.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  cont := by apply continuous_pi; intro i; fin_cases i <;> fun_prop

@[simp] theorem projectionV_embedXY (p : Plane) : projectionV (embedXY p) = p := by
  first
  | simp [embedXY]

@[simp] theorem projectionV_embedXZ (p : Plane) :
    projectionV (embedXZ p) = transport01 p := by simp [embedXZ]

@[simp] theorem projectionW_embedXZ (p : Plane) : projectionW (embedXZ p) = p := by
  first
  | simp [embedXZ]

@[simp] theorem projectionW_embedYZ (p : Plane) :
    projectionW (embedYZ p) = transport12 p := by simp [embedYZ]

@[simp] theorem projectionZ_embedXY (p : Plane) : projectionZ (embedXY p) = p := by
  first
  | simp [embedXY]

@[simp] theorem projectionZ_embedYZ (p : Plane) :
    projectionZ (embedYZ p) = transport20 p := by simp [embedYZ]

theorem embedXY_injective : Function.Injective embedXY := by
  first
  | intro p q h
    simpa only [projectionV_embedXY] using congrArg projectionV h

theorem embedXZ_injective : Function.Injective embedXZ := by
  first
  | intro p q h
    simpa only [projectionW_embedXZ] using congrArg projectionW h

theorem embedYZ_injective : Function.Injective embedYZ := by
  first
  | intro p q h
    apply transport12.injective
    simpa only [projectionW_embedYZ] using congrArg projectionW h

theorem range_embedXY : Set.range embedXY = {x : ThreeSpace | x 2 = 0} := by
  first
  | ext x
    constructor
    · rintro ⟨p, rfl⟩
      simp [embedXY]
    · intro hx
      refine ⟨(x 0, x 1), ?_⟩
      ext i
      fin_cases i <;> simp_all [embedXY]

theorem range_embedXZ : Set.range embedXZ = {x : ThreeSpace | x 1 = 0} := by
  first
  | ext x
    constructor
    · rintro ⟨p, rfl⟩
      simp [embedXZ]
    · intro hx
      refine ⟨(x 0, x 2), ?_⟩
      ext i
      fin_cases i <;> simp_all [embedXZ]

theorem range_embedYZ : Set.range embedYZ = {x : ThreeSpace | x 0 = 0} := by
  first
  | ext x
    constructor
    · rintro ⟨p, rfl⟩
      simp [embedYZ]
    · intro hx
      refine ⟨(x 1, x 2), ?_⟩
      ext i
      fin_cases i <;> simp_all [embedYZ]


end VolumePolynomials.Holonomy
end -- closes the original EOF section from source line 13
end -- closes the original EOF section from source line 12
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/ProjectionCoordinates.lean -/

/- BEGIN SOURCE: VolumePolynomials/PlanarExtrusion.lean -/
section


@[expose] public section

/-!
# Extrusion from interval fibers and product Lebesgue measure

The statements here use actual compact convex subsets of `ℝ × E`. The first
factor carries Lebesgue measure and the second carries a locally finite Borel
measure on a second-countable real normed space. The plane is obtained by
`E = ℝ`. No mixed-volume functional or extrusion axiom is assumed. Empty and
lower-dimensional sets are permitted.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise ENNReal

namespace VolumePolynomials.PlanarExtrusion

variable {E : Type*} [NormedAddCommGroup E]

/-- A horizontal segment of length `t` when `0 ≤ t`. -/
def horizontal (t : ℝ) : Set (ℝ × E) := Icc 0 t ×ˢ {0}

/-- The horizontal fiber at height `y`. -/
def fiber (C : Set (ℝ × E)) (y : E) : Set ℝ := (fun x : ℝ => (x, y)) ⁻¹' C

/-- Projection to the vertical coordinate. -/
def projection (C : Set (ℝ × E)) : Set E := Prod.snd '' C

theorem horizontal_compact (t : ℝ) : IsCompact (horizontal (E := E) t) :=
  isCompact_Icc.prod (isCompact_singleton (x := (0 : E)))

theorem fiber_nonempty_iff (C : Set (ℝ × E)) (y : E) :
    (fiber C y).Nonempty ↔ y ∈ projection C := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x, y), hx, rfl⟩
  · rintro ⟨⟨x, z⟩, hx, hz⟩
    change z = y at hz
    subst z
    exact ⟨x, hx⟩

theorem fiber_compact {C : Set (ℝ × E)} (hC : IsCompact C) (y : E) :
    IsCompact (fiber C y) := by
  have heq : fiber C y = Prod.fst '' (C ∩ {p : ℝ × E | p.2 = y}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, y), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, hb⟩, ha⟩
      change b = y at hb
      change a = x at ha
      subst a
      subst b
      exact hab
  rw [heq]
  exact (hC.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

theorem fiber_convex [NormedSpace ℝ E] {C : Set (ℝ × E)} (hC : Convex ℝ C) (y : E) :
    Convex ℝ (fiber C y) := by
  intro x hx z hz a b ha hb hab
  have h := hC hx hz ha hb hab
  change (a * x + b * z, y) ∈ C
  convert h using 1
  ext
  · simp [smul_eq_mul]
  · simp [← add_smul, hab]

/-- Minkowski addition by a horizontal segment acts independently in each fiber. -/
theorem fiber_add_horizontal (C : Set (ℝ × E)) (t : ℝ) (y : E) :
    fiber (C + horizontal t) y = fiber C y + Icc 0 t := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, hab, ⟨u, v⟩, ⟨hu, hv⟩, heq⟩
    change v = 0 at hv
    subst v
    have hb : b = y := by simpa using congrArg Prod.snd heq
    subst b
    refine ⟨a, hab, u, hu, ?_⟩
    simpa using congrArg Prod.fst heq
  · rintro ⟨a, ha, u, hu, hau⟩
    refine ⟨(a, y), ha, (u, 0), ⟨hu, rfl⟩, ?_⟩
    ext <;> simp [hau]

/-- Exact one-dimensional length increment, including point intervals. -/
theorem length_add_interval {K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    volume (K + Icc 0 t) = volume K + ENNReal.ofReal t := by
  have hI : K = Icc (sInf K) (sSup K) :=
    eq_Icc_of_connected_compact ⟨hne, Real.convex_iff_isPreconnected.mp hc⟩ hK
  have hab : sInf K ≤ sSup K := csInf_le_csSup hne hK.bddBelow hK.bddAbove
  rw [hI, Icc_add_Icc hab ht, Real.volume_Icc, Real.volume_Icc]
  simp only [add_zero]
  rw [show sSup K + t - sInf K = (sSup K - sInf K) + t by ring,
    ENNReal.ofReal_add (sub_nonneg.mpr hab) ht]

/-- The measurable indicator records exactly which fibers are nonempty. -/
theorem fiber_measure_increment [NormedSpace ℝ E] {C : Set (ℝ × E)}
    (hC : IsCompact C) (hc : Convex ℝ C) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    volume (fiber (C + horizontal t) y) = volume (fiber C y) +
      (projection C).indicator (fun _ => ENNReal.ofReal t) y := by
  classical
  rw [fiber_add_horizontal]
  by_cases hy : y ∈ projection C
  · rw [Set.indicator_of_mem hy]
    exact length_add_interval (fiber_compact hC y) (fiber_convex hc y)
      ((fiber_nonempty_iff C y).mpr hy) ht
  · have hempty : fiber C y = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy ((fiber_nonempty_iff C y).mp ⟨x, hx⟩)
    simp [hempty, Set.indicator_of_notMem hy]

section Measure

variable [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsLocallyFiniteMeasure (volume : Measure E)]

/-- Product extrusion, proved with actual product measure and Tonelli's theorem. -/
theorem volume_add_horizontal {C : Set (ℝ × E)}
    (hC : IsCompact C) (hc : Convex ℝ C) {t : ℝ} (ht : 0 ≤ t) :
    volume (C + horizontal t) = volume C + ENNReal.ofReal t * volume (projection C) := by
  have hsum : IsCompact (C + horizontal t) := hC.add (horizontal_compact t)
  have hp : IsCompact (projection C) := hC.image continuous_snd
  calc
    volume (C + horizontal t) = ∫⁻ y, volume (fiber (C + horizontal t) y) :=
      Measure.prod_apply_symm hsum.measurableSet
    _ = ∫⁻ y, volume (fiber C y) +
        (projection C).indicator (fun _ => ENNReal.ofReal t) y :=
      lintegral_congr (fun y => fiber_measure_increment hC hc ht y)
    _ = (∫⁻ y, volume (fiber C y)) +
        ∫⁻ y, (projection C).indicator (fun _ => ENNReal.ofReal t) y :=
      lintegral_add_left (measurable_measure_prodMk_right hC.measurableSet) _
    _ = volume C + ENNReal.ofReal t * volume (projection C) := by
      rw [lintegral_indicator_const hp.measurableSet]
      congr 1
      exact (Measure.prod_apply_symm hC.measurableSet).symm

/-- The real-valued volume identity, with finiteness justified by compactness. -/
theorem realVolume_add_horizontal {C : Set (ℝ × E)}
    (hC : IsCompact C) (hc : Convex ℝ C) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C + horizontal t) = volume.real C + t * volume.real (projection C) := by
  change (volume (C + horizontal t)).toReal =
    (volume C).toReal + t * (volume (projection C)).toReal
  have hp : IsCompact (projection C) := hC.image continuous_snd
  have h := congrArg ENNReal.toReal (volume_add_horizontal hC hc ht)
  rw [ENNReal.toReal_add hC.measure_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.measure_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at h
  exact h

end Measure

/-- The planar specialization of the product extrusion theorem. -/
theorem area_add_horizontal {C : Set (ℝ × ℝ)}
    (hC : IsCompact C) (hc : Convex ℝ C) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C + horizontal t) = volume.real C + t * volume.real (projection C) :=
  realVolume_add_horizontal hC hc ht

end VolumePolynomials.PlanarExtrusion
end -- closes the original EOF section from source line 23
end -- closes the original EOF section from source line 11
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/PlanarExtrusion.lean -/

/- BEGIN SOURCE: VolumePolynomials/BodyOperations.lean -/
section

@[expose] public section

/-! Actual translations and linear changes of coordinates, including singular maps. -/

noncomputable section
open Set MeasureTheory Finset
open scoped Pointwise BigOperators

namespace VolumePolynomials

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def bodySetHom : ConvexBody E →+ Set E where
  toFun := SetLike.coe
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem body_zero_smul (K : ConvexBody E) : (0 : ℝ) • K = 0 := by
  apply ConvexBody.ext
  exact Set.zero_smul_set K.nonempty

theorem body_add_smul (K : ConvexBody E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) • K = a • K + b • K := by
  apply ConvexBody.ext
  exact K.convex.add_smul ha hb

@[simp] theorem coe_sum_body {ι : Type*} (s : Finset ι) (K : ι → ConvexBody E) :
    ((∑ i ∈ s, K i : ConvexBody E) : Set E) = ∑ i ∈ s, (K i : Set E) :=
  map_sum (bodySetHom (E := E)) K s

theorem mem_sum_body {ι : Type*} [Fintype ι] (K : ι → ConvexBody E) (x : E) :
    x ∈ ∑ i, K i ↔ ∃ p : ι → E, (∀ i, p i ∈ K i) ∧ ∑ i, p i = x := by
  change x ∈ (((∑ i, K i : ConvexBody E) : Set E)) ↔ _
  rw [coe_sum_body]
  change x ∈ ∑ i, (K i : Set E) ↔
    ∃ p : ι → E, (∀ i, p i ∈ (K i : Set E)) ∧ ∑ i, p i = x
  simpa only [exists_prop] using Set.mem_fintype_sum (fun i => (K i : Set E)) x

theorem sum_body_mono {ι : Type*} [Fintype ι] {K L : ι → ConvexBody E}
    (h : ∀ i, K i ≤ L i) : (∑ i, K i) ≤ ∑ i, L i := by
  change (((∑ i, K i : ConvexBody E) : Set E)) ⊆ (((∑ i, L i : ConvexBody E) : Set E))
  simp only [coe_sum_body]
  exact Set.finsetSum_subset_finsetSum _ _ _ (fun i _ => h i)

theorem body_le_sum_of_zero_mem {ι : Type*} [Fintype ι] (K : ι → ConvexBody E)
    (h0 : ∀ i, (0 : E) ∈ K i) (i : ι) : K i ≤ ∑ j, K j := by
  classical
  intro x hx
  apply (mem_sum_body K x).mpr
  refine ⟨fun j => if j = i then x else 0, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · simpa [hji] using hx
    · simpa [hji] using h0 j
  · simp

def pointBody (x : E) : ConvexBody E :=
  ⟨{x}, convex_singleton x, isCompact_singleton, singleton_nonempty x⟩

@[simp] theorem coe_pointBody (x : E) : (pointBody x : Set E) = {x} := rfl

def pointBodyHom : E →+ ConvexBody E where
  toFun := pointBody
  map_zero' := rfl
  map_add' x y := ConvexBody.ext (by simp)

@[simp] theorem pointBody_smul (r : ℝ) (x : E) : pointBody (r • x) = r • pointBody x := by
  apply ConvexBody.ext
  simp

def translateBody (v : E) (K : ConvexBody E) : ConvexBody E := pointBody v + K

@[simp] theorem coe_translateBody (v : E) (K : ConvexBody E) :
    (translateBody v K : Set E) = v +ᵥ (K : Set E) := by
  simp [translateBody, Set.singleton_add, ← Set.image_vadd, vadd_eq_add]

theorem mem_translateBody (v : E) (K : ConvexBody E) (x : E) :
    x ∈ translateBody v K ↔ x - v ∈ K := by
  change x ∈ (translateBody v K : Set E) ↔ x - v ∈ (K : Set E)
  rw [coe_translateBody, Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [vadd_eq_add, sub_eq_add_neg, add_comm]

def mapBody (f : E →L[ℝ] F) (K : ConvexBody E) : ConvexBody F where
  carrier := f '' (K : Set E)
  convex' := K.convex.linear_image f.toLinearMap
  isCompact' := K.isCompact.image f.continuous
  nonempty' := K.nonempty.image f

@[simp] theorem coe_mapBody (f : E →L[ℝ] F) (K : ConvexBody E) :
    (mapBody f K : Set F) = f '' (K : Set E) := rfl

theorem mapBody_add (f : E →L[ℝ] F) (K L : ConvexBody E) :
    mapBody f (K + L) = mapBody f K + mapBody f L := by
  apply ConvexBody.ext
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases Set.mem_add.mp hw with ⟨x, hx, y, hy, rfl⟩
    exact Set.mem_add.mpr
      ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (map_add f x y).symm⟩
  · intro hz
    rcases Set.mem_add.mp hz with ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, Set.mem_add.mpr ⟨x, hx, y, hy, rfl⟩, map_add f x y⟩

def mapBodyHom (f : E →L[ℝ] F) : ConvexBody E →+ ConvexBody F where
  toFun := mapBody f
  map_zero' := ConvexBody.ext (by
    change f '' {(0 : E)} = {(0 : F)}
    simp)
  map_add' := mapBody_add f

theorem mapBody_smul (f : E →L[ℝ] F) (r : ℝ) (K : ConvexBody E) :
    mapBody f (r • K) = r • mapBody f K := by
  apply ConvexBody.ext
  simp only [coe_mapBody, ConvexBody.coe_smul]
  exact Set.image_smul_comm f r (K : Set E) (fun x => f.map_smul r x)

@[simp] theorem mapBody_pointBody (f : E →L[ℝ] F) (v : E) :
    mapBody f (pointBody v) = pointBody (f v) := by
  apply ConvexBody.ext
  simp only [coe_mapBody, coe_pointBody, Set.image_singleton]

theorem mapBody_translate (f : E →L[ℝ] F) (v : E) (K : ConvexBody E) :
    mapBody f (translateBody v K) = translateBody (f v) (mapBody f K) := by
  simp only [translateBody, mapBody_add, mapBody_pointBody]

theorem translateBody_translate (v w : E) (K : ConvexBody E) :
    translateBody v (translateBody w K) = translateBody (v + w) K := by
  change pointBody v + (pointBody w + K) = pointBody (v + w) + K
  have h : pointBody (v + w) = pointBody v + pointBody w :=
    (pointBodyHom (E := E)).map_add v w
  rw [h, add_assoc]

theorem translateBody_add (v w : E) (K L : ConvexBody E) :
    translateBody v K + translateBody w L = translateBody (v + w) (K + L) := by
  change (pointBody v + K) + (pointBody w + L) = pointBody (v + w) + (K + L)
  have h : pointBody (v + w) = pointBody v + pointBody w :=
    (pointBodyHom (E := E)).map_add v w
  rw [h]
  ac_rfl

@[simp] theorem translateBody_zero (K : ConvexBody E) : translateBody 0 K = K :=
  zero_add K

theorem zero_mem_translateBody_neg {K : ConvexBody E} {x : E} (hx : x ∈ K) :
    (0 : E) ∈ translateBody (-x) K := by
  simpa only [mem_translateBody, zero_sub, neg_neg] using hx

end General

theorem mapBody_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E →L[ℝ] F) (g : F →L[ℝ] G) (K : ConvexBody E) :
    mapBody g (mapBody f K) = mapBody (g.comp f) K := by
  apply ConvexBody.ext
  exact Set.image_image g f (K : Set E)

@[simp] theorem weightedSum_single {n d : ℕ} (K : Fin n → Body d)
    (i : Fin n) (a : ℝ) : weightedSum K (Pi.single i a) = a • K i := by
  classical
  simp [weightedSum, Pi.single_apply]

theorem weightedSum_add {n d : ℕ} (K : Fin n → Body d)
    (s t : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    weightedSum K (s + t) = weightedSum K s + weightedSum K t := by
  simp only [weightedSum, Pi.add_apply,
    body_add_smul _ (hs _) (ht _), Finset.sum_add_distrib]

theorem weightedSum_translate {n d : ℕ} (K : Fin n → Body d)
    (v : Fin n → Space d) (t : Fin n → ℝ) :
    weightedSum (fun i => translateBody (v i) (K i)) t =
      translateBody (∑ i, t i • v i) (weightedSum K t) := by
  simp only [weightedSum, translateBody, smul_add, ← pointBody_smul, Finset.sum_add_distrib]
  congr 1
  exact (map_sum (pointBodyHom (E := Space d)) _ _).symm

@[simp] theorem bodyVolume_translate {d : ℕ} (v : Space d) (K : Body d) :
    bodyVolume (translateBody v K) = bodyVolume K := by
  simp [bodyVolume, Measure.real, measure_vadd]

theorem volumeFunction_translate {n d : ℕ} (K : Fin n → Body d)
    (v : Fin n → Space d) (t : Fin n → ℝ) :
    volumeFunction (fun i => translateBody (v i) (K i)) t = volumeFunction K t := by
  simp only [volumeFunction, weightedSum_translate, bodyVolume_translate]

theorem Realizes.translate {n d : ℕ} {K : Fin n → Body d} {c : Coefficients n d}
    (h : Realizes K c) (v : Fin n → Space d) :
    Realizes (fun i => translateBody (v i) (K i)) c := by
  intro t ht
  rw [h t ht]
  simp only [volumeFunction, weightedSum_translate, bodyVolume_translate]

theorem weightedSum_map {n d : ℕ} (f : Space d →L[ℝ] Space d)
    (K : Fin n → Body d) (t : Fin n → ℝ) :
    weightedSum (fun i => mapBody f (K i)) t = mapBody f (weightedSum K t) := by
  simp only [weightedSum]
  rw [show mapBody f (∑ i, t i • K i) = ∑ i, mapBody f (t i • K i) from
    map_sum (mapBodyHom f) _ _]
  simp only [mapBody_smul]

theorem bodyVolume_map {d : ℕ} (f : Space d →L[ℝ] Space d) (K : Body d) :
    bodyVolume (mapBody f K) = |LinearMap.det f.toLinearMap| * bodyVolume K := by
  simp only [bodyVolume, Measure.real, coe_mapBody]
  rw [Measure.addHaar_image_continuousLinearMap]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem volumeFunction_map {n d : ℕ} (f : Space d →L[ℝ] Space d)
    (K : Fin n → Body d) (t : Fin n → ℝ) :
    volumeFunction (fun i => mapBody f (K i)) t =
      |LinearMap.det f.toLinearMap| * volumeFunction K t := by
  simp only [volumeFunction, weightedSum_map, bodyVolume_map]

theorem Realizes.map {n d : ℕ} {K : Fin n → Body d} {c : Coefficients n d}
    (h : Realizes K c) (f : Space d →L[ℝ] Space d) :
    Realizes (fun i => mapBody f (K i)) (|LinearMap.det f.toLinearMap| • c) := by
  intro t ht
  simp only [evaluate, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  change |LinearMap.det f.toLinearMap| * evaluate c t = _
  rw [h t ht]
  simp only [volumeFunction, weightedSum_map, bodyVolume_map]

theorem Realizes.map_of_abs_det_one {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (h : Realizes K c) (f : Space d →L[ℝ] Space d)
    (hf : |LinearMap.det f.toLinearMap| = 1) : Realizes (fun i => mapBody f (K i)) c := by
  intro t ht
  rw [h t ht]
  simp only [volumeFunction, weightedSum_map, bodyVolume_map, hf, one_mul]

end VolumePolynomials
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BodyOperations.lean -/

/- BEGIN SOURCE: VolumePolynomials/BodyContinuity.lean -/
section

@[expose] public section

/-!
# Lebesgue-volume continuity for actual convex bodies

The proof uses separating linear functionals to show that Hausdorff convergence
preserves membership of every interior point eventually. Exterior points are
handled by positive distance. The exceptional frontier has Haar measure zero,
so dominated convergence proves continuity, including lower-dimensional limits.
-/

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology Pointwise

namespace VolumePolynomials
namespace BodySupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def support (K : ConvexBody E) (f : E →L[ℝ] ℝ) : ℝ := sSup (f '' (K : Set E))

theorem le_support (K : ConvexBody E) (f : E →L[ℝ] ℝ) {x : E} (hx : x ∈ K) :
    f x ≤ support K f :=
  le_csSup (K.isCompact.image f.continuous).bddAbove (mem_image_of_mem f hx)

theorem support_le (K : ConvexBody E) (f : E →L[ℝ] ℝ) {a : ℝ}
    (ha : ∀ x ∈ K, f x ≤ a) : support K f ≤ a :=
  csSup_le (K.nonempty.image f) (by rintro _ ⟨x, hx, rfl⟩; exact ha x hx)

theorem exists_support (K : ConvexBody E) (f : E →L[ℝ] ℝ) :
    ∃ x ∈ K, f x = support K f :=
  (K.isCompact.image f.continuous).sSup_mem (K.nonempty.image f)

theorem mem_iff_le_support (K : ConvexBody E) {x : E} :
    x ∈ K ↔ ∀ f : E →L[ℝ] ℝ, f x ≤ support K f := by
  refine ⟨fun hx f => le_support K f hx, fun h => ?_⟩
  by_contra hx
  obtain ⟨f, u, hu, hux⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hx
  exact (hux.trans_le ((h f).trans (support_le K f fun y hy => (hu y hy).le))).false

theorem support_le_add_norm_mul_dist (K L : ConvexBody E) (f : E →L[ℝ] ℝ) :
    support K f ≤ support L f + ‖f‖ * dist K L := by
  obtain ⟨x, hx, hfx⟩ := exists_support K f
  obtain ⟨y, hy, hxy⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  have hd : dist x y ≤ dist K L := by
    rw [← hxy]
    exact infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top
  have hf : f x - f y ≤ ‖f‖ * dist x y := by
    calc
      f x - f y = f (x - y) := (map_sub f x y).symm
      _ ≤ ‖f (x - y)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm _
      _ = ‖f‖ * dist x y := by rw [dist_eq_norm]
  have hfy := le_support L f hy
  have hmul := mul_le_mul_of_nonneg_left hd (norm_nonneg f)
  rw [← hfx]
  linarith

theorem support_margin_of_closedBall_subset (K : ConvexBody E) {x : E} {r : ℝ}
    (hr : 0 < r) (hball : closedBall x r ⊆ (K : Set E)) (f : E →L[ℝ] ℝ) :
    f x + r * ‖f‖ ≤ support K f := by
  have hnorm : ‖f‖ ≤ (support K f - f x) / r := by
    apply ContinuousLinearMap.opNorm_bound_of_ball_bound hr (support K f - f x) f
    intro z hz
    have hzp : x + z ∈ K := hball (by
      simpa [mem_closedBall, dist_eq_norm] using hz)
    have hzm : x - z ∈ K := hball (by
      simpa [mem_closedBall, dist_eq_norm] using hz)
    have hp := le_support K f hzp
    have hm := le_support K f hzm
    rw [map_add] at hp
    rw [map_sub] at hm
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hm := (le_div_iff₀ hr).mp hnorm
  nlinarith

theorem mem_of_dist_lt_of_closedBall_subset (K L : ConvexBody E) {x : E} {r : ℝ}
    (hr : 0 < r) (hball : closedBall x r ⊆ (K : Set E)) (hKL : dist K L < r) :
    x ∈ L := by
  apply (mem_iff_le_support L).mpr
  intro f
  have h1 := support_margin_of_closedBall_subset K hr hball f
  have h2 := support_le_add_norm_mul_dist K L f
  have h3 := mul_le_mul_of_nonneg_left hKL.le (norm_nonneg f)
  nlinarith

theorem eventually_mem_of_mem_interior {ι : Type*} {l : Filter ι}
    {K : ConvexBody E} {L : ι → ConvexBody E} (hL : Tendsto L l (𝓝 K))
    {x : E} (hx : x ∈ interior (K : Set E)) : ∀ᶠ i in l, x ∈ L i := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hevent : ∀ᶠ i in l, dist K (L i) < r := by
    have := hL.eventually (Metric.ball_mem_nhds K hr)
    simpa only [mem_ball, dist_comm] using this
  filter_upwards [hevent] with i hi
  exact mem_of_dist_lt_of_closedBall_subset K (L i) hr hball hi

theorem eventually_notMem_of_notMem {ι : Type*} {l : Filter ι}
    {K : ConvexBody E} {L : ι → ConvexBody E} (hL : Tendsto L l (𝓝 K))
    {x : E} (hx : x ∉ K) : ∀ᶠ i in l, x ∉ L i := by
  have hr : 0 < infDist x (K : Set E) :=
    (K.isClosed.notMem_iff_infDist_pos K.nonempty).mp hx
  have hevent := hL.eventually (Metric.ball_mem_nhds K hr)
  filter_upwards [hevent] with i hi hxi
  have hd : infDist x (K : Set E) ≤ dist (L i) K :=
    infDist_le_hausdorffDist_of_mem hxi ConvexBody.hausdorffEDist_ne_top
  exact (not_lt_of_ge hd) hi

end BodySupport

section MeasureContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem tendsto_convexBody_measure {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {K : ConvexBody E} {L : ι → ConvexBody E} (hL : Tendsto L l (𝓝 K)) :
    Tendsto (fun i => μ (L i : Set E)) l (𝓝 (μ (K : Set E))) := by
  apply tendsto_measure_of_ae_tendsto_indicator l K.isCompact.measurableSet
    (fun i => (L i).isCompact.measurableSet)
    (isClosed_cthickening (E := (K : Set E)) (δ := 1)).measurableSet
    K.isBounded.cthickening.measure_lt_top.ne
  · have hevent := hL.eventually (Metric.ball_mem_nhds K zero_lt_one)
    filter_upwards [hevent] with i hi x hx
    obtain ⟨y, hy, hxy⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
    apply mem_cthickening_of_dist_le x y 1 (K : Set E) hy
    rw [← hxy]
    exact (infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top).trans hi.le
  · have hnull := K.convex.addHaar_frontier μ
    have hae : ∀ᵐ x ∂μ, x ∉ frontier (K : Set E) := by
      exact measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [hae] with x hx
    by_cases hxK : x ∈ K
    · have hxi : x ∈ interior (K : Set E) := (mem_interior_iff_notMem_frontier hxK).mpr hx
      filter_upwards [BodySupport.eventually_mem_of_mem_interior hL hxi] with i hi
      exact iff_of_true hi hxK
    · filter_upwards [BodySupport.eventually_notMem_of_notMem hL hxK] with i hi
      exact iff_of_false hi hxK

theorem continuous_convexBody_measure :
    Continuous (fun K : ConvexBody E => μ (K : Set E)) := by
  rw [continuous_iff_continuousAt]
  intro K
  exact tendsto_convexBody_measure μ tendsto_id

theorem continuous_convexBody_realMeasure :
    Continuous (fun K : ConvexBody E => μ.real (K : Set E)) := by
  rw [continuous_iff_continuousAt]
  intro K
  have hfinite : μ (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  exact (ENNReal.tendsto_toReal hfinite).comp
    ((continuous_convexBody_measure μ).tendsto K)

end MeasureContinuity
end VolumePolynomials
end -- closes the original EOF section from source line 22
end -- closes the original EOF section from source line 11
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BodyContinuity.lean -/

/- BEGIN SOURCE: VolumePolynomials/BodyTopology.lean -/
section

@[expose] public section

/-!
# Compactness of bounded families of convex bodies

This module proves the hyperspace compactness needed in Section 2 from Mathlib's
Vietoris/Hausdorff topology on nonempty compact sets. Convexity and containing
the origin are closed conditions; no support-function representation is assumed.
-/

noncomputable section

open Set TopologicalSpace Metric Filter
open scoped Topology Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bodyToNonemptyCompacts (K : ConvexBody E) : NonemptyCompacts E :=
  ⟨⟨K, K.isCompact⟩, K.nonempty⟩

@[simp] theorem coe_bodyToNonemptyCompacts (K : ConvexBody E) :
    (bodyToNonemptyCompacts K : Set E) = (K : Set E) := rfl

theorem isometry_bodyToNonemptyCompacts : Isometry (bodyToNonemptyCompacts (E := E)) := by
  apply Isometry.of_dist_eq
  intro K L
  rfl

omit [NormedSpace ℝ E] in
theorem isClosed_compacts_subset_relation :
    IsClosed {p : NonemptyCompacts E × NonemptyCompacts E | p.1 ≤ p.2} := by
  have h := isClosed_eq (NonemptyCompacts.lipschitz_sup (α := E)).continuous continuous_snd
  simpa only [sup_eq_right] using h

def combinationImage (a b : ℝ) (K : NonemptyCompacts E) : NonemptyCompacts E :=
  (K ×ˢ K).map (fun p : E × E => a • p.1 + b • p.2) (by fun_prop)

theorem continuous_combinationImage (a b : ℝ) :
    Continuous (combinationImage (E := E) a b) := by
  exact (Continuous.nonemptyCompacts_map (by fun_prop :
    Continuous (fun p : E × E => a • p.1 + b • p.2))).comp
      (NonemptyCompacts.continuous_prod.comp (continuous_id.prodMk continuous_id))

theorem convex_iff_combinationImage_le (K : NonemptyCompacts E) :
    Convex ℝ (K : Set E) ↔
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → combinationImage a b K ≤ K := by
  constructor
  · intro h a b ha hb hab x hx
    rcases hx with ⟨⟨y,z⟩, ⟨hy,hz⟩, rfl⟩
    exact h hy hz ha hb hab
  · intro h x hx y hy a b ha hb hab
    exact h a b ha hb hab ⟨(x,y), ⟨hx,hy⟩, rfl⟩

theorem isClosed_compacts_convex :
    IsClosed {K : NonemptyCompacts E | Convex ℝ (K : Set E)} := by
  simp_rw [convex_iff_combinationImage_le]
  simp only [ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ha => isClosed_iInter fun _hb => isClosed_iInter fun _hab =>
      isClosed_compacts_subset_relation.preimage
        ((continuous_combinationImage a b).prodMk continuous_id)

theorem range_bodyToNonemptyCompacts :
    Set.range (bodyToNonemptyCompacts (E := E)) =
      {K : NonemptyCompacts E | Convex ℝ (K : Set E)} := by
  ext K
  constructor
  · rintro ⟨L, rfl⟩
    exact L.convex
  · intro h
    exact ⟨⟨K, h, K.isCompact, K.nonempty⟩, rfl⟩

instance completeSpace_convexBody [CompleteSpace E] : CompleteSpace (ConvexBody E) := by
  have hr : IsClosed (Set.range (bodyToNonemptyCompacts (E := E))) := by
    rw [range_bodyToNonemptyCompacts]
    exact isClosed_compacts_convex
  exact isometry_bodyToNonemptyCompacts.isUniformEmbedding.completeSpace hr.isComplete

theorem continuous_bodyToNonemptyCompacts : Continuous (bodyToNonemptyCompacts (E := E)) :=
  isometry_bodyToNonemptyCompacts.continuous

theorem bodyToNonemptyCompacts_add (K L : ConvexBody E) :
    bodyToNonemptyCompacts (K + L) =
      (bodyToNonemptyCompacts K ×ˢ bodyToNonemptyCompacts L).map
        (fun p : E × E => p.1 + p.2) (by fun_prop) := by
  apply NonemptyCompacts.ext
  ext x
  change x ∈ ((K : Set E) + (L : Set E)) ↔ _
  rw [Set.mem_add]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨(y, z), ⟨hy, hz⟩, rfl⟩
  · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    exact ⟨y, hy, z, hz, rfl⟩

theorem continuous_add_convexBody :
    Continuous (fun p : ConvexBody E × ConvexBody E => p.1 + p.2) := by
  apply isometry_bodyToNonemptyCompacts.comp_continuous_iff.mp
  simp only [Function.comp_def, bodyToNonemptyCompacts_add]
  exact (Continuous.nonemptyCompacts_map (by fun_prop :
    Continuous (fun p : E × E => p.1 + p.2))).comp
      (NonemptyCompacts.continuous_prod.comp
        ((continuous_bodyToNonemptyCompacts.comp continuous_fst).prodMk
          (continuous_bodyToNonemptyCompacts.comp continuous_snd)))

instance continuousAdd_convexBody : ContinuousAdd (ConvexBody E) :=
  ⟨continuous_add_convexBody⟩

theorem bodyToNonemptyCompacts_smul (r : ℝ) (K : ConvexBody E) :
    bodyToNonemptyCompacts (r • K) =
      (bodyToNonemptyCompacts K).map (fun x => r • x) (by fun_prop) := by
  apply NonemptyCompacts.ext
  rfl

theorem continuous_smul_convexBody :
    Continuous (fun p : ℝ × ConvexBody E => p.1 • p.2) := by
  apply isometry_bodyToNonemptyCompacts.comp_continuous_iff.mp
  simp only [Function.comp_def, bodyToNonemptyCompacts_smul]
  apply Continuous.nonemptyCompacts_map'
    (continuous_bodyToNonemptyCompacts.comp continuous_snd)
  fun_prop

instance continuousSMul_convexBody : ContinuousSMul ℝ (ConvexBody E) :=
  ⟨continuous_smul_convexBody⟩

omit [NormedSpace ℝ E] in
theorem isClosed_compacts_contains (x : E) :
    IsClosed {K : NonemptyCompacts E | x ∈ K} := by
  have h := isClosed_compacts_subset_relation.preimage
    (continuous_const.prodMk continuous_id :
      Continuous (fun K : NonemptyCompacts E => (({x} : NonemptyCompacts E), K)))
  simpa only [Set.preimage_ofPred_eq, NonemptyCompacts.singleton_le_iff] using h

theorem isCompact_normalized_compacts {C : Set E} (hC : IsCompact C) :
    IsCompact {K : NonemptyCompacts E |
      Convex ℝ (K : Set E) ∧ (0 : E) ∈ K ∧ (K : Set E) ⊆ C} := by
  have hbase := NonemptyCompacts.isCompact_subsets_of_isCompact hC
  have hclosed := isClosed_compacts_convex.inter (isClosed_compacts_contains (0 : E))
  have h := hbase.inter_right hclosed
  convert h using 1
  ext K
  simp only [mem_ofPred_eq, mem_inter_iff]
  tauto

theorem isCompact_bodies_in_compact {C : Set E} (hC : IsCompact C) :
    IsCompact {K : ConvexBody E | (0 : E) ∈ K ∧ (K : Set E) ⊆ C} := by
  have hr : IsClosed (Set.range (bodyToNonemptyCompacts (E := E))) := by
    rw [range_bodyToNonemptyCompacts]
    exact isClosed_compacts_convex
  have h := isometry_bodyToNonemptyCompacts.isUniformInducing.isInducing.isCompact_preimage
    hr (isCompact_normalized_compacts hC)
  convert h using 1
  ext K
  simp only [mem_ofPred_eq, mem_preimage, coe_bodyToNonemptyCompacts]
  exact ⟨fun hK => ⟨K.convex, hK⟩, fun hK => hK.2⟩

end VolumePolynomials
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BodyTopology.lean -/

/- BEGIN SOURCE: VolumePolynomials/PolynomialCoordinates.lean -/
section

@[expose] public section

/-!
# Exact correspondence with homogeneous multivariate polynomials

The finite coordinate convention retains every exponent of total degree `d`.
The mutually inverse coefficient maps below justify this point formally.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace VolumePolynomials

def multiIndexOfDegree {n d : ℕ} (e : Fin n →₀ ℕ) (he : e.degree = d) : MultiIndex n d := by
  have hle : ∀ i, e i ≤ d := by
    intro i
    rw [← he, Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
  exact ⟨fun i => ⟨e i, Nat.lt_succ_of_le (hle i)⟩, by
    simpa only [← Finsupp.degree_eq_sum] using he⟩

@[simp] theorem exponent_multiIndexOfDegree {n d : ℕ} (e : Fin n →₀ ℕ)
    (he : e.degree = d) : exponent (multiIndexOfDegree e he) = e := by
  ext i
  rfl

def coefficientsOfPolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) : Coefficients n d :=
  fun α => p.coeff (exponent α)

@[simp] theorem coefficientsOfPolynomial_coefficientPolynomial {n d : ℕ}
    (c : Coefficients n d) : coefficientsOfPolynomial (coefficientPolynomial c) = c := by
  funext α
  exact coefficientPolynomial_coeff c α

theorem coefficientPolynomial_coefficientsOfPolynomial {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    coefficientPolynomial (coefficientsOfPolynomial (d := d) p) = p := by
  classical
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = d
  · rw [← exponent_multiIndexOfDegree e he, coefficientPolynomial_coeff]
    rfl
  · have hzero : p.coeff e = 0 := by
      by_contra h
      apply he
      rw [Finsupp.degree_eq_weight_one]
      exact hp h
    have hne : ∀ α : MultiIndex n d, exponent α ≠ e := by
      intro α h
      apply he
      rw [← h]
      exact degree_exponent α
    simp [coefficientPolynomial, MvPolynomial.coeff_monomial, hne, hzero]

/-- All homogeneous degree-`d` polynomials, and only those, are represented by the
finite coefficient vectors used by the geometric realization relation. -/
theorem exists_coefficientPolynomial_iff {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (∃ c : Coefficients n d, coefficientPolynomial c = p) ↔ p.IsHomogeneous d := by
  constructor
  · rintro ⟨c, rfl⟩
    exact coefficientPolynomial_homogeneous c
  · intro hp
    exact ⟨coefficientsOfPolynomial p, coefficientPolynomial_coefficientsOfPolynomial p hp⟩

theorem realizes_of_homogeneous_polynomial {n d : ℕ} (K : Fin n → Body d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d)
    (hvol : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → MvPolynomial.eval t p = volumeFunction K t) :
    Realizes K (coefficientsOfPolynomial (d := d) p) := by
  intro t ht
  rw [evaluate_eq_polynomial_eval, coefficientPolynomial_coefficientsOfPolynomial p hp]
  exact hvol t ht

end VolumePolynomials
end -- closes the original EOF section from source line 13
end -- closes the original EOF section from source line 4
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/PolynomialCoordinates.lean -/

/- BEGIN SOURCE: VolumePolynomials/RealizationContinuity.lean -/
section

@[expose] public section

/-!
# Closed realization relation and compact bounded coefficient locus

These statements concern the actual volume function of arbitrary compact convex
bodies. Polynomial existence is not assumed. The finite-dimensional space of
homogeneous coefficients embeds as a closed subspace of all functions on the
nonnegative orthant; this avoids assuming a coefficient-extraction formula.
-/

noncomputable section
open Set MeasureTheory Finset Topology
open scoped Pointwise BigOperators

namespace VolumePolynomials

abbrev NonnegativeWeights (n : ℕ) := {t : Fin n → ℝ // ∀ i, 0 ≤ t i}

def evaluationEmbedding (n d : ℕ) :
    Coefficients n d →ₗ[ℝ] (NonnegativeWeights n → ℝ) where
  toFun c t := evaluate c t.1
  map_add' c e := by
    funext t
    simp [evaluate, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    funext t
    simp [evaluate, Finset.mul_sum, mul_assoc]

theorem evaluationEmbedding_injective (n d : ℕ) :
    Function.Injective (evaluationEmbedding n d) := by
  intro c e h
  apply coefficients_eq_of_evaluate_nonneg
  intro t ht
  exact congrFun h ⟨t, ht⟩

theorem isClosedEmbedding_evaluation (n d : ℕ) :
    IsClosedEmbedding (evaluationEmbedding n d) :=
  LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (evaluationEmbedding_injective n d))

theorem continuous_evaluate {n d : ℕ} (t : Fin n → ℝ) :
    Continuous (fun c : Coefficients n d => evaluate c t) := by
  unfold evaluate
  fun_prop

theorem continuous_weightedSum {n d : ℕ} (t : Fin n → ℝ) :
    Continuous (fun K : Fin n → Body d => weightedSum K t) := by
  unfold weightedSum
  fun_prop

theorem continuous_bodyVolume (d : ℕ) : Continuous (bodyVolume (d := d)) :=
  continuous_convexBody_realMeasure (volume : Measure (Space d))

theorem continuous_volumeFunction {n d : ℕ} (t : Fin n → ℝ) :
    Continuous (fun K : Fin n → Body d => volumeFunction K t) :=
  (continuous_bodyVolume d).comp (continuous_weightedSum t)

def volumeEvaluation {n d : ℕ} (K : Fin n → Body d) : NonnegativeWeights n → ℝ :=
  fun t => volumeFunction K t.1

theorem continuous_volumeEvaluation (n d : ℕ) :
    Continuous (volumeEvaluation (n := n) (d := d)) := by
  apply continuous_pi
  intro t
  exact continuous_volumeFunction t.1

theorem realizes_iff_evaluation_eq {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} : Realizes K c ↔ evaluationEmbedding n d c = volumeEvaluation K := by
  constructor
  · intro h
    funext t
    exact h t.1 t.2
  · intro h t ht
    exact congrFun h ⟨t, ht⟩

theorem isClosed_realizes (n d : ℕ) :
    IsClosed {p : (Fin n → Body d) × Coefficients n d | Realizes p.1 p.2} := by
  simp_rw [realizes_iff_evaluation_eq]
  exact isClosed_eq ((isClosedEmbedding_evaluation n d).continuous.comp continuous_snd)
    ((continuous_volumeEvaluation n d).comp continuous_fst)

/-- Existence of a homogeneous volume polynomial passes to every Hausdorff limit
of tuples for which it has already been proved. The argument uses the closed
finite-dimensional evaluation range, so no coefficient convergence or mixed-volume
formula is assumed. -/
theorem exists_realizes_of_tendsto {n d : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : Fin n → Body d} {L : ι → Fin n → Body d}
    (hL : Filter.Tendsto L l (𝓝 K))
    (hpoly : ∀ᶠ j in l, ∃ c : Coefficients n d, Realizes (L j) c) :
    ∃ c : Coefficients n d, Realizes K c := by
  have hlim : Filter.Tendsto (fun j => volumeEvaluation (L j)) l (𝓝 (volumeEvaluation K)) :=
    (continuous_volumeEvaluation n d).continuousAt.tendsto.comp hL
  have hmem : volumeEvaluation K ∈ Set.range (evaluationEmbedding n d) := by
    apply (isClosedEmbedding_evaluation n d).isClosed_range.mem_of_tendsto hlim
    filter_upwards [hpoly] with j hj
    obtain ⟨c, hc⟩ := hj
    exact ⟨c, realizes_iff_evaluation_eq.mp hc⟩
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, realizes_iff_evaluation_eq.mpr hc⟩

/-- The set of tuples whose actual volume function is a homogeneous degree-`d`
polynomial is closed. This is an existence statement, not merely uniqueness of
coefficient vectors attached to a tuple. -/
theorem isClosed_tuples_with_volume_polynomial (n d : ℕ) :
    IsClosed {K : Fin n → Body d | ∃ c : Coefficients n d, Realizes K c} := by
  have heq : {K : Fin n → Body d | ∃ c : Coefficients n d, Realizes K c} =
      volumeEvaluation ⁻¹' Set.range (evaluationEmbedding n d) := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range, realizes_iff_evaluation_eq]
  rw [heq]
  exact (isClosedEmbedding_evaluation n d).isClosed_range.preimage
    (continuous_volumeEvaluation n d)

def boundedTuples (n d : ℕ) (C : Set (Space d)) : Set (Fin n → Body d) :=
  {K | ∀ i, (0 : Space d) ∈ K i ∧ (K i : Set (Space d)) ⊆ C}

theorem isCompact_boundedTuples (n d : ℕ) {C : Set (Space d)} (hC : IsCompact C) :
    IsCompact (boundedTuples n d C) := by
  have h := isCompact_univ_pi (fun _ : Fin n => isCompact_bodies_in_compact hC)
  simpa [Set.pi, boundedTuples] using h

def boundedVolumeLocus (n d : ℕ) (C : Set (Space d)) : Set (Coefficients n d) :=
  {c | ∃ K ∈ boundedTuples n d C, Realizes K c}

theorem boundedVolumeLocus_eq_preimage (n d : ℕ) (C : Set (Space d)) :
    boundedVolumeLocus n d C =
      evaluationEmbedding n d ⁻¹' (volumeEvaluation '' boundedTuples n d C) := by
  ext c
  constructor
  · rintro ⟨K, hK, hc⟩
    exact ⟨K, hK, (realizes_iff_evaluation_eq.mp hc).symm⟩
  · rintro ⟨K, hK, hc⟩
    exact ⟨K, hK, realizes_iff_evaluation_eq.mpr hc.symm⟩

/-- Compactness of the paper's bounded coefficient model, formulated using the
literal geometric realization relation. Lower-dimensional bodies are included. -/
theorem isCompact_boundedVolumeLocus (n d : ℕ) {C : Set (Space d)} (hC : IsCompact C) :
    IsCompact (boundedVolumeLocus n d C) := by
  rw [boundedVolumeLocus_eq_preimage]
  exact (isClosedEmbedding_evaluation n d).isCompact_preimage
    ((isCompact_boundedTuples n d hC).image (continuous_volumeEvaluation n d))

theorem boundedVolumeLocus_subset (n d : ℕ) (C : Set (Space d)) :
    boundedVolumeLocus n d C ⊆ VolumeLocus n d := by
  rintro c ⟨K, _, hK⟩
  exact ⟨K, hK⟩

end VolumePolynomials
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/RealizationContinuity.lean -/

/- BEGIN SOURCE: VolumePolynomials/ExtrusionTransport.lean -/
section


@[expose] public section

/-!
# Extrusion in volume-preserving product coordinates

This transports the interval-fiber theorem across an actual continuous linear
equivalence preserving the specified measures. It is suitable for the rational
quotient coordinates in Section 7. No relation between a coordinate determinant
and two differently represented spaces is left implicit.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace VolumePolynomials.ProductExtrusion

open PlanarExtrusion

variable {F E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsLocallyFiniteMeasure (volume : Measure E)]

theorem realVolume_image_of_measurePreserving
    (T : F ≃L[ℝ] (ℝ × E)) (hT : MeasurePreserving T volume volume) (S : Set F) :
    volume.real (T '' S) = volume.real S := by
  have h := hT.measure_preimage_emb T.toHomeomorph.measurableEmbedding (T '' S)
  rw [Set.preimage_image_eq S T.injective] at h
  exact congrArg ENNReal.toReal h.symm

theorem image_origin_segment (T : F ≃L[ℝ] (ℝ × E)) {v : F}
    (hv : T v = (1, 0)) (t : ℝ) :
    T '' ((fun s : ℝ => s • v) '' Icc 0 t) = horizontal t := by
  rw [Set.image_image]
  ext p
  constructor
  · rintro ⟨s, hs, hsp⟩
    have heq : (s, (0 : E)) = p := by
      simpa only [Function.comp_apply, map_smul, hv, Prod.smul_mk,
        smul_eq_mul, mul_one, smul_zero] using hsp
    rw [← heq]
    exact ⟨hs, rfl⟩
  · rintro ⟨hp, hp0⟩
    refine ⟨p.1, hp, ?_⟩
    change p.2 = 0 at hp0
    simp only [Function.comp_apply, map_smul, hv, Prod.smul_mk,
      smul_eq_mul, mul_one, smul_zero]
    exact Prod.ext rfl hp0.symm

theorem image_origin_segment_nonneg (T : F ≃L[ℝ] (ℝ × E)) {v : F} {c : ℝ}
    (hv : T v = (c, 0)) (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    T '' ((fun s : ℝ => s • v) '' Icc 0 t) = horizontal (t * c) := by
  have himage : T '' ((fun s : ℝ => s • v) '' Icc 0 t) =
      (fun a : ℝ => (a, (0 : E))) '' ((fun s : ℝ => s * c) '' Icc 0 t) := by
    rw [Set.image_image, Set.image_image]
    congr 1
    funext s
    simp only [Function.comp_apply, map_smul, hv, Prod.smul_mk,
      smul_eq_mul, smul_zero]
  rw [himage, image_mul_right_Icc ht hc]
  simp only [zero_mul]
  ext ⟨x, y⟩
  constructor
  · rintro ⟨s, hs, heq⟩
    rw [← heq]
    exact ⟨hs, rfl⟩
  · rintro ⟨hx, hy⟩
    change y = 0 at hy
    subst y
    exact ⟨x, hx, rfl⟩

/-- The axial component may have any nonnegative length. -/
theorem realVolume_add_origin_segment_nonneg
    (T : F ≃L[ℝ] (ℝ × E)) (hT : MeasurePreserving T volume volume)
    {C : Set F} (hC : IsCompact C) (hc : Convex ℝ C) {v : F} {c : ℝ}
    (hv : T v = (c, 0)) (hc0 : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C + (fun s : ℝ => s • v) '' Icc 0 t) =
      volume.real C + (t * c) * volume.real (projection (T '' C)) := by
  calc
    volume.real (C + (fun s : ℝ => s • v) '' Icc 0 t) =
        volume.real (T '' (C + (fun s : ℝ => s • v) '' Icc 0 t)) :=
      (realVolume_image_of_measurePreserving T hT _).symm
    _ = volume.real (T '' C + horizontal (t * c)) := by
      rw [Set.image_add T, image_origin_segment_nonneg T hv hc0 ht]
    _ = volume.real (T '' C) + (t * c) * volume.real (projection (T '' C)) :=
      realVolume_add_horizontal (hC.image T.continuous) (hc.linear_image T.toLinearMap)
        (mul_nonneg ht hc0)
    _ = volume.real C + (t * c) * volume.real (projection (T '' C)) := by
      rw [realVolume_image_of_measurePreserving T hT]

/-- Extrusion by an arbitrary nonnegative interval in a volume-preserving frame. -/
theorem realVolume_add_origin_segment
    (T : F ≃L[ℝ] (ℝ × E)) (hT : MeasurePreserving T volume volume)
    {C : Set F} (hC : IsCompact C) (hc : Convex ℝ C) {v : F}
    (hv : T v = (1, 0)) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C + (fun s : ℝ => s • v) '' Icc 0 t) =
      volume.real C + t * volume.real (projection (T '' C)) := by
  calc
    volume.real (C + (fun s : ℝ => s • v) '' Icc 0 t) =
        volume.real (T '' (C + (fun s : ℝ => s • v) '' Icc 0 t)) :=
      (realVolume_image_of_measurePreserving T hT _).symm
    _ = volume.real (T '' C + horizontal t) := by
      rw [Set.image_add T, image_origin_segment T hv]
    _ = volume.real (T '' C) + t * volume.real (projection (T '' C)) :=
      realVolume_add_horizontal (hC.image T.continuous) (hc.linear_image T.toLinearMap) ht
    _ = volume.real C + t * volume.real (projection (T '' C)) := by
      rw [realVolume_image_of_measurePreserving T hT]

theorem centered_segment_eq_singleton_add_origin (v : F) :
    (fun s : ℝ => s • v) '' Icc (-(1 / 2 : ℝ)) (1 / 2) =
      {(-(1 / 2 : ℝ)) • v} + (fun s : ℝ => s • v) '' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(-(1 / 2 : ℝ)) • v, rfl, (s + 1 / 2) • v, ?_, ?_⟩
    · exact ⟨s + 1 / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    · change (-(1 / 2 : ℝ)) • v + (s + 1 / 2) • v = s • v
      rw [← add_smul]
      congr 1
      ring
  · rintro ⟨a, ha, b, ⟨s, hs, rfl⟩, rfl⟩
    change a = (-(1 / 2 : ℝ)) • v at ha
    subst a
    refine ⟨s - 1 / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    change (s - 1 / 2) • v = (-(1 / 2 : ℝ)) • v + s • v
    rw [← add_smul]
    congr 1
    ring

theorem realVolume_add_centered_segment_nonneg
    [Measure.IsAddLeftInvariant (volume : Measure F)]
    (T : F ≃L[ℝ] (ℝ × E)) (hT : MeasurePreserving T volume volume)
    {C : Set F} (hC : IsCompact C) (hc : Convex ℝ C) {v : F} {c : ℝ}
    (hv : T v = (c, 0)) (hc0 : 0 ≤ c) :
    volume.real (C + (fun s : ℝ => s • v) '' Icc (-(1 / 2 : ℝ)) (1 / 2)) =
      volume.real C + c * volume.real (projection (T '' C)) := by
  rw [centered_segment_eq_singleton_add_origin, ← add_assoc, add_comm C, add_assoc]
  rw [Set.singleton_add]
  simp only [measureReal_def, Set.image_add_left, measure_preimage_add]
  simpa only [one_mul, measureReal_def] using
    realVolume_add_origin_segment_nonneg T hT hC hc hv hc0 (by norm_num : (0 : ℝ) ≤ 1)

/-- The centered-segment form used for the three quotient projections in Section 7. -/
theorem realVolume_add_centered_segment
    [Measure.IsAddLeftInvariant (volume : Measure F)]
    (T : F ≃L[ℝ] (ℝ × E)) (hT : MeasurePreserving T volume volume)
    {C : Set F} (hC : IsCompact C) (hc : Convex ℝ C) {v : F}
    (hv : T v = (1, 0)) :
    volume.real (C + (fun s : ℝ => s • v) '' Icc (-(1 / 2 : ℝ)) (1 / 2)) =
      volume.real C + volume.real (projection (T '' C)) := by
  rw [centered_segment_eq_singleton_add_origin, ← add_assoc, add_comm C, add_assoc]
  rw [Set.singleton_add]
  simp only [measureReal_def, Set.image_add_left, measure_preimage_add]
  simpa only [one_mul, measureReal_def] using
    realVolume_add_origin_segment T hT hC hc hv (by norm_num : (0 : ℝ) ≤ 1)

end VolumePolynomials.ProductExtrusion
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/ExtrusionTransport.lean -/

/- BEGIN SOURCE: VolumePolynomials/BodySpan.lean -/
section

@[expose] public section

/-!
# Reading subspace constraints directly from volume evaluations

For bodies translated to contain zero, the linear hull of a Minkowski sum is
the sum of their linear hulls. In dimension three, pairwise zero volumes and a
positive triple volume force the three hulls to be lines. This proof does not
assume any sign property of mixed coefficients.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials

section Hull
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def linearHull (K : ConvexBody E) : Submodule ℝ E := Submodule.span ℝ (K : Set E)

theorem mem_linearHull {K : ConvexBody E} {x : E} (hx : x ∈ K) : x ∈ linearHull K :=
  Submodule.subset_span hx

theorem linearHull_mono {K L : ConvexBody E} (h : K ≤ L) : linearHull K ≤ linearHull L :=
  Submodule.span_mono h

theorem zero_mem_body_add {K L : ConvexBody E} (hK : (0 : E) ∈ K) (hL : (0 : E) ∈ L) :
    (0 : E) ∈ K + L := Set.mem_add.mpr ⟨0, hK, 0, hL, zero_add 0⟩

theorem linearHull_add {K L : ConvexBody E} (hK : (0 : E) ∈ K) (hL : (0 : E) ∈ L) :
    linearHull (K + L) = linearHull K ⊔ linearHull L := by
  first
  | apply le_antisymm
    · apply Submodule.span_le.mpr
      intro z hz
      rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
      exact Submodule.add_mem _
        ((show linearHull K ≤ linearHull K ⊔ linearHull L from le_sup_left)
          (mem_linearHull hx))
        ((show linearHull L ≤ linearHull K ⊔ linearHull L from le_sup_right)
          (mem_linearHull hy))
    · apply sup_le
      · apply Submodule.span_le.mpr
        intro x hx
        exact mem_linearHull (Set.mem_add.mpr ⟨x, hx, 0, hL, add_zero x⟩)
      · apply Submodule.span_le.mpr
        intro y hy
        exact mem_linearHull (Set.mem_add.mpr ⟨0, hK, y, hy, zero_add y⟩)

theorem affineSpan_eq_linearHull {K : ConvexBody E} (hK : (0 : E) ∈ K) :
    affineSpan ℝ (K : Set E) = (linearHull K).toAffineSubspace :=
  affineSpan_eq_span_of_zero_mem (mem_affineSpan ℝ hK)

end Hull

theorem bodyVolume_pos_iff_linearHull_eq_top {d : ℕ} {K : Body d}
    (hK : (0 : Space d) ∈ K) : 0 < bodyVolume K ↔ linearHull K = ⊤ := by
  first
  | have hreal : 0 < bodyVolume K ↔ 0 < volume (K : Set (Space d)) := by
      constructor
      · intro h
        exact (ENNReal.toReal_pos_iff.mp h).1
      · intro h
        exact ENNReal.toReal_pos h.ne' (bodyVolume_finite K)
    have hpos : 0 < volume (K : Set (Space d)) ↔
        (interior (K : Set (Space d))).Nonempty := by
      rw [pos_iff_ne_zero, ← measure_interior_of_null_frontier
        (K.convex.addHaar_frontier volume)]
      simpa only [Set.nonempty_iff_ne_empty] using
        not_congr (isOpen_interior.measure_eq_zero_iff volume)
    rw [hreal, hpos, K.convex.interior_nonempty_iff_affineSpan_eq_top,
      affineSpan_eq_linearHull hK]
    constructor
    · intro h
      simpa only [Submodule.toAffineSubspace_direction, AffineSubspace.direction_top] using
        congrArg AffineSubspace.direction h
    · intro h
      rw [h]
      rfl

theorem bodyVolume_eq_zero_iff_linearHull_ne_top {d : ℕ} {K : Body d}
    (hK : (0 : Space d) ∈ K) : bodyVolume K = 0 ↔ linearHull K ≠ ⊤ := by
  first
  | constructor
    · intro h hz
      have hp := (bodyVolume_pos_iff_linearHull_eq_top hK).mpr hz
      rw [h] at hp
      exact lt_irrefl 0 hp
    · intro h
      apply le_antisymm _ (bodyVolume_nonneg K)
      apply le_of_not_gt
      intro hp
      exact h ((bodyVolume_pos_iff_linearHull_eq_top hK).mp hp)

section ThreeDimensions
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem finrank_le_one_of_pair_sums_proper (U V W : Submodule ℝ E)
    (hdim : finrank ℝ E = 3) (hUV : U ⊔ V ≠ ⊤) (hUW : U ⊔ W ≠ ⊤)
    (hfull : U ⊔ V ⊔ W = ⊤) : finrank ℝ U ≤ 1 := by
  first
  | by_contra h
    have hU : 2 ≤ finrank ℝ U := by omega
    have hUVdim : finrank ℝ (U ⊔ V : Submodule ℝ E) ≤ 2 := by
      have hh := Submodule.finrank_lt hUV
      rw [hdim] at hh
      omega
    have hUWdim : finrank ℝ (U ⊔ W : Submodule ℝ E) ≤ 2 := by
      have hh := Submodule.finrank_lt hUW
      rw [hdim] at hh
      omega
    have hUVeq : U = U ⊔ V :=
      Submodule.eq_of_le_of_finrank_le le_sup_left (hUVdim.trans hU)
    have hUWeq : U = U ⊔ W :=
      Submodule.eq_of_le_of_finrank_le le_sup_left (hUWdim.trans hU)
    have hVU : V ≤ U := le_sup_right.trans_eq hUVeq.symm
    have hWU : W ≤ U := le_sup_right.trans_eq hUWeq.symm
    have hfullU : U ⊔ V ⊔ W ≤ U := sup_le (sup_le le_rfl hVU) hWU
    rw [hfull] at hfullU
    exact hUV (by rw [top_unique hfullU, top_sup_eq])

theorem finrank_eq_one_of_pair_sums_proper (U V W : Submodule ℝ E)
    (hdim : finrank ℝ E = 3) (hUV : U ⊔ V ≠ ⊤) (hUW : U ⊔ W ≠ ⊤)
    (hVW : V ⊔ W ≠ ⊤) (hfull : U ⊔ V ⊔ W = ⊤) : finrank ℝ U = 1 := by
  first
  | apply le_antisymm (finrank_le_one_of_pair_sums_proper U V W hdim hUV hUW hfull)
    apply Submodule.one_le_finrank_iff.mpr
    intro hU
    apply hVW
    simpa only [hU, bot_sup_eq] using hfull

theorem finrank_le_one_of_three_pair_sums_proper (U A B C : Submodule ℝ E)
    (hdim : finrank ℝ E = 3) (hUA : U ⊔ A ≠ ⊤) (hUB : U ⊔ B ≠ ⊤)
    (hUC : U ⊔ C ≠ ⊤) (hABC : A ⊔ B ⊔ C = ⊤) : finrank ℝ U ≤ 1 := by
  first
  | by_contra h
    have hU : 2 ≤ finrank ℝ U := by omega
    have hsubset : ∀ V : Submodule ℝ E, U ⊔ V ≠ ⊤ → V ≤ U := by
      intro V hV
      have hdimUV : finrank ℝ (U ⊔ V : Submodule ℝ E) ≤ 2 := by
        have hh := Submodule.finrank_lt hV
        rw [hdim] at hh
        omega
      have heq : U = U ⊔ V :=
        Submodule.eq_of_le_of_finrank_le le_sup_left (hdimUV.trans hU)
      exact le_sup_right.trans_eq heq.symm
    have hle : A ⊔ B ⊔ C ≤ U :=
      sup_le (sup_le (hsubset A hUA) (hsubset B hUB)) (hsubset C hUC)
    rw [hABC] at hle
    exact hUA (by rw [top_unique hle, top_sup_eq])

end ThreeDimensions

/-- Three compact convex bodies in three-space have one-dimensional hulls when
every pair has zero volume and the triple has positive volume. -/
theorem frame_linearHulls_are_lines (A B C : Body 3)
    (hA : (0 : Space 3) ∈ A) (hB : (0 : Space 3) ∈ B) (hC : (0 : Space 3) ∈ C)
    (hAB : bodyVolume (A + B) = 0) (hAC : bodyVolume (A + C) = 0)
    (hBC : bodyVolume (B + C) = 0) (hABC : 0 < bodyVolume (A + B + C)) :
    finrank ℝ (linearHull A) = 1 ∧ finrank ℝ (linearHull B) = 1 ∧
      finrank ℝ (linearHull C) = 1 := by
  first
  | have hUV := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hA hB)).mp hAB
    have hUW := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hA hC)).mp hAC
    have hVW := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hB hC)).mp hBC
    have hfull := (bodyVolume_pos_iff_linearHull_eq_top
      (zero_mem_body_add (zero_mem_body_add hA hB) hC)).mp hABC
    rw [linearHull_add hA hB] at hUV
    rw [linearHull_add hA hC] at hUW
    rw [linearHull_add hB hC] at hVW
    rw [linearHull_add (zero_mem_body_add hA hB) hC, linearHull_add hA hB] at hfull
    have hdim : finrank ℝ (Space 3) = 3 := by simp [Space]
    refine ⟨finrank_eq_one_of_pair_sums_proper _ _ _ hdim hUV hUW hVW hfull, ?_, ?_⟩
    · apply finrank_eq_one_of_pair_sums_proper (linearHull B) (linearHull A) (linearHull C)
        hdim (by simpa [sup_comm] using hUV) hVW hUW
      simpa [sup_comm, sup_left_comm, sup_assoc] using hfull
    · apply finrank_eq_one_of_pair_sums_proper (linearHull C) (linearHull A) (linearHull B)
        hdim (by simpa [sup_comm] using hUW) (by simpa [sup_comm] using hVW) hUV
      simpa [sup_comm, sup_left_comm, sup_assoc] using hfull

/-- A nonempty compact convex body with one-dimensional linear hull is an
actual closed segment. The endpoints are attained extrema of a linear
coordinate, including the possibility of a degenerate segment. -/
theorem exists_segment_of_finrank_linearHull_eq_one {d : ℕ} (K : Body d)
    (hK : finrank ℝ (linearHull K) = 1) :
    ∃ a b : Space d, a ∈ K ∧ b ∈ K ∧ (K : Set (Space d)) = segment ℝ a b := by
  first
  | have hnonzero : linearHull K ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hK
      exact Nat.zero_ne_one hK
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnonzero
    have hspan : linearHull K = ℝ ∙ v :=
      eq_span_singleton_of_mem_of_finrank_eq_one hK hv hv0
    obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := by
      by_contra h
      apply hv0
      funext i
      exact not_not.mp (fun hi => h ⟨i, hi⟩)
    let f : Space d →L[ℝ] ℝ := (v i)⁻¹ • ContinuousLinearMap.proj i
    have hreconstruct : ∀ x ∈ linearHull K, f x • v = x := by
      intro x hx
      rw [hspan] at hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change ((v i)⁻¹ * (r * v i)) • v = r • v
      congr 1
      field_simp
    obtain ⟨a, ha, hmin⟩ := K.isCompact.exists_isMinOn K.nonempty f.continuous.continuousOn
    obtain ⟨b, hb, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty f.continuous.continuousOn
    refine ⟨a, b, ha, hb, subset_antisymm ?_ (K.convex.segment_subset ha hb)⟩
    intro x hx
    have hfx : f x ∈ segment ℝ (f a) (f b) := by
      rw [segment_eq_Icc (hmin hb)]
      exact ⟨hmin hx, hmax hx⟩
    change f.toLinearMap.toAffineMap x ∈
      segment ℝ (f.toLinearMap.toAffineMap a) (f.toLinearMap.toAffineMap b) at hfx
    rw [← image_segment ℝ f.toLinearMap.toAffineMap a b] at hfx
    obtain ⟨y, hy, hfy⟩ := hfx
    change f y = f x at hfy
    have hyK := K.convex.segment_subset ha hb hy
    have hyx : y = x := by
      calc
        y = f y • v := (hreconstruct y (mem_linearHull hyK)).symm
        _ = f x • v := by rw [hfy]
        _ = x := hreconstruct x (mem_linearHull hx)
    simpa only [hyx] using hy

theorem exists_segment_of_finrank_linearHull_le_one {d : ℕ} (K : Body d)
    (hzero : (0 : Space d) ∈ K) (hK : finrank ℝ (linearHull K) ≤ 1) :
    ∃ a b : Space d, a ∈ K ∧ b ∈ K ∧ (K : Set (Space d)) = segment ℝ a b := by
  first
  | rcases Nat.eq_zero_or_pos (finrank ℝ (linearHull K)) with hdim | hdim
    · have hbot : linearHull K = ⊥ := Submodule.finrank_eq_zero.mp hdim
      refine ⟨0, 0, hzero, hzero, ?_⟩
      rw [segment_same]
      apply subset_antisymm
      · intro x hx
        have hmem := mem_linearHull hx
        rw [hbot] at hmem
        simpa only [Submodule.mem_bot, Set.mem_singleton_iff] using hmem
      · exact singleton_subset_iff.mpr hzero
    · exact exists_segment_of_finrank_linearHull_eq_one K (by omega)

/-- Testing zero volume against the three spanning frame lines forces each
additional compact convex body to be a segment (possibly a point). -/
theorem body_is_segment_of_three_zero_volumes (H A B C : Body 3)
    (hH : (0 : Space 3) ∈ H) (hA : (0 : Space 3) ∈ A)
    (hB : (0 : Space 3) ∈ B) (hC : (0 : Space 3) ∈ C)
    (hHA : bodyVolume (H + A) = 0) (hHB : bodyVolume (H + B) = 0)
    (hHC : bodyVolume (H + C) = 0) (hABC : 0 < bodyVolume (A + B + C)) :
    ∃ a b : Space 3, a ∈ H ∧ b ∈ H ∧ (H : Set (Space 3)) = segment ℝ a b := by
  first
  | apply exists_segment_of_finrank_linearHull_le_one H hH
    have hUA := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hH hA)).mp hHA
    have hUB := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hH hB)).mp hHB
    have hUC := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hH hC)).mp hHC
    have hfull := (bodyVolume_pos_iff_linearHull_eq_top
      (zero_mem_body_add (zero_mem_body_add hA hB) hC)).mp hABC
    rw [linearHull_add hH hA] at hUA
    rw [linearHull_add hH hB] at hUB
    rw [linearHull_add hH hC] at hUC
    rw [linearHull_add (zero_mem_body_add hA hB) hC, linearHull_add hA hB] at hfull
    exact finrank_le_one_of_three_pair_sums_proper _ _ _ _ (by simp [Space])
      hUA hUB hUC hfull

/-- A zero volume test against a two-dimensional body forces containment in
that body's plane once both bodies have been translated to contain zero. -/
theorem linearHull_le_of_volume_zero_sum (K L : Body 3)
    (hK : (0 : Space 3) ∈ K) (hL : (0 : Space 3) ∈ L)
    (hdimL : finrank ℝ (linearHull L) = 2)
    (hvol : bodyVolume (K + L) = 0) : linearHull K ≤ linearHull L := by
  first
  | have hproper := (bodyVolume_eq_zero_iff_linearHull_ne_top
      (zero_mem_body_add hK hL)).mp hvol
    rw [linearHull_add hK hL] at hproper
    have hdim : finrank ℝ (linearHull K ⊔ linearHull L : Submodule ℝ (Space 3)) ≤ 2 := by
      have h := Submodule.finrank_lt hproper
      have hspace : finrank ℝ (Space 3) = 3 := by simp [Space]
      rw [hspace] at h
      omega
    have heq : linearHull L = linearHull K ⊔ linearHull L :=
      Submodule.eq_of_le_of_finrank_le le_sup_right (hdim.trans_eq hdimL.symm)
    exact le_sup_left.trans_eq heq.symm

theorem body_subset_linearHull_of_volume_zero_sum (K L : Body 3)
    (hK : (0 : Space 3) ∈ K) (hL : (0 : Space 3) ∈ L)
    (hdimL : finrank ℝ (linearHull L) = 2)
    (hvol : bodyVolume (K + L) = 0) : (K : Set (Space 3)) ⊆ linearHull L := by
  first
  | intro x hx
    exact linearHull_le_of_volume_zero_sum K L hK hL hdimL hvol (mem_linearHull hx)

/-- All three members of a volume-calibrated frame are genuine segments. -/
theorem frame_bodies_are_segments (A B C : Body 3)
    (hA : (0 : Space 3) ∈ A) (hB : (0 : Space 3) ∈ B) (hC : (0 : Space 3) ∈ C)
    (hAB : bodyVolume (A + B) = 0) (hAC : bodyVolume (A + C) = 0)
    (hBC : bodyVolume (B + C) = 0) (hABC : 0 < bodyVolume (A + B + C)) :
    (∃ a b : Space 3, a ∈ A ∧ b ∈ A ∧ (A : Set (Space 3)) = segment ℝ a b) ∧
    (∃ a b : Space 3, a ∈ B ∧ b ∈ B ∧ (B : Set (Space 3)) = segment ℝ a b) ∧
    (∃ a b : Space 3, a ∈ C ∧ b ∈ C ∧ (C : Set (Space 3)) = segment ℝ a b) := by
  first
  | obtain ⟨ha, hb, hc⟩ := frame_linearHulls_are_lines A B C hA hB hC hAB hAC hBC hABC
    exact ⟨exists_segment_of_finrank_linearHull_eq_one A ha,
      exists_segment_of_finrank_linearHull_eq_one B hb,
      exists_segment_of_finrank_linearHull_eq_one C hc⟩

end VolumePolynomials
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BodySpan.lean -/

/- BEGIN SOURCE: VolumePolynomials/OneBody.lean -/
section

@[expose] public section

/-!
# The complete one-body realization locus

This is the one-body branch of Theorem 1.1, for every positive dimension. It is
proved directly with Lebesgue volume and a dilated unit cube. No mixed-volume
existence theorem is assumed.
-/

noncomputable section

open Set MeasureTheory Finset
open scoped Pointwise BigOperators

namespace VolumePolynomials

def oneIndex (d : ℕ) : MultiIndex 1 d :=
  ⟨fun _ => ⟨d, Nat.lt_succ_self d⟩, by simp⟩

theorem oneIndex_unique {d : ℕ} (α : MultiIndex 1 d) : α = oneIndex d := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa [oneIndex] using α.2

instance unique_oneIndex (d : ℕ) : Unique (MultiIndex 1 d) where
  default := oneIndex d
  uniq := oneIndex_unique

@[simp] theorem evaluate_oneVariable {d : ℕ} (c : Coefficients 1 d) (t : Fin 1 → ℝ) :
    evaluate c t = c (oneIndex d) * t 0 ^ d := by
  have hdefault : (default : MultiIndex 1 d) = oneIndex d := oneIndex_unique _
  simp only [evaluate, Fintype.sum_unique, hdefault, oneIndex, Fin.prod_univ_one]

@[simp] theorem sum_coefficients_oneVariable {d : ℕ} (c : Coefficients 1 d) :
    ∑ α, c α = c (oneIndex d) := by
  exact Fintype.sum_unique c

def unitCube (d : ℕ) : Body d where
  carrier := Set.Icc 0 1
  convex' := convex_Icc _ _
  isCompact' := isCompact_Icc
  nonempty' := ⟨0, le_rfl, by intro i; exact zero_le_one⟩

@[simp] theorem bodyVolume_unitCube (d : ℕ) : bodyVolume (unitCube d) = 1 := by
  have h : (0 : Space d) ≤ 1 := fun _ => zero_le_one
  change (volume (Set.Icc (0 : Space d) 1)).toReal = 1
  simpa using Real.volume_Icc_pi_toReal h

theorem exists_body_of_volume {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) :
    ∃ K : Body d, bodyVolume K = a := by
  refine ⟨(a ^ (d : ℝ)⁻¹) • unitCube d, ?_⟩
  rw [bodyVolume_smul _ (Real.rpow_nonneg ha _), bodyVolume_unitCube, mul_one]
  exact Real.rpow_inv_natCast_pow ha hd.ne'

/-- Every nonnegative coefficient, including zero, is realized by one compact
convex body in every positive dimension. -/
theorem oneBody_realizable_iff {d : ℕ} (hd : 0 < d) (c : Coefficients 1 d) :
    c ∈ VolumeLocus 1 d ↔ 0 ≤ c (oneIndex d) := by
  constructor
  · rintro ⟨K, hK⟩
    simpa only [sum_coefficients_oneVariable] using hK.sum_coefficients_nonneg
  · intro hc
    obtain ⟨K, hK⟩ := exists_body_of_volume hd hc
    refine ⟨fun _ => K, fun t ht => ?_⟩
    simp only [volumeFunction, weightedSum, Fin.sum_univ_one, evaluate_oneVariable]
    rw [bodyVolume_smul _ (ht 0), hK, mul_comm]

theorem oneBody_realizable_iff_coefficients_nonneg {d : ℕ} (hd : 0 < d)
    (c : Coefficients 1 d) : c ∈ VolumeLocus 1 d ↔ ∀ α, 0 ≤ c α := by
  rw [oneBody_realizable_iff hd]
  exact ⟨fun h α => oneIndex_unique α ▸ h, fun h => h _⟩

end VolumePolynomials
end -- closes the original EOF section from source line 15
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/OneBody.lean -/

/- BEGIN SOURCE: VolumePolynomials/BodyFrames.lean -/
section

@[expose] public section

/-!
# Normalizing segment frames by their actual volume

A finite family of segments is the linear image of a unit cube after
independent translations. A volume-one hypothesis therefore forces the
column map to have determinant modulus one and supplies an invertible
normalizing map. No mixed-volume or determinant formula is assumed.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials

section Segments
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def segmentBody (a b : E) : ConvexBody E where
  carrier := segment ℝ a b
  convex' := convex_segment a b
  isCompact' := by
    first
    | rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
  nonempty' := ⟨a, left_mem_segment ℝ a b⟩

@[simp] theorem coe_segmentBody (a b : E) :
    (segmentBody a b : Set E) = segment ℝ a b := rfl

@[simp] theorem translate_segmentBody (v a b : E) :
    translateBody v (segmentBody a b) = segmentBody (v + a) (v + b) := by
  first
  | apply ConvexBody.ext
    simp only [coe_translateBody, coe_segmentBody, vadd_segment, vadd_eq_add]

@[simp] theorem map_segmentBody (f : E →L[ℝ] F) (a b : E) :
    mapBody f (segmentBody a b) = segmentBody (f a) (f b) := by
  first
  | apply ConvexBody.ext
    exact image_segment ℝ f.toLinearMap.toAffineMap a b

theorem body_eq_segmentBody {K : ConvexBody E} {a b : E}
    (h : (K : Set E) = segment ℝ a b) : K = segmentBody a b :=
  ConvexBody.ext h

end Segments

def coordinateSegment {d : ℕ} (i : Fin d) : Body d :=
  segmentBody 0 (Pi.single i 1)

@[simp] theorem zero_mem_coordinateSegment {d : ℕ} (i : Fin d) :
    (0 : Space d) ∈ coordinateSegment i := left_mem_segment ℝ _ _

theorem linearHull_segmentBody_zero {d : ℕ} (v : Space d) :
    linearHull (segmentBody 0 v) = ℝ ∙ v := by
  first
  | apply le_antisymm
    · apply Submodule.span_le.mpr
      exact (Submodule.convex (ℝ ∙ v)).segment_subset
        (Submodule.zero_mem _) (Submodule.mem_span_singleton_self v)
    · apply Submodule.span_le.mpr
      intro x hx
      have h : x = v := Set.mem_singleton_iff.mp hx
      rw [h]
      exact mem_linearHull (right_mem_segment ℝ (0 : Space d) v)

theorem linearHull_coordinateSegment_pair {d : ℕ} (i j : Fin d) :
    linearHull (coordinateSegment i + coordinateSegment j) =
      Submodule.span ℝ {Pi.single i (1 : ℝ), Pi.single j 1} := by
  first
  | rw [linearHull_add (zero_mem_coordinateSegment i) (zero_mem_coordinateSegment j)]
    simp only [coordinateSegment, linearHull_segmentBody_zero, ← Submodule.span_union,
      Set.singleton_union]

theorem finrank_coordinateSegment_pair {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    finrank ℝ (linearHull (coordinateSegment i + coordinateSegment j)) = 2 := by
  first
  | have hli : LinearIndependent ℝ ![(Pi.single i (1 : ℝ) : Space d), Pi.single j 1] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      constructor
      · have hi := congrFun h i
        simpa [Pi.single_apply, hij, hij.symm] using hi
      · have hj := congrFun h j
        simpa [Pi.single_apply, hij, hij.symm] using hj
    rw [linearHull_coordinateSegment_pair]
    have hrange : Set.range ![(Pi.single i (1 : ℝ) : Space d), Pi.single j 1] =
        {(Pi.single i (1 : ℝ) : Space d), Pi.single j 1} := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hdim := finrank_span_eq_card hli
    rw [hrange] at hdim
    simpa only [Fintype.card_fin] using hdim

/-- The volume test against two coordinate segments has its literal geometric
meaning: the body has zero remaining coordinate after translation to the
origin. This is the plane constraint used in the nine-body pattern. -/
theorem coordinate_eq_zero_of_volume_zero (K : Body 3) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hzero : (0 : Space 3) ∈ K)
    (hvol : bodyVolume (K + coordinateSegment i + coordinateSegment j) = 0) :
    ∀ x ∈ K, x k = 0 := by
  first
  | have hvol' : bodyVolume (K + (coordinateSegment i + coordinateSegment j)) = 0 := by
      simpa only [add_assoc] using hvol
    have hsub := body_subset_linearHull_of_volume_zero_sum K
      (coordinateSegment i + coordinateSegment j) hzero
      (zero_mem_body_add (zero_mem_coordinateSegment i) (zero_mem_coordinateSegment j))
      (finrank_coordinateSegment_pair i j hij) hvol'
    intro x hx
    have hmem := hsub hx
    rw [linearHull_coordinateSegment_pair] at hmem
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hmem
    simp [Pi.single_apply, hik, hjk, hik.symm, hjk.symm]

def frameColumnMap {d : ℕ} (v : Fin d → Space d) : Space d →L[ℝ] Space d :=
  (Pi.basisFun ℝ (Fin d)).constrL v

@[simp] theorem frameColumnMap_apply {d : ℕ} (v : Fin d → Space d) (x : Space d) :
    frameColumnMap v x = ∑ i, x i • v i := by
  first
  | simp [frameColumnMap, Basis.constrL_apply]

@[simp] theorem frameColumnMap_basis {d : ℕ} (v : Fin d → Space d) (i : Fin d) :
    frameColumnMap v (Pi.single i 1) = v i := by
  first
  | simpa only [frameColumnMap, Pi.basisFun_apply] using
      (Pi.basisFun ℝ (Fin d)).constrL_basis v i

theorem map_unitCube_eq_sum_segments {d : ℕ} (v : Fin d → Space d) :
    mapBody (frameColumnMap v) (unitCube d) = ∑ i, segmentBody 0 (v i) := by
  first
  | apply ConvexBody.ext
    rw [coe_mapBody, coe_sum_body]
    change (frameColumnMap v) '' Set.Icc 0 1 = ∑ i, segment ℝ 0 (v i)
    rw [← parallelepiped_eq_sum_segment]
    simp only [parallelepiped, frameColumnMap_apply]

theorem bodyVolume_sum_origin_segments {d : ℕ} (v : Fin d → Space d) :
    bodyVolume (∑ i, segmentBody 0 (v i)) =
      |LinearMap.det (frameColumnMap v).toLinearMap| := by
  first
  | rw [← map_unitCube_eq_sum_segments, bodyVolume_map, bodyVolume_unitCube, mul_one]

theorem sum_origin_segments_eq_translate {d : ℕ} (a b : Fin d → Space d) :
    (∑ i, segmentBody 0 (b i - a i)) =
      translateBody (-(∑ i, a i)) (∑ i, segmentBody (a i) (b i)) := by
  first
  | have h := weightedSum_translate (fun i => segmentBody (a i) (b i))
      (fun i => -a i) (fun _ => (1 : ℝ))
    simpa only [weightedSum_one, one_smul, Finset.sum_neg_distrib,
      translate_segmentBody, neg_add_cancel, neg_add_eq_sub] using h

theorem normalize_origin_segment_frame {d : ℕ} (v : Fin d → Space d)
    (hvol : bodyVolume (∑ i, segmentBody 0 (v i)) = 1) :
    ∃ g : Space d ≃L[ℝ] Space d,
      |LinearMap.det g.toLinearEquiv.toLinearMap| = 1 ∧
      ∀ i, g (v i) = Pi.single i 1 := by
  first
  | let f : Space d →L[ℝ] Space d := frameColumnMap v
    have hdet : |LinearMap.det f.toLinearMap| = 1 := by
      rw [← bodyVolume_sum_origin_segments, hvol]
    have hne : LinearMap.det f.toLinearMap ≠ 0 := by
      intro h
      rw [h, abs_zero] at hdet
      exact zero_ne_one hdet
    let e : Space d ≃L[ℝ] Space d := f.toContinuousLinearEquivOfDetNeZero hne
    refine ⟨e.symm, ?_, fun i => ?_⟩
    · change |LinearMap.det e.toLinearEquiv.symm.toLinearMap| = 1
      rw [LinearEquiv.det_coe_symm, abs_inv]
      change |LinearMap.det f.toLinearMap|⁻¹ = 1
      rw [hdet, inv_one]
    · apply e.injective
      rw [e.apply_symm_apply]
      exact (frameColumnMap_basis v i).symm

/-- A volume-one segment frame in any dimension is carried to the standard
coordinate segments by independent translations and a common continuous
linear equivalence whose determinant has modulus one. -/
theorem normalize_segment_frame {d : ℕ} (a b : Fin d → Space d)
    (hvol : bodyVolume (∑ i, segmentBody (a i) (b i)) = 1) :
    ∃ g : Space d ≃L[ℝ] Space d,
      |LinearMap.det g.toLinearEquiv.toLinearMap| = 1 ∧
      ∀ i, mapBody g.toContinuousLinearMap
        (translateBody (-a i) (segmentBody (a i) (b i))) =
          segmentBody 0 (Pi.single i 1) := by
  first
  | have hv : bodyVolume (∑ i, segmentBody 0 (b i - a i)) = 1 := by
      rw [sum_origin_segments_eq_translate, bodyVolume_translate, hvol]
    obtain ⟨g, hg, hgv⟩ := normalize_origin_segment_frame (fun i => b i - a i) hv
    refine ⟨g, hg, fun i => ?_⟩
    rw [translate_segmentBody, neg_add_cancel, neg_add_eq_sub, map_segmentBody,
      map_zero]
    change segmentBody (0 : Space d) (g (b i - a i)) = segmentBody 0 (Pi.single i 1)
    rw [hgv]

end VolumePolynomials
end -- closes the original EOF section from source line 20
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BodyFrames.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Convex/LogConcave.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

-- Proof-only: convexity of powers of a nonnegative convex function.

/-!
# Log-concave functions

A function `f : E → ℝ≥0∞` on a real vector space is *log-concave* if
`f x ^ a * f y ^ b ≤ f (a • x + b • y)` whenever `0 ≤ a`, `0 ≤ b` and `a + b = 1`. For a
positive real-valued function this says exactly that its logarithm is concave
(`TauCeti.logConcave_ofReal_exp_iff`), while the value `0` allowed by `ℝ≥0∞` makes the indicator
of a convex set log-concave.

Taking values in `ℝ≥0∞` is what makes the notion stable under integration: the marginal
`x ↦ ∫⁻ y, f (x, y) ∂ν` of a log-concave function is log-concave whenever `ν` satisfies the
Prékopa–Leindler inequality, with no finiteness hypothesis on the integrals
(`TauCeti.LogConcave.lintegral_prod_right`, in
`TauCeti.MeasureTheory.Integral.PrekopaLeindler`). Marginals of this kind are the measures of
the slices of a convex body, and are the objects of Vaaler's cube-slicing theorem.

## Main definitions

* `TauCeti.LogConcave f`: the function `f : E → ℝ≥0∞` is log-concave.

## Main results

* `TauCeti.logConcave_ofReal_exp_iff`: `x ↦ exp (g x)` is log-concave if and only if `g` is
  concave.
* `TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm`: the Gaussian `x ↦ exp (-c ‖x‖ ^ 2)` is
  log-concave.
* `TauCeti.logConcave_indicator_iff`: the indicator of a set at a nonzero value is log-concave if
  and only if the set is convex.
* `TauCeti.LogConcave.convex_support`, `TauCeti.LogConcave.convex_ge`,
  `TauCeti.LogConcave.convex_gt`: the support and the superlevel sets of a log-concave function
  are convex.
* `TauCeti.LogConcave.mul`, `TauCeti.LogConcave.comp_linearMap`: products and linear
  substitutions preserve log-concavity.
* `TauCeti.LogConcave.apply_le_apply_zero`: an even log-concave function is largest at the
  origin.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Definition C.3.1 and Remark C.3.2.

The definition and the convexity statements are adapted from the Apache-2.0 formalization of
Vaaler's theorem in `rwst/Subspace-Theorems` (file `ArithmeticHeights/LogConcave.lean`), by
Ralf Stephan.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- A function `f : E → ℝ≥0∞` on a real vector space is **log-concave** if
`f x ^ a * f y ^ b ≤ f (a • x + b • y)` for all `x`, `y` and all weights `0 ≤ a`, `0 ≤ b` with
`a + b = 1`. For positive real-valued `f` this says that `Real.log ∘ f` is concave. -/
def LogConcave (f : E → ℝ≥0∞) : Prop :=
  ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 → f x ^ a * f y ^ b ≤ f (a • x + b • y)

theorem logConcave_def {f : E → ℝ≥0∞} :
    LogConcave f ↔ ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f x ^ a * f y ^ b ≤ f (a • x + b • y) :=
  Iff.rfl

namespace LogConcave

variable {f g : E → ℝ≥0∞}

/-- The defining inequality of a log-concave function. -/
theorem rpow_mul_rpow_le (hf : LogConcave f) {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : f x ^ a * f y ^ b ≤ f (a • x + b • y) :=
  hf ha hb hab

/-- The minimum of two values of a log-concave function is at most its value at any convex
combination of the two points. -/
theorem ge_on_segment' (hf : LogConcave f) {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : min (f x) (f y) ≤ f (a • x + b • y) := by
  first
  | calc min (f x) (f y) = min (f x) (f y) ^ a * min (f x) (f y) ^ b := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
      _ ≤ f x ^ a * f y ^ b := by gcongr <;> simp
      _ ≤ f (a • x + b • y) := hf ha hb hab

/-- **Every superlevel set of a log-concave function is convex.** -/
theorem convex_ge (hf : LogConcave f) (r : ℝ≥0∞) : Convex ℝ {x | r ≤ f x} :=
  fun _ hx _ hy _ _ ha hb hab ↦ (le_min hx hy).trans (hf.ge_on_segment' ha hb hab)

/-- **Every strict superlevel set of a log-concave function is convex.** -/
theorem convex_gt (hf : LogConcave f) (r : ℝ≥0∞) : Convex ℝ {x | r < f x} :=
  fun _ hx _ hy _ _ ha hb hab ↦ (lt_min hx hy).trans_le (hf.ge_on_segment' ha hb hab)

/-- **The support of a log-concave function is convex** (Bombieri–Gubler, Remark C.3.2). -/
theorem convex_support (hf : LogConcave f) : Convex ℝ (Function.support f) := by
  first
  | simpa only [Function.support, pos_iff_ne_zero] using hf.convex_gt 0

/-- A product of log-concave functions is log-concave. -/
protected theorem mul (hf : LogConcave f) (hg : LogConcave g) : LogConcave (f * g) := by
  first
  | intro x y a b ha hb hab
    simp only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb]
    calc f x ^ a * g x ^ a * (f y ^ b * g y ^ b) = f x ^ a * f y ^ b * (g x ^ a * g y ^ b) := by
          ring
      _ ≤ f (a • x + b • y) * g (a • x + b • y) := mul_le_mul' (hf ha hb hab) (hg ha hb hab)

/-- Composing a log-concave function with a linear map gives a log-concave function. -/
theorem comp_linearMap (hf : LogConcave f) (L : F →ₗ[ℝ] E) : LogConcave (f ∘ L) := by
  first
  | intro x y a b ha hb hab
    simpa only [Function.comp_apply, map_add, map_smul] using hf (x := L x) (y := L y) ha hb hab

/-- **An even log-concave function is largest at the origin.** Applied to the measures of the
parallel slices of a symmetric convex body, this says that the central slice is the largest. -/
theorem apply_le_apply_zero {G : Type*} [AddCommGroup G] [Module ℝ G] {f : G → ℝ≥0∞}
    (hf : LogConcave f) (hfe : f.Even) (x : G) : f x ≤ f 0 := by
  first
  | have h := hf.ge_on_segment' (x := x) (y := -x) (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    rwa [hfe x, min_self, show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • -x = 0 by module] at h

end LogConcave

/-- A constant function is log-concave. -/
theorem logConcave_const (c : ℝ≥0∞) : LogConcave fun _ : E ↦ c := fun _ _ _ _ ha hb hab ↦ by
  rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]

/-- The indicator of a convex set is log-concave, at any value. -/
theorem _root_.Convex.logConcave_indicator {s : Set E} (hs : Convex ℝ s) (c : ℝ≥0∞) :
    LogConcave (s.indicator fun _ ↦ c) := by
  first
  | intro x y a b ha hb hab
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem (hs hx hy ha hb hab),
          ← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
      · rcases hb.eq_or_lt with rfl | hb
        · simp_all
        · simp [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hb]
    · rcases ha.eq_or_lt with rfl | ha
      · simp_all
      · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ha]

/-- The indicator of a set at a nonzero value is log-concave if and only if the set is convex. -/
theorem logConcave_indicator_iff {s : Set E} {c : ℝ≥0∞} (hc : c ≠ 0) :
    LogConcave (s.indicator fun _ ↦ c) ↔ Convex ℝ s :=
  ⟨fun h ↦ by simpa [Function.support_const hc] using h.convex_support,
    fun hs ↦ hs.logConcave_indicator c⟩

/-- A function `x ↦ exp (g x)` is log-concave if and only if `g` is concave. -/
theorem logConcave_ofReal_exp_iff {g : E → ℝ} :
    LogConcave (fun x ↦ ENNReal.ofReal (Real.exp (g x))) ↔ ConcaveOn ℝ univ g := by
  first
  | have key (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
        ENNReal.ofReal (Real.exp (g x)) ^ a * ENNReal.ofReal (Real.exp (g y)) ^ b =
          ENNReal.ofReal (Real.exp (a * g x + b * g y)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb, ← Real.exp_mul, ← Real.exp_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm (g x), mul_comm (g y)]
    refine ⟨fun h ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
      fun h x y a b ha hb hab ↦ ?_⟩
    · have := h (x := x) (y := y) ha hb hab
      rw [key x y ha hb, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at this
      simpa only [smul_eq_mul] using this
    · rw [key x y ha hb]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (h.2 trivial trivial ha hb hab))

/-- The Gaussian `x ↦ exp (-c ‖x‖ ^ 2)` on a real normed space is log-concave for `0 ≤ c`. -/
theorem logConcave_ofReal_exp_neg_mul_sq_norm {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] {c : ℝ} (hc : 0 ≤ c) :
    LogConcave fun x : G ↦ ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)) := by
  first
  | refine logConcave_ofReal_exp_iff.2 ?_
    have h := ((convexOn_norm (convex_univ (𝕜 := ℝ) (E := G))).pow
      (fun x _ ↦ norm_nonneg x) 2).neg.smul hc
    convert h using 2 with x
    simp [neg_mul, smul_eq_mul]

end TauCeti
end -- closes the original EOF section from source line 61
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Convex/LogConcave.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/SpecialFunctions/Pow/Integral.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

-- `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals` is imported privately: it supplies
-- `not_integrableOn_Ioi_rpow`, used only inside the proof of
-- `TauCeti.lintegral_ofReal_rpow_Ioi`.
-- `Mathlib.Analysis.SpecialFunctions.Integrals.Basic` is imported privately: it supplies the
-- interval integral of `t ^ s`, used only inside the proof of
-- `TauCeti.lintegral_ofReal_rpow_Ioo`.

/-!
# Lower integrals of a real power, and the layer cake formula in `ℝ≥0∞`

This file collects the two lower integrals of `t ↦ t ^ s` on a half-line that the real
interpolation method needs, and uses them to transport Mathlib's layer cake formula from
real-valued to `ℝ≥0∞`-valued functions.

For `-1 < s` the function `t ↦ t ^ s` is integrable near `0` and not integrable near `∞`, and the
two computations below are the two halves of that dichotomy:
`TauCeti.lintegral_ofReal_rpow_Ioo` evaluates `∫⁻ t in (0, a), t ^ s` to the expected
antiderivative for such an `s`, while `TauCeti.lintegral_ofReal_rpow_Ioi` records that
`∫⁻ t in (0, ∞), t ^ s` diverges — the latter for *every* exponent `s`, since a power that is
integrable at the origin is not integrable at infinity and conversely.

`TauCeti.lintegral_indicator_ofReal_rpow_Ioi` packages the two together as the single formula the
real interpolation method uses: the integral over `(0, ∞)` of `t ^ s` cut off at the height where
`c * t` reaches a threshold `a : ℝ≥0∞`, which is the finite antiderivative when `a` is finite and
`∞` when it is not.

`TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi` is the companion over the complementary region,
where `c * t` has already passed the threshold. There the roles of the two endpoints are
exchanged: the integral converges at infinity and diverges at the origin, so the exponent range is
`s < -1` and the value is `∞` exactly when the threshold is `0`. The two together are what the
real interpolation method between two finite exponents integrates against, the first for the part
of a function above a height and the second for the part below it.

The layer cake formula `∫⁻ u ^ p = p * ∫⁻ t in (0, ∞), ν {u > t} * t ^ (p - 1)` is in Mathlib as
`MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`, but only for a nonnegative *real-valued*
`u`. Analysis in `ℝ≥0∞` — where the operators of interpolation theory naturally land, since a
supremum of averages such as the Hardy–Littlewood maximal function is defined without any
finiteness hypothesis — needs the version for `u : β → ℝ≥0∞`, which is
`TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul` below. The superlevel sets there are cut
at the `ℝ≥0∞`-valued threshold `ENNReal.ofReal t`, which is what distinguishes the statement from
Mathlib's.

The passage between the two is by `ENNReal.toReal`, which is faithful exactly where `u` is finite.
Where `u = ∞` on a set of positive measure both sides are `∞`: the left because `u ^ p = ∞`
there, and the right because every superlevel set then has measure at least that of `{u = ∞}`,
and `∫⁻ t in (0, ∞), t ^ (p - 1)` diverges. That is where `TauCeti.lintegral_ofReal_rpow_Ioi` is
used, and it is why the statement needs no finiteness hypothesis on `u`.

## Main declarations

* `TauCeti.lintegral_ofReal_rpow_Ioo`: `∫⁻ t in (0, a), t ^ s = a ^ (s + 1) / (s + 1)` for
  `-1 < s` and `0 ≤ a`.
* `TauCeti.lintegral_ofReal_rpow_Ioi`: `∫⁻ t in (0, ∞), t ^ s = ∞`, for every `s`.
* `TauCeti.lintegral_indicator_ofReal_rpow_Ioi`: the same integral truncated at the height where
  `c * t` reaches `a : ℝ≥0∞`, evaluated to `c ^ (-(s + 1)) / (s + 1) * a ^ (s + 1)`.
* `TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi`: the integral over the complementary region,
  where `c * t` is at least `a`, evaluated to `c ^ (-(s + 1)) / (-(s + 1)) * a ^ (s + 1)` for
  `s < -1`.
* `TauCeti.setLIntegral_Ioc_ite_rpow_le`: an upper-tail bound for a negative power restricted by
  a linear threshold.
* `TauCeti.setLIntegral_Ioc_rpow_mul_ite_le`: the same bound with constant and linear weights.
* `TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul`: the layer cake formula for an
  `ℝ≥0∞`-valued function.
* `TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top`: a function with finite positive
  power integral is carried by a σ-finite part of the measure.

## References

* L. Grafakos, *Classical Fourier Analysis*, Proposition 1.1.4.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {s : ℝ}

/-- The lower integral of `t ^ s` over a bounded interval `(0, a)`, for `-1 < s` and `0 ≤ a`: the
power is integrable at the origin and the value is the expected antiderivative.

Nonnegativity of `a` is needed: for `a < 0` the interval is empty while `a ^ (s + 1)`, a real power
at a negative base, need not vanish. -/
theorem lintegral_ofReal_rpow_Ioo (hs : -1 < s) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (a ^ (s + 1) / (s + 1)) := by
  first
  | have hs1 : (0 : ℝ) < s + 1 := by linarith
    have hint : IntegrableOn (fun t : ℝ => t ^ s) (Ioo 0 a) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := a) hs
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha] at h
      exact h.mono_set Ioo_subset_Ioc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) a)] fun t : ℝ => t ^ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg ht.1.le s
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl hs), Real.zero_rpow hs1.ne',
      sub_zero]

/-- The lower integral of `t ^ s` over `(0, ∞)` diverges, for every exponent `s`: the power fails
to be integrable at the origin or at infinity, according as `s ≤ -1` or `-1 < s`. -/
theorem lintegral_ofReal_rpow_Ioi (s : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) = ∞ := by
  first
  | by_contra hne
    have hmeas : Measurable fun t : ℝ => t ^ s := measurable_id.pow measurable_const
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ => t ^ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (le_of_lt ht) s
    exact not_integrableOn_Ioi_rpow s
      ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 (lt_top_iff_ne_top.2 hne)⟩

/-- The tail integral `∫_{r / D}^∞ t ^ (-n - 1) dt = D ^ n r ^ (-n) / n` bounds the integral of
`t ^ (-n - 1)` over those `t ∈ (0, 1]` with `r ≤ t * D`. -/
theorem setLIntegral_Ioc_ite_rpow_le {n : ℕ} (hn : 0 < n) {r D : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioc (0 : ℝ) 1, (if r ≤ t * D then ENNReal.ofReal (t ^ (-(n : ℝ) - 1)) else 0) ≤
      ENNReal.ofReal (D ^ n / n) * ENNReal.ofReal (r ^ (-(n : ℝ))) := by
  first
  | rcases le_or_gt D 0 with hD | hD
    · have hzero : ∀ t ∈ Ioc (0 : ℝ) 1,
          (if r ≤ t * D then ENNReal.ofReal (t ^ (-(n : ℝ) - 1)) else 0) = 0 := fun t ht =>
        ite_eq_right (by nlinarith [ht.1])
      rw [setLIntegral_congr_fun measurableSet_Ioc hzero]
      simp
    have hc : 0 < r / D := div_pos hr hD
    have hn' : -(n : ℝ) - 1 < -1 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      linarith
    calc
      _ ≤ ∫⁻ t, (Ici (r / D)).indicator (fun t => ENNReal.ofReal (t ^ (-(n : ℝ) - 1))) t := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t => ?_)
        split_ifs with h
        · have hmem : t ∈ Ici (r / D) := mem_Ici.2 ((div_le_iff₀ hD).2 h)
          rw [indicator_of_mem hmem]
        · exact bot_le
      _ = ∫⁻ t in Ioi (r / D), ENNReal.ofReal (t ^ (-(n : ℝ) - 1)) := by
        rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici]
      _ = ENNReal.ofReal (∫ t in Ioi (r / D), t ^ (-(n : ℝ) - 1)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hn' hc)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (hc.trans ht).le _
      _ = ENNReal.ofReal (D ^ n / n) * ENNReal.ofReal (r ^ (-(n : ℝ))) := by
        rw [integral_Ioi_rpow_of_lt hn' hc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        have hexp : -(n : ℝ) - 1 + 1 = -(n : ℝ) := by ring
        rw [hexp, Real.div_rpow hr.le hD.le, Real.rpow_neg hD.le, Real.rpow_natCast]
        field_simp

/-- The bound of `setLIntegral_Ioc_ite_rpow_le`, multiplied by the length `r` of a segment and by
a weight `a`, gives the kernel `r ^ (1 - n)`. -/
theorem setLIntegral_Ioc_rpow_mul_ite_le {n : ℕ} (hn : 0 < n) (a : ℝ≥0∞) {r : ℝ}
    (hr : 0 ≤ r) (D : ℝ) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(n : ℝ) - 1)) *
        (a * if r ≤ t * D then ENNReal.ofReal r else 0) ≤
      ENNReal.ofReal (D ^ n / n) * (a * ENNReal.ofReal r ^ (1 - (n : ℝ))) := by
  first
  | have hL : ∀ t : ℝ, ENNReal.ofReal (t ^ (-(n : ℝ) - 1)) *
        (a * if r ≤ t * D then ENNReal.ofReal r else 0) = a * ENNReal.ofReal r *
          if r ≤ t * D then ENNReal.ofReal (t ^ (-(n : ℝ) - 1)) else 0 := by
      intro t
      split_ifs <;> ring
    simp_rw [hL]
    rw [lintegral_const_mul _ (Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      (by fun_prop) measurable_const)]
    rcases hr.eq_or_lt with rfl | hr
    · simp
    calc
      _ ≤ a * ENNReal.ofReal r *
          (ENNReal.ofReal (D ^ n / n) * ENNReal.ofReal (r ^ (-(n : ℝ)))) := by
        gcongr
        exact setLIntegral_Ioc_ite_rpow_le hn hr
      _ = _ := by
        have hexp : (1 : ℝ) - n = 1 + -(n : ℝ) := by ring
        rw [ENNReal.ofReal_rpow_of_pos hr, hexp, Real.rpow_add hr, Real.rpow_one,
          ENNReal.ofReal_mul hr.le]
        ring

/-- **A finite threshold on `c * t` cuts `(0, ∞)` down to a bounded interval.** For `0 < c` and
`a ≠ ∞`, the indicator of `{t | ENNReal.ofReal (c * t) < a}` agrees at every positive `t` with the
indicator of `(0, a.toReal / c)`, whatever the integrand. -/
private theorem indicator_ofReal_mul_lt_eq_indicator_Ioo {a : ℝ≥0∞} (ha : a ≠ ∞) {c : ℝ}
    (hc : 0 < c) (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    {t : ℝ | ENNReal.ofReal (c * t) < a}.indicator f t =
      (Ioo (0 : ℝ) (a.toReal / c)).indicator f t := by
  first
  | have ht' : (0 : ℝ) < t := ht
    have hiff : t ∈ {t : ℝ | ENNReal.ofReal (c * t) < a} ↔ t ∈ Ioo (0 : ℝ) (a.toReal / c) := by
      rw [Set.mem_ofPred, Set.mem_Ioo, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ha,
        lt_div_iff₀ hc, mul_comm c t]
      exact ⟨fun h => ⟨ht', h⟩, fun h => h.2⟩
    by_cases hmem : t ∈ Ioo (0 : ℝ) (a.toReal / c)
    · rw [Set.indicator_of_mem (hiff.2 hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem fun h => hmem (hiff.1 h), Set.indicator_of_notMem hmem]

/-- The lower integral of `t ^ s` over `(0, ∞)`, truncated at the height where `c * t` reaches a
threshold `a : ℝ≥0∞`: for `-1 < s` and `0 < c`,

`∫⁻ t in (0, ∞), [c * t < a] * t ^ s = c ^ (-(s + 1)) / (s + 1) * a ^ (s + 1)`.

For a finite `a` the cut-off makes this the integral over `(0, a / c)` evaluated by
`TauCeti.lintegral_ofReal_rpow_Ioo`; for `a = ∞` the cut-off is vacuous and both sides are `∞`, by
`TauCeti.lintegral_ofReal_rpow_Ioi`. This is the inner integral of the real interpolation method,
where `a` is the value of the function being interpolated at a point. -/
theorem lintegral_indicator_ofReal_rpow_Ioi (hs : -1 < s) {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal (c * t) < a}.indicator (fun t => ENNReal.ofReal (t ^ s)) t =
      ENNReal.ofReal (c ^ (-(s + 1)) / (s + 1)) * a ^ (s + 1) := by
  first
  | have hs1 : (0 : ℝ) < s + 1 := by linarith
    have hconst : (0 : ℝ) < c ^ (-(s + 1)) / (s + 1) := by positivity
    rcases eq_or_ne a ∞ with rfl | ha
    · -- The cut-off is vacuous and the integral diverges.
      have hmem : ∀ t : ℝ, t ∈ {t : ℝ | ENNReal.ofReal (c * t) < ∞} := fun t =>
        Set.mem_ofPred.2 ENNReal.ofReal_lt_top
      rw [setLIntegral_congr_fun measurableSet_Ioi
          (fun t _ => Set.indicator_of_mem (hmem t) _),
        lintegral_ofReal_rpow_Ioi, ENNReal.top_rpow_of_pos hs1,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hconst).ne']
    rcases eq_or_ne a 0 with rfl | ha0
    · -- The cut-off is empty and both sides vanish.
      simp [ENNReal.zero_rpow_of_pos hs1]
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (fun t ht => indicator_ofReal_mul_lt_eq_indicator_Ioo ha hc _ ht)]
    -- abbreviate only now: `set` folds `a.toReal`, which the cut-off lemma above spells out
    set b : ℝ := a.toReal
    have hb0 : 0 < b := ENNReal.toReal_pos ha0 ha
    have hab : a = ENNReal.ofReal b := (ENNReal.ofReal_toReal ha).symm
    -- The elementary real identity behind the constant `c ^ (-(s + 1))`.
    have hreal : (b / c) ^ (s + 1) / (s + 1) = c ^ (-(s + 1)) / (s + 1) * b ^ (s + 1) := by
      have hcp : c ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
      rw [Real.div_rpow hb0.le hc.le, Real.rpow_neg hc.le]
      field_simp
    rw [lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
      lintegral_ofReal_rpow_Ioo hs (by positivity), hab,
      ENNReal.ofReal_rpow_of_nonneg hb0.le hs1.le, ← ENNReal.ofReal_mul hconst.le, hreal]

/-- **A threshold already passed by `c * t` cuts `(0, ∞)` down to a half-line.** For `0 < c` and
`a ≠ ∞`, the indicator of `{t | a ≤ ENNReal.ofReal (c * t)}` agrees at every positive `t` with the
indicator of `[a.toReal / c, ∞)`, whatever the integrand. -/
private theorem indicator_le_ofReal_mul_eq_indicator_Ici {a : ℝ≥0∞} (ha : a ≠ ∞) {c : ℝ}
    (hc : 0 < c) (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    {t : ℝ | a ≤ ENNReal.ofReal (c * t)}.indicator f t =
      (Ici (a.toReal / c)).indicator f t := by
  first
  | have ht' : (0 : ℝ) < t := ht
    have hiff : t ∈ {t : ℝ | a ≤ ENNReal.ofReal (c * t)} ↔ t ∈ Ici (a.toReal / c) := by
      rw [Set.mem_ofPred, Set.mem_Ici,
        ENNReal.le_ofReal_iff_toReal_le ha (by positivity), div_le_iff₀ hc, mul_comm c t]
    by_cases hmem : t ∈ Ici (a.toReal / c)
    · rw [Set.indicator_of_mem (hiff.2 hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem fun h => hmem (hiff.1 h), Set.indicator_of_notMem hmem]

/-- The lower integral of `t ^ s` over `(0, ∞)`, restricted to the heights at which `c * t` has
already reached a threshold `a : ℝ≥0∞`: for `s < -1` and `0 < c`,

`∫⁻ t in (0, ∞), [a ≤ c * t] * t ^ s = c ^ (-(s + 1)) / (-(s + 1)) * a ^ (s + 1)`.

For a nonzero `a` this is the convergent tail integral over `[a / c, ∞)`; for `a = 0` the
restriction is vacuous and both sides are `∞`, by `TauCeti.lintegral_ofReal_rpow_Ioi`, while for
`a = ∞` the region is empty and both sides vanish. This is the inner integral that the real
interpolation method pairs with the part of a function *below* the height `c * t`, the exponent
range `s < -1` being the one in which the power is integrable at infinity; the complementary
region is `TauCeti.lintegral_indicator_ofReal_rpow_Ioi`. -/
theorem lintegral_indicator_le_ofReal_rpow_Ioi (hs : s < -1) {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | a ≤ ENNReal.ofReal (c * t)}.indicator (fun t => ENNReal.ofReal (t ^ s)) t =
      ENNReal.ofReal (c ^ (-(s + 1)) / (-(s + 1))) * a ^ (s + 1) := by
  first
  | have hs1 : s + 1 < 0 := by linarith
    have hs1' : (0 : ℝ) < -(s + 1) := by linarith
    have hconst : (0 : ℝ) < c ^ (-(s + 1)) / (-(s + 1)) := by positivity
    rcases eq_or_ne a ∞ with rfl | ha
    · -- No positive `t` reaches the threshold, and `∞ ^ (s + 1) = 0`.
      have hempty : ∀ t : ℝ, t ∉ {t : ℝ | (∞ : ℝ≥0∞) ≤ ENNReal.ofReal (c * t)} := fun t ht =>
        absurd (top_le_iff.1 ht) ENNReal.ofReal_ne_top
      rw [setLIntegral_congr_fun measurableSet_Ioi
        (fun t _ => Set.indicator_of_notMem (hempty t) _)]
      simp [ENNReal.top_rpow_of_neg hs1]
    rcases eq_or_ne a 0 with rfl | ha0
    · -- Every positive `t` reaches the threshold, and the integral diverges at the origin.
      have hall : ∀ t : ℝ, t ∈ {t : ℝ | (0 : ℝ≥0∞) ≤ ENNReal.ofReal (c * t)} := fun _ =>
        Set.mem_ofPred.2 zero_le
      rw [setLIntegral_congr_fun measurableSet_Ioi (fun t _ => Set.indicator_of_mem (hall t) _),
        lintegral_ofReal_rpow_Ioi, ENNReal.zero_rpow_of_neg hs1,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hconst).ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (fun t ht => indicator_le_ofReal_mul_eq_indicator_Ici ha hc _ ht)]
    -- abbreviate only now: `set` folds `a.toReal`, which the cut-off lemma above spells out
    set b : ℝ := a.toReal
    have hb0 : 0 < b := ENNReal.toReal_pos ha0 ha
    have hbc : 0 < b / c := by positivity
    have hab : a = ENNReal.ofReal b := (ENNReal.ofReal_toReal ha).symm
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (b / c))] fun t : ℝ => t ^ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hbc.trans ht).le s
    -- The elementary real identity behind the constant `c ^ (-(s + 1))`.
    have hreal : -(b / c) ^ (s + 1) / (s + 1) = c ^ (-(s + 1)) / (-(s + 1)) * b ^ (s + 1) := by
      have hcp : c ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
      rw [Real.div_rpow hb0.le hc.le, Real.rpow_neg hc.le]
      field_simp
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_self_of_subset_left (Set.Ici_subset_Ioi.2 hbc),
      ← setLIntegral_congr Ioi_ae_eq_Ici,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hs hbc) hnn,
      integral_Ioi_rpow_of_lt hs hbc, hreal, hab, ENNReal.ofReal_rpow_of_pos hb0,
      ← ENNReal.ofReal_mul hconst.le]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞} {p : ℝ}

/-- A function with a finite `L^p` norm is carried by a σ-finite part of the measure: the level
sets `{f ≥ 1 / (n + 1)}` have finite measure by Chebyshev's inequality applied to `f ^ p`, and they
exhaust `{f > 0}`. -/
theorem sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top (hf : AEMeasurable f μ)
    (hp : 0 < p) (htop : ∫⁻ x, f x ^ p ∂μ ≠ ∞) : SigmaFinite (μ.restrict {x | 0 < f x}) := by
  first
  | let g := hf.mk f
    have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
    have htopg : ∫⁻ x, g x ^ p ∂μ ≠ ∞ := by
      have heq : ∫⁻ x, f x ^ p ∂μ = ∫⁻ x, g x ^ p ∂μ :=
        lintegral_congr_ae (hfg.fun_comp fun z => z ^ p)
      rwa [← heq]
    have hsigma : SigmaFinite (μ.restrict {x | 0 < g x}) := by
      have hg : Measurable g := hf.measurable_mk
      have hsmeas : MeasurableSet {x | 0 < g x} := measurableSet_lt measurable_const hg
      have hlevel : ∀ n : ℕ, μ {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ g x} ≠ ∞ := by
        intro n
        have hne : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp)
        have hpos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
          ENNReal.inv_pos.2 (by simp [ENNReal.natCast_ne_top])
        have hεpos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ ^ p := ENNReal.rpow_pos hpos hne
        have hset : {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ g x} =
            {x | ((n : ℝ≥0∞) + 1)⁻¹ ^ p ≤ g x ^ p} :=
          Set.ext fun x => (ENNReal.rpow_le_rpow_iff hp).symm
        rw [hset]
        refine ne_top_of_le_ne_top (ENNReal.div_lt_top htopg hεpos.ne').ne
          (meas_ge_le_lintegral_div (hg.pow_const p).aemeasurable hεpos.ne'
            (ENNReal.rpow_ne_top_of_nonneg hp.le hne))
      refine ⟨⟨⟨fun n => {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ g x} ∪ {x | 0 < g x}ᶜ,
        fun _ => trivial, ?_, ?_⟩⟩⟩
      · intro n
        have hcompl : μ.restrict {x | 0 < g x} {x | 0 < g x}ᶜ = 0 := by
          rw [Measure.restrict_apply hsmeas.compl, Set.compl_inter_self, measure_empty]
        refine lt_of_le_of_lt (measure_union_le _ _) ?_
        rw [hcompl, add_zero]
        exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) (lt_top_iff_ne_top.2 (hlevel n))
      · refine Set.eq_univ_of_forall fun x => ?_
        rcases eq_or_ne (g x) 0 with hx | hx
        · exact Set.mem_iUnion.2 ⟨0, Set.mem_union_right _ (by simp [hx])⟩
        · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
          exact Set.mem_iUnion.2
            ⟨n, Set.mem_union_left _ ((ENNReal.inv_le_inv' le_self_add).trans hn.le)⟩
    have hpos : {x | 0 < f x} =ᵐ[μ] {x | 0 < g x} :=
      hfg.mono fun _ hx => by simp only [Set.mem_ofPred_eq]; rw [hx]
    rw [Measure.restrict_congr_set hpos]
    exact hsigma

variable {β : Type*} [MeasurableSpace β]

/-- **The layer cake formula** for an `ℝ≥0∞`-valued function: for `0 < p`,

`∫⁻ u ^ p ∂ν = p * ∫⁻ t in (0, ∞), ν {u > t} * t ^ (p - 1)`,

where the superlevel set is cut at the threshold `ENNReal.ofReal t`.

This is `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul` for a function that is allowed to
take the value `∞`; no finiteness hypothesis is needed, because both sides are `∞` as soon as
`{u = ∞}` has positive measure. -/
theorem lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (ν : Measure β) {u : β → ℝ≥0∞}
    (hu : AEMeasurable u ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ y, u y ^ p ∂ν = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1)) := by
  first
  | rcases eq_or_ne (ν {y | u y = ∞}) 0 with hnull | hnull
    · -- `u` is finite almost everywhere, so `ENNReal.toReal` transports Mathlib's formula.
      have hfin : ∀ᵐ y ∂ν, u y ≠ ∞ := by rw [ae_iff]; simpa using hnull
      have hg : AEMeasurable (fun y => (u y).toReal) ν := hu.ennreal_toReal
      have hnn : 0 ≤ᵐ[ν] fun y => (u y).toReal := .of_forall fun _ => ENNReal.toReal_nonneg
      have hL : ∫⁻ y, u y ^ p ∂ν = ∫⁻ y, ENNReal.ofReal ((u y).toReal ^ p) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfin] with y hy
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hy]
      rw [hL, lintegral_rpow_eq_lintegral_meas_lt_mul ν hnn hg hp]
      refine congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun t ht => congrArg₂ _ ?_ rfl)
      refine measure_congr ?_
      filter_upwards [hfin] with y hy
      exact propext (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hy).symm
    · -- `u = ∞` on a set of positive measure: both sides are `∞`.
      have hL : ∫⁻ y, u y ^ p ∂ν = ∞ := by
        have hlevel : {y | u y ^ p = ∞} = {y | u y = ∞} :=
          Set.ext fun y => ENNReal.rpow_eq_top_iff_of_pos hp
        refine lintegral_eq_top_of_measure_eq_top_ne_zero (hu.pow_const p) ?_
        rwa [hlevel]
      have hR : ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} *
          ENNReal.ofReal (t ^ (p - 1)) = ∞ := by
        have hsub : ∀ {t : ℝ}, {y | u y = ∞} ⊆ {y | ENNReal.ofReal t < u y} := by
          intro t y (hy : u y = ∞)
          rw [Set.mem_ofPred_eq, hy]
          exact ENNReal.ofReal_lt_top
        refine top_le_iff.1 ?_
        calc (∞ : ℝ≥0∞)
            = ν {y | u y = ∞} * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) := by
              rw [lintegral_ofReal_rpow_Ioi (p - 1), ENNReal.mul_top hnull]
          _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | u y = ∞} * ENNReal.ofReal (t ^ (p - 1)) :=
              (lintegral_const_mul _ ((measurable_id.pow measurable_const).ennreal_ofReal)).symm
          _ ≤ _ := lintegral_mono fun t => mul_le_mul_left (measure_mono hsub) _
      rw [hL, hR, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne']

end TauCeti
end -- closes the original EOF section from source line 82
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/SpecialFunctions/Pow/Integral.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/SpecialFunctions/Pow/Real.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Real powers

The inverse square root is the real power with exponent `-1/2`: `(√x)⁻¹ = x ^ (-2⁻¹)`. Like
Mathlib's `Real.sqrt_eq_rpow`, this holds for every real `x`. For `x < 0` both sides vanish: the
square root is `0`, and `x ^ y = exp (log x * y) * cos (y * π)` has the factor `cos (-π / 2) = 0`.
This is the form in which a kernel `1 / √d` is compared with the singular powers `|x - c| ^ (-1/2)`.
For `0 ≤ t`, its natural powers are `(√t)⁻¹ ^ n = t ^ (-n/2)`, the factor of a parabolic scaling.

Eventually along a filter on which `x` is positive, the power `x ^ q` is `exp (q * log x)`. This is
the form in which power weights `x ^ q` are compared with exponential tilting weights.

The square root of a natural power of a nonnegative real is the real power with half the exponent:
`√(x ^ n) = x ^ (n / 2)`. This is the form in which a determinant `det (c • G) = c ^ n det G` of
an `n × n` matrix contributes to a volume density `√(det G)`.

A real power of a nonnegative base can also be written as a power of its square:
`(x ^ 2) ^ (s / 2) = x ^ s`.

For `i < d`, comparing the `(d - i)`-th root `x ^ (1 / (d - i))` with `y` is comparing `x` with
the natural power `y ^ (d - i)`, the form in which spectral values of polynomials are bounded.

For `n ≠ 0`, the `n`-th power of `x ^ (1 - 1/n)` is `x ^ (n - 1)` for nonnegative `x`, the form in
which the volume factor `V ^ (1 - 1/n)` of an isoperimetric inequality is raised to the `n`-th
power.

A natural power `b ^ n` with `1 ≤ b` and `n ≤ δ r` is at most `(b ^ δ) ^ r`, which turns a degree
bound with a real factor `δ` into a bound by an `r`-th power.

A positive power `x ↦ x ^ a` maps the open unit interval onto itself, with inverse `y ↦ y ^ a⁻¹`.
This is the image needed when a change of variables `y = x ^ a` is performed on `(0, 1)`.

A real number whose natural powers grow at most polynomially, `r ^ n ≤ C * (1 + n) ^ s` for all
`n`, is at most `1`. This is how a spectral radius bound is read off from polynomially growing
norms, as for the monomials of a weighted Sobolev algebra.

A positive real raised to a finitely supported sum of exponents is the product of the powers:
`a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i`, the `finsum` form of `Real.rpow_sum_of_pos`.

An exponential upper bound on a nonnegative base passes to its nonnegative real powers: if
`0 ≤ A ≤ e^{-t}` and `0 ≤ c`, then `A ^ c ≤ e^{-c t}`. This is how a bound `|q| ≤ e^{-t}` on a
nome is turned into bounds on the fractional powers `|q| ^ c` in a product estimate.

## Main results

* `Real.inv_sqrt_eq_rpow`: `(√x)⁻¹ = x ^ (-2⁻¹)` for every real `x`.
* `Real.inv_sqrt_pow_eq_rpow`: `(√t)⁻¹ ^ n = t ^ (-n/2)` for `0 ≤ t`.
* `Real.rpow_eventuallyEq_exp_mul_log`: `x ^ q = exp (q * log x)` eventually along a filter on
  which `x` is eventually positive.
* `Real.sqrt_pow_eq_rpow`: `√(x ^ n) = x ^ (n / 2)` for `0 ≤ x`.
* `Real.sq_rpow_div_two`: `(x ^ 2) ^ (s / 2) = x ^ s` for `0 ≤ x`.
* `Real.rpow_one_div_natCast_sub_le_iff`: `x ^ (1 / (d - i)) ≤ y ↔ x ≤ y ^ (d - i)` for `i < d`
  and nonnegative `x`, `y`.
* `Real.rpow_one_sub_inv_natCast_pow`: `(x ^ (1 - 1/n)) ^ n = x ^ (n - 1)` for `0 ≤ x` and
  `n ≠ 0`.
* `Real.pow_le_rpow_pow_of_le_mul`: `b ^ n ≤ (b ^ δ) ^ r` when `1 ≤ b` and `n ≤ δ r`.
* `Real.image_rpow_Ioo_zero_one`: a positive power maps the open unit interval onto itself.
* `Real.le_one_of_forall_pow_le_mul_rpow`: `r ≤ 1` when `r ^ n ≤ C * (1 + n) ^ s` for all `n`.
* `Real.rpow_le_exp_neg_mul`: `A ^ c ≤ e^{-c t}` when `0 ≤ A ≤ e^{-t}` and `0 ≤ c`.
* `Function.HasFiniteSupport.hasFiniteMulSupport_fun_rpow`: real powers with finitely supported
  exponents have finite multiplicative support.
* `Real.rpow_finsum_of_pos`: `a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i` for `0 < a` and finitely supported
  `f`.
-/

public section

open Filter Topology

namespace Real

/-- The inverse square root is the real power with exponent `-1/2`: `(√x)⁻¹ = x ^ (-2⁻¹)`, for
every real `x`. -/
theorem inv_sqrt_eq_rpow (x : ℝ) : (√x)⁻¹ = x ^ (-2⁻¹ : ℝ) := by
  first
  | rcases le_or_gt 0 x with hx | hx
    · rw [sqrt_eq_rpow, rpow_neg hx, one_div]
    · rw [sqrt_eq_zero'.mpr hx.le, inv_zero, rpow_def_of_neg hx, neg_mul, cos_neg, inv_mul_eq_div,
        cos_pi_div_two, mul_zero]

/-- A natural power of the inverse square root is a real power: `(√t)⁻¹ ^ n = t ^ (-n/2)` for
`0 ≤ t`. This is the factor of a parabolic scaling `x ↦ (√t)⁻¹ • x` in dimension `n`. -/
theorem inv_sqrt_pow_eq_rpow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (√t)⁻¹ ^ n = t ^ (-(n : ℝ) / 2) := by
  first
  | rw [rpow_div_two_eq_sqrt _ ht, rpow_neg (sqrt_nonneg t), rpow_natCast, inv_pow]

/-- Along a filter on which `x` is eventually positive, `x ^ q` is eventually `exp (q * log x)`. -/
theorem rpow_eventuallyEq_exp_mul_log {l : Filter ℝ} (hpos : ∀ᶠ x in l, 0 < x) (q : ℝ) :
    (fun x => x ^ q) =ᶠ[l] fun x => exp (q * log x) :=
  hpos.mono fun _ hx => (rpow_def_of_pos hx q).trans (congrArg exp (mul_comm _ _))

/-- The square root of a natural power of a nonnegative real is the real power with half the
exponent: `√(x ^ n) = x ^ (n / 2)`. -/
theorem sqrt_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = x ^ ((n : ℝ) / 2) := by
  first
  | rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx, mul_one_div]

/-- For a nonnegative real number `a`, taking the real power `s / 2` of `a ^ 2` gives `a ^ s`. -/
@[simp]
theorem sq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ 2) ^ (s / 2) = a ^ s := by
  first
  | rw [rpow_div_two_eq_sqrt s (sq_nonneg a), sqrt_sq ha]

/-- For `i < d`, the `(d - i)`-th root of a nonnegative `x` is at most a nonnegative `y` exactly
when `x ≤ y ^ (d - i)`. -/
theorem rpow_one_div_natCast_sub_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {d i : ℕ}
    (h : i < d) : x ^ (1 / (d - i : ℝ)) ≤ y ↔ x ≤ y ^ (d - i) := by
  first
  | rw [← Nat.cast_sub h.le, one_div,
      rpow_inv_le_iff_of_pos hx hy (by exact_mod_cast Nat.sub_pos_of_lt h), rpow_natCast]

/-- For `n ≠ 0` and nonnegative `x`, the `n`-th power of `x ^ (1 - 1/n)` is `x ^ (n - 1)`. -/
theorem rpow_one_sub_inv_natCast_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ (1 - (n : ℝ)⁻¹)) ^ n = x ^ (n - 1) := by
  first
  | rw [← rpow_mul_natCast hx, sub_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul,
      ← Nat.cast_pred (Nat.pos_of_ne_zero hn), rpow_natCast]

/-- A natural power `b ^ n` with `1 ≤ b` and `n ≤ δ r` is at most `(b ^ δ) ^ r`. This converts a
degree bound `n ≤ δ r` with a real factor `δ` into a bound by an `r`-th power. -/
theorem pow_le_rpow_pow_of_le_mul {b δ : ℝ} (hb : 1 ≤ b) {n r : ℕ} (hn : (n : ℝ) ≤ δ * r) :
    b ^ n ≤ (b ^ δ) ^ r := by
  first
  | rw [← rpow_mul_natCast (by linarith), ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hb hn

/-- A positive power `x ↦ x ^ a` maps the open unit interval onto itself. -/
theorem image_rpow_Ioo_zero_one {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ x ^ a) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
  first
  | ext y
    refine ⟨?_, fun hy ↦ ⟨y ^ a⁻¹, ⟨rpow_pos_of_pos hy.1 _,
      rpow_lt_one hy.1.le hy.2 (inv_pos.mpr ha)⟩, rpow_inv_rpow hy.1.le ha.ne'⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨rpow_pos_of_pos hx.1 a, rpow_lt_one hx.1.le hx.2 ha⟩

/-- A real number whose natural powers grow at most polynomially is at most `1`: otherwise
`r ^ x = exp (log r * x)` with `log r > 0` outgrows every power of `1 + x`. -/
theorem le_one_of_forall_pow_le_mul_rpow {r C s : ℝ}
    (h : ∀ n : ℕ, r ^ n ≤ C * (1 + n) ^ s) : r ≤ 1 := by
  first
  | by_contra! h1
    have h0 : 0 < r := zero_lt_one.trans h1
    have hlim : Tendsto (fun n : ℕ ↦ C * r * ((1 + n) ^ s / r ^ (1 + (n : ℝ)))) atTop (𝓝 0) := by
      simpa [rpow_def_of_pos h0] using
        (((isLittleO_rpow_exp_pos_mul_atTop s (log_pos h1)).comp_tendsto
          (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
            ).const_mul (C * r)
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
    refine hn.not_ge ?_
    rw [rpow_add h0, rpow_one, rpow_natCast, mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    calc r * r ^ n ≤ r * (C * (1 + n) ^ s) := by gcongr; exact h n
      _ = C * r * (1 + n) ^ s := by ring

/-- If `0 ≤ A ≤ e^{-t}` and `0 ≤ c`, then `A ^ c ≤ e^{-c t}`. -/
theorem rpow_le_exp_neg_mul {A t c : ℝ} (hA : 0 ≤ A) (hAt : A ≤ exp (-t)) (hc : 0 ≤ c) :
    A ^ c ≤ exp (-(c * t)) := by
  first
  | refine (rpow_le_rpow hA hAt hc).trans_eq ?_
    rw [← exp_mul]
    ring_nf

end Real

/-- Real powers `g i ^ f i` with finitely supported exponents `f` have finite multiplicative
support. -/
theorem Function.HasFiniteSupport.hasFiniteMulSupport_fun_rpow {α : Type*} (g : α → ℝ)
    {f : α → ℝ} (hf : f.HasFiniteSupport) : (fun i ↦ g i ^ f i).HasFiniteMulSupport :=
  hf.subset fun i hi h ↦ hi (by simp [h])

/-- A positive real raised to a finitely supported sum is the product of the powers. -/
theorem Real.rpow_finsum_of_pos {α : Type*} {a : ℝ} (ha : 0 < a) {f : α → ℝ}
    (hf : f.HasFiniteSupport) : a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i := by
  first
  | rw [finsum_eq_sum f hf, finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset)
      fun i hi ↦ hf.mem_toFinset.mpr fun h ↦ hi (by simp [h]), Real.rpow_sum_of_pos ha]
end -- closes the original EOF section from source line 76
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/SpecialFunctions/Pow/Real.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/SpecialFunctions/Pow/NNReal.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Real powers in `ℝ≥0∞`

If `X ^ r ≤ C * X ^ (r - 1)` for a finite `X`, then `X ≤ C`: the factor `X ^ (r - 1)` cancels,
since it is neither `0` nor `∞` unless `X = 0`, in which case the conclusion is trivial. This is
the last step of every norming argument for `Lᵖ` norms, where `X` is a norm and `X ^ r` is its
pairing with the extremal function. In the same way, `m ≤ K * m ^ p` for a finite `m` and an
exponent `p < 1` gives `m ^ (1 - p) ≤ K`, which turns an estimate `μ(A) ≤ K μ(A) ^ (1/n)` into the
isoperimetric form `μ(A) ^ (1 - 1/n) ≤ K`.

For an exponent `p ∈ [0, 1]` the powers `x ^ p` and `x ^ (1 - p)` multiply back to `x`, with no
finiteness or positivity hypothesis on `x`. This is the case `s = t` of geometric interpolations
`t ^ p s ^ (1 - p)`, such as the distortion coefficient `τ_{K,N}^{(t)}(θ)` with `p = 1 / N`.
For distinct `x` and `y` such a weighted geometric mean `x ^ (1 - p) * y ^ p` still dominates
`min x y`, which compares the hypotheses of the Prékopa–Leindler inequality and of its version
for the minimum.

A nonpositive real power is antitone on `ℝ≥0∞`. Because `0 ^ z = ∞` for `z < 0`, no positivity
hypothesis is needed, unlike its `ℝ≥0` counterpart `NNReal.rpow_le_rpow_of_nonpos`; this is what
makes `ℝ≥0∞`-valued bounds on weakly singular integrands such as `|x - c| ^ (-1/2)` hold
everywhere, the pole included. In the same spirit, the inverse square root of a real `x` is at
most `‖x‖ₑ ^ (-1/2)`, with equality for `x > 0`. Two bounds on kernels `1 / √d` with `d` a
product of three linear factors follow: at infinity the kernel decays like `y ^ (-3/2)`, and near
three distinct poles the product of the factors `‖z - eᵢ‖ₑ ^ (-1/2)` is controlled by their sum,
since at most one of them can be large.

A real power `y ↦ y ^ d` on `ℝ≥0∞` is upper semicontinuous from the right uniformly on intervals:
for `ε ≠ 0`, every `y ∈ [x, z]` satisfies `y ^ d ≤ x ^ d + ε` once `z` is close enough to `x`.
For `d ≥ 0` this is monotonicity and continuity; for `d < 0` the power is antitone. Enlarging a
set slightly thus changes its `d`-dimensional diameter sum by little, as in Hausdorff measure
approximations by open covers.

For a base in `ℝ≥0` greater than one, power comparisons also express rational bounds and
closed intervals for a reciprocal radius parameter `α / r`.

## Main declarations

* `ENNReal.le_of_rpow_le_mul_rpow_sub_one`: `X ^ r ≤ C * X ^ (r - 1)` gives `X ≤ C` for a finite
  `X`.
* `ENNReal.rpow_one_sub_le_of_le_mul_rpow`: `m ≤ K * m ^ p` gives `m ^ (1 - p) ≤ K` for a finite
  `m` and `p < 1`.
* `ENNReal.rpow_mul_rpow_one_sub`: `x ^ p * x ^ (1 - p) = x` for `p ∈ [0, 1]`.
* `ENNReal.sq_rpow_one_half`: `(x ^ 2) ^ (1 / 2) = x`, with no hypothesis on `x`.
* `ENNReal.min_le_rpow_one_sub_mul_rpow`: `min x y ≤ x ^ (1 - p) * y ^ p` for `p ∈ [0, 1]`.
* `ENNReal.rpow_le_rpow_of_nonpos`: `x ≤ y` gives `y ^ z ≤ x ^ z` for `z ≤ 0`.
* `ENNReal.eventually_forall_mem_Icc_rpow_le_add`: `y ^ d ≤ x ^ d + ε` for `y ∈ [x, z]` and `z`
  near `x`.
* `ENNReal.exists_pos_forall_mem_Icc_rpow_le_add`: for `x < r`, a radius `η > 0` with
  `x + η ≤ r` and `y ^ d ≤ x ^ d + ε` for `y ∈ [x, x + η]`.
* `ENNReal.ofReal_inv_sqrt_le_enorm_rpow`: `ofReal (√x)⁻¹ ≤ ‖x‖ₑ ^ (-2⁻¹)` for every real `x`.
* `ENNReal.ofReal_inv_sqrt_le_of_pow_three_le`: `y³ ≤ 2 |d|` gives `1 / √d ≤ √2 y^(-3/2)`.
* `ENNReal.exists_enorm_sub_rpow_neg_half_mul_le`: for three distinct points `eᵢ`, the product of
  the `‖z - eᵢ‖ₑ ^ (-1/2)` is at most a constant times their sum.
* `NNReal.rpow_neg_mem_Icc_iff`: an interval of negative powers is equivalent to an interval
  for the reciprocal parameter `α / r`.
-/

public section

open scoped ENNReal NNReal Topology

namespace ENNReal

/-- If `X ^ r ≤ C * X ^ (r - 1)` for a finite `X`, then `X ≤ C`. -/
theorem le_of_rpow_le_mul_rpow_sub_one {X C : ℝ≥0∞} {r : ℝ} (hX : X ≠ ∞)
    (h : X ^ r ≤ C * X ^ (r - 1)) : X ≤ C := by
  first
  | rcases eq_or_ne X 0 with hX0 | hX0
    · simp [hX0]
    have hXr : X ^ r = X ^ (r - 1) * X := by
      conv_lhs => rw [show r = (r - 1) + 1 by ring]
      rw [rpow_add _ _ hX0 hX, rpow_one]
    have hpow0 : X ^ (r - 1) ≠ 0 := by simp [rpow_eq_zero_iff, hX0, hX]
    rw [hXr, mul_comm C] at h
    exact (ENNReal.mul_le_mul_iff_right hpow0 (rpow_ne_top_of_ne_zero hX0 hX)).1 h

/-- If `m ≤ K * m ^ p` for a finite `m` and an exponent `p < 1`, then `m ^ (1 - p) ≤ K`: the
factor `m ^ p` cancels. -/
theorem rpow_one_sub_le_of_le_mul_rpow {m K : ℝ≥0∞} {p : ℝ} (hp : p < 1) (hm : m ≠ ∞)
    (h : m ≤ K * m ^ p) : m ^ (1 - p) ≤ K := by
  first
  | rcases eq_or_ne m 0 with rfl | h0
    · rw [zero_rpow_of_pos (sub_pos.2 hp)]
      exact zero_le
    rwa [rpow_sub _ _ h0 hm, rpow_one, ENNReal.div_le_iff
      (rpow_pos (pos_iff_ne_zero.2 h0) hm).ne' (rpow_ne_top_of_ne_zero h0 hm)]

/-- For `p ∈ [0, 1]`, the powers `x ^ p` and `x ^ (1 - p)` multiply back to `x`. -/
theorem rpow_mul_rpow_one_sub (x : ℝ≥0∞) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    x ^ p * x ^ (1 - p) = x := by
  first
  | rw [← rpow_add_of_nonneg _ _ hp₀ (sub_nonneg.2 hp₁), add_sub_cancel, rpow_one]

/-- The square root of a square in `ℝ≥0∞`, written as a real power: `(x ^ 2) ^ (1 / 2) = x`. -/
theorem sq_rpow_one_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  first
  | rw [← rpow_two, ← rpow_mul]
    norm_num

/-- For `p ∈ [0, 1]`, the weighted geometric mean `x ^ (1 - p) * y ^ p` dominates `min x y`. -/
theorem min_le_rpow_one_sub_mul_rpow (x y : ℝ≥0∞) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    min x y ≤ x ^ (1 - p) * y ^ p :=
  calc min x y = min x y ^ (1 - p) * min x y ^ p := by
        first
        | rw [mul_comm, rpow_mul_rpow_one_sub _ hp₀ hp₁]
    _ ≤ x ^ (1 - p) * y ^ p := mul_le_mul' (rpow_le_rpow (min_le_left _ _) (sub_nonneg.2 hp₁))
        (rpow_le_rpow (min_le_right _ _) hp₀)

/-- A nonpositive real power is antitone on `ℝ≥0∞`: `x ≤ y` gives `y ^ z ≤ x ^ z` for `z ≤ 0`. -/
theorem rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  first
  | obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ z = -w := ⟨-z, neg_nonneg.mpr hz, (neg_neg z).symm⟩
    rw [rpow_neg, rpow_neg]
    exact ENNReal.inv_le_inv.mpr (rpow_le_rpow hxy hw)

/-- For `ε ≠ 0`, every `y ∈ [x, z]` satisfies `y ^ d ≤ x ^ d + ε` once `z` is close enough to
`x`. -/
theorem eventually_forall_mem_Icc_rpow_le_add (x : ℝ≥0∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) (d : ℝ) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ Set.Icc x z, y ^ d ≤ x ^ d + ε := by
  first
  | rcases le_or_gt 0 d with hd | hd
    · rcases eq_or_ne (x ^ d) ∞ with hx | hx
      · exact Filter.Eventually.of_forall fun _ _ _ ↦ by simp [hx]
      filter_upwards [(continuous_rpow_const.tendsto x).eventually_lt_const
        (ENNReal.lt_add_right hx hε)] with z hz y hy
      exact (rpow_le_rpow hy.2 hd).trans hz.le
    · exact Filter.Eventually.of_forall fun _ y hy ↦
        (rpow_le_rpow_of_nonpos hy.1 hd.le).trans le_self_add

/-- For `x < r` and `ε ≠ 0` there is `η > 0` with `x + η ≤ r` such that every `y ∈ [x, x + η]`
satisfies `y ^ d ≤ x ^ d + ε`. -/
theorem exists_pos_forall_mem_Icc_rpow_le_add {x r ε : ℝ≥0∞} (hxr : x < r) (hε : ε ≠ 0) (d : ℝ) :
    ∃ η : ℝ≥0, 0 < η ∧ x + η ≤ r ∧ ∀ y ∈ Set.Icc x (x + η), y ^ d ≤ x ^ d + ε := by
  first
  | have hg : Filter.Tendsto (fun η : ℝ≥0 ↦ x + η) (𝓝 0) (𝓝 x) := by
      have hc : Continuous fun η : ℝ≥0 ↦ x + η := continuous_const.add continuous_coe
      simpa using hc.tendsto 0
    obtain ⟨η, ⟨hηr, hηd⟩, hη0⟩ := (((hg.eventually_lt_const hxr).and
      (hg.eventually (eventually_forall_mem_Icc_rpow_le_add x hε d))).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ≥0))
    exact ⟨η, hη0, hηr.le, hηd⟩

/-- The inverse square root of a real `x` is at most `‖x‖ₑ ^ (-1/2)`, as a value in `ℝ≥0∞`. The two
agree for `x > 0`; for `x ≤ 0` the left side is `0`. -/
theorem ofReal_inv_sqrt_le_enorm_rpow (x : ℝ) : ENNReal.ofReal (√x)⁻¹ ≤ ‖x‖ₑ ^ (-2⁻¹ : ℝ) := by
  first
  | rcases le_or_gt x 0 with hx | hx
    · simp [Real.sqrt_eq_zero'.mpr hx]
    rw [Real.inv_sqrt_eq_rpow, ← ofReal_rpow_of_pos hx, Real.enorm_of_nonneg hx.le]

/-- If `y > 0` and `y³ ≤ 2 |d|`, then `1 / √d ≤ √2 y^(-3/2)`, as values in `ℝ≥0∞`. This is the
decay at infinity of a kernel `1 / √d(x)` for a cubic `d` with leading coefficient `4`, with
`y = 1 + |x|`. -/
theorem ofReal_inv_sqrt_le_of_pow_three_le {d y : ℝ} (hy : 0 < y) (h : y ^ 3 ≤ 2 * |d|) :
    ENNReal.ofReal (√d)⁻¹ ≤ ENNReal.ofReal √2 * ENNReal.ofReal (y ^ (-(3 / 2 : ℝ))) := by
  first
  | rcases le_or_gt d 0 with hd | hd
    · simp [Real.sqrt_eq_zero'.mpr hd]
    rw [abs_of_pos hd] at h
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy3 : 0 < y ^ 3 / 2 := by positivity
    calc (√d)⁻¹ ≤ (√(y ^ 3 / 2))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr hy3) (Real.sqrt_le_sqrt (by linarith))
      _ = √2 * (y ^ 3) ^ (-2⁻¹ : ℝ) := by
          rw [Real.sqrt_div' _ zero_le_two, inv_div, div_eq_mul_inv, Real.inv_sqrt_eq_rpow]
      _ = √2 * y ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast_mul hy.le]; norm_num

/-- For three distinct points `e₁, e₂, e₃` of a normed additive group, at most one of the factors
`‖z - eᵢ‖ₑ ^ (-1/2)` is large: the product of the three is at most a constant times their sum. -/
theorem exists_enorm_sub_rpow_neg_half_mul_le {E : Type*} [NormedAddGroup E] {e₁ e₂ e₃ : E}
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ z : E,
      ‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ) * ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ) * ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ) ≤
        K * (‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ) + ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ) + ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ)) := by
  first
  | set δ := min (min ‖e₁ - e₂‖ ‖e₁ - e₃‖) ‖e₂ - e₃‖
    have hδ : 0 < δ := lt_min (lt_min (norm_sub_pos_iff.mpr h₁₂) (norm_sub_pos_iff.mpr h₁₃))
      (norm_sub_pos_iff.mpr h₂₃)
    set k := ENNReal.ofReal (δ / 2) ^ (-2⁻¹ : ℝ)
    have hk : k ≠ ∞ := by simp [k, ENNReal.rpow_eq_top_iff, hδ]
    -- a point at distance at least `δ / 2` contributes a factor at most `k`
    have far {z e : E} (h : δ / 2 ≤ ‖z - e‖) : ‖z - e‖ₑ ^ (-2⁻¹ : ℝ) ≤ k :=
      ENNReal.rpow_le_rpow_of_nonpos (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h)
        (by norm_num)
    -- no point is within `δ / 2` of two of the `eᵢ`
    have near {z a b : E} (hab : δ ≤ ‖a - b‖) : δ / 2 ≤ ‖z - a‖ ∨ δ / 2 ≤ ‖z - b‖ := by
      by_contra! h
      have := norm_sub_le_norm_sub_add_norm_sub a z b
      rw [norm_sub_rev a z] at this
      linarith
    refine ⟨k * k, ENNReal.mul_ne_top hk hk, fun z ↦ ?_⟩
    set h₁ := ‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ)
    set h₂ := ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ)
    set h₃ := ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ)
    have hδ₁₂ : δ ≤ ‖e₁ - e₂‖ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₁₃ : δ ≤ ‖e₁ - e₃‖ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ₂₃ : δ ≤ ‖e₂ - e₃‖ := min_le_right _ _
    by_cases f₁ : δ / 2 ≤ ‖z - e₁‖
    · by_cases f₂ : δ / 2 ≤ ‖z - e₂‖
      · calc h₁ * h₂ * h₃ ≤ k * k * h₃ := by gcongr <;> exact far ‹_›
          _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_add_self
      · have f₃ := (near hδ₂₃).resolve_left f₂
        calc h₁ * h₂ * h₃ ≤ k * h₂ * k := by gcongr <;> exact far ‹_›
          _ = k * k * h₂ := by ring
          _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_add_self.trans le_self_add
    · have f₂ := (near hδ₁₂).resolve_left f₁
      have f₃ := (near hδ₁₃).resolve_left f₁
      calc h₁ * h₂ * h₃ ≤ h₁ * k * k := by gcongr <;> exact far ‹_›
        _ = k * k * h₁ := by ring
        _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_self_add.trans le_self_add

end ENNReal

namespace NNReal

/-- For a base greater than one, real powers are ordered exactly by their exponents. -/
theorem rpow_le_rpow_iff_of_one_lt {b : ℝ≥0} (hb : 1 < b) {x y : ℝ} :
    b ^ x ≤ b ^ y ↔ x ≤ y := by
  first
  | constructor
    · contrapose!
      exact rpow_lt_rpow_of_exponent_lt hb
    · exact rpow_le_rpow_of_exponent_le hb.le

/-- **Reciprocal radius interval dictionary.** For a base `c > 1`, the interval
`c ^ (-α/a) ≤ c ^ (-r) ≤ c ^ (-α/b)` is equivalent to `a ≤ α / r ≤ b` when
`r`, `a`, and `b` are positive. -/
theorem rpow_neg_mem_Icc_iff {c : ℝ≥0} (hc : 1 < c) (α r a b : ℝ)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    c ^ (-r) ∈ Set.Icc (c ^ (-α / a)) (c ^ (-α / b)) ↔
      α / r ∈ Set.Icc a b := by
  first
  | simp only [Set.mem_Icc]
    rw [rpow_le_rpow_iff_of_one_lt hc, rpow_le_rpow_iff_of_one_lt hc]
    constructor
    · rintro ⟨h₁, h₂⟩
      constructor
      · apply (le_div_iff₀ hr).2
        have := (div_le_iff₀ ha).1 h₁
        nlinarith
      · apply (div_le_iff₀ hr).2
        have := (le_div_iff₀ hb).1 h₂
        nlinarith
    · rintro ⟨h₁, h₂⟩
      constructor
      · have := (le_div_iff₀ hr).1 h₁
        exact (div_le_iff₀ ha).2 (by nlinarith)
      · have := (div_le_iff₀ hr).1 h₂
        exact (le_div_iff₀ hb).2 (by nlinarith)

/-- A rational lower bound on the ratio `α / r`, expressed as a comparison of powers.

For `r > 0`, the inequality `(b ^ (-α)) ^ q.den ≤ (b ^ (-r)) ^ q.num` is equivalent to
`q ≤ α / r`; the base is arbitrary above one. -/
theorem rpow_num_den_le_iff {b : ℝ≥0} (hb : 1 < b) (r : ℝ) (hr : 0 < r)
    (α : ℝ) (q : ℚ≥0) :
    (b ^ (-α)) ^ q.den ≤ (b ^ (-r)) ^ q.num ↔ (q : ℝ) ≤ α / r := by
  first
  | rw [← rpow_mul_natCast, ← rpow_mul_natCast, rpow_le_rpow_iff_of_one_lt hb,
      NNRat.cast_def, div_le_div_iff₀ (by exact_mod_cast q.den_pos) hr]
    constructor <;> intro h <;> nlinarith

/-- A rational upper bound on the ratio `α / r`, expressed as a comparison of powers.

For `r > 0`, the inequality `(b ^ (-r)) ^ q.num ≤ (b ^ (-α)) ^ q.den` is equivalent to
`α / r ≤ q`; the base is arbitrary above one. -/
theorem rpow_den_num_le_iff {b : ℝ≥0} (hb : 1 < b) (r : ℝ) (hr : 0 < r)
    (α : ℝ) (q : ℚ≥0) :
    (b ^ (-r)) ^ q.num ≤ (b ^ (-α)) ^ q.den ↔ α / r ≤ (q : ℝ) := by
  first
  | rw [← rpow_mul_natCast, ← rpow_mul_natCast, rpow_le_rpow_iff_of_one_lt hb,
      NNRat.cast_def, div_le_div_iff₀ hr (by exact_mod_cast q.den_pos)]
    constructor <;> intro h <;> nlinarith

end NNReal
end -- closes the original EOF section from source line 69
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/SpecialFunctions/Pow/NNReal.lean -/

/- BEGIN SOURCE: TauCeti/MeasureTheory/Measure/Lebesgue/BrunnMinkowski/Real.lean -/
section
/-
Copyright (c) 2026 Weiyi Wang, Jonathan Ho, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang, Jonathan Ho, The Tau Ceti contributors
-/


/-!
# One-dimensional Brunn–Minkowski inequality

For two nonempty Lebesgue-measurable subsets of the real line, the outer volume of their
Minkowski sum is at least the sum of their volumes. No measurability of the Minkowski sum
is required, and the inequality includes zero and infinite volumes. Nonemptiness is essential:
adding the empty set to a positive-volume set gives the empty set.

The compact-set and Borel-set arguments are adapted from Weiyi Wang and Jonathan Ho's
[Mathlib PR #44802](https://github.com/leanprover-community/mathlib4/pull/44802), originating
in [Jonathan Ho's isoperimetric formalization](https://github.com/hojonathanho/isoperimetric).
The proof translates the compact sets so that their extreme points meet at zero; the two
translates have null intersection and their union lies in their Minkowski sum. Inner
regularity then gives the Borel-set inequality. Measurable subsets with the same volume
extend it to Lebesgue-measurable sets. The weighted form uses Mathlib's `Measure.addHaar_smul`.

This is the one-dimensional set inequality used in the Prékopa–Leindler argument.

## References

* Terence Tao, [The Brunn–Minkowski inequality for nilpotent groups]
  (https://terrytao.wordpress.com/2011/09/16/the-brunn-minkowski-inequality-for-nilpotent-groups/),
  for the one-dimensional set argument and its role in the functional inequality.
-/

public section

open Set MeasureTheory
open scoped Pointwise ENNReal

namespace TauCeti.Real

/-- One-dimensional **Brunn–Minkowski theorem** for compact sets. -/
theorem volume_add_volume_le_of_isCompact {A B : Set ℝ} (hAn : A.Nonempty) (hAc : IsCompact A)
    (hBn : B.Nonempty) (hBc : IsCompact B) : volume A + volume B ≤ volume (A + B) :=
  calc
    _ = volume (A + {-sSup A}) + volume (B + {-sInf B}) := by simp
    _ = volume ((A + {-sSup A}) ∪ (B + {-sInf B})) +
        volume ((A + {-sSup A}) ∩ (B + {-sInf B})) := by
      first
      | rw [measure_union_add_inter _ (hBc.add isCompact_singleton).measurableSet]
    _ ≤ volume ((A + {-sSup A}) ∪ (B + {-sInf B})) := by
      first
      | suffices (A + {-sSup A}) ∩ (B + {-sInf B}) ⊆ {0} by
          grw [this]
          simp
        refine fun x ⟨hA, hB⟩ ↦ le_antisymm ?_ ?_
        · exact nonpos_of_add_le_left <| le_csSup hAc.bddAbove <| by simpa using hA
        · exact nonneg_of_le_add_left <| csInf_le hBc.bddBelow <| by simpa using hB
    _ ≤ volume ((A + {-sSup A}) + (B + {-sInf B})) := by
      first
      | refine measure_mono <| Set.union_subset_iff.mpr ⟨?_, ?_⟩
        · exact Set.subset_add_left _ (by simpa using hBc.sInf_mem hBn)
        · exact Set.subset_add_right _ (by simpa using hAc.sSup_mem hAn)
    _ = _ := by
      first
      | rw [add_add_add_comm]
        simp

/-- One-dimensional **Brunn–Minkowski theorem** for Borel sets, with outer volume on the
right. The sum need not be Borel, and the input sets may have infinite volume. -/
theorem volume_add_volume_le {A B : Set ℝ} (hAn : A.Nonempty) (hAm : MeasurableSet A)
    (hBn : B.Nonempty) (hBm : MeasurableSet B) : volume A + volume B ≤ volume (A + B) := by
  first
  | obtain ⟨a, ha⟩ := hAn
    obtain ⟨b, hb⟩ := hBn
    by_cases hA : volume A = ∞
    · trans volume (A + {b})
      · simp [hA]
      · gcongr
        simpa using hb
    by_cases hB : volume B = ∞
    · trans volume ({a} + B)
      · simp [hB]
      · gcongr
        simpa using ha
    calc
      _ = (⨆ (K) (_ : K ⊆ A) (_ : IsCompact K), volume K) +
          (⨆ (K) (_ : K ⊆ B) (_ : IsCompact K), volume K) := by
        rw [hAm.measure_eq_iSup_isCompact_of_ne_top hA, hBm.measure_eq_iSup_isCompact_of_ne_top hB]
      _ ≤ ⨆ (K) (_ : K ⊆ A) (_ : IsCompact K) (L) (_ : L ⊆ B) (_ : IsCompact L),
          volume K + volume L := by
        simp_rw [iSup_and']
        refine ENNReal.biSup_add_biSup_le' ⟨∅, by simp⟩ ⟨∅, by simp⟩ fun K hK L hL ↦ ?_
        aesop (add safe [le_iSup_of_le])
      _ ≤ _ := by
        refine iSup₂_le fun K hKA ↦ iSup₂_le fun hK L ↦ iSup₂_le fun hLB hL ↦ ?_
        trans volume (K ∪ {a}) + volume (L ∪ {b})
        · gcongr <;> simp
        grw [volume_add_volume_le_of_isCompact (by simp) (hK.union isCompact_singleton)
          (by simp) (hL.union isCompact_singleton), Set.union_subset hKA (by simpa using ha),
          Set.union_subset hLB (by simpa using hb)]

/-- One-dimensional **Brunn–Minkowski theorem** for Lebesgue-measurable sets, with outer
volume on the right. No finiteness or measurability of the sum is assumed. -/
theorem volume_add_volume_le_of_nullMeasurableSet {A B : Set ℝ} (hAn : A.Nonempty)
    (hAm : NullMeasurableSet A volume) (hBn : B.Nonempty)
    (hBm : NullMeasurableSet B volume) : volume A + volume B ≤ volume (A + B) := by
  first
  | obtain ⟨a, ha⟩ := hAn
    obtain ⟨b, hb⟩ := hBn
    obtain ⟨K, hKA, hKm, hK⟩ := hAm.exists_measurable_subset_ae_eq
    obtain ⟨L, hLB, hLm, hL⟩ := hBm.exists_measurable_subset_ae_eq
    -- Adjoin points to retain nonemptiness even when a measurable representative is empty.
    have hKvol : volume (K ∪ {a}) = volume A := by
      simpa using measure_congr (hK.union (ae_eq_empty.2 (measure_singleton a)))
    have hLvol : volume (L ∪ {b}) = volume B := by
      simpa using measure_congr (hL.union (ae_eq_empty.2 (measure_singleton b)))
    rw [← hKvol, ← hLvol]
    exact (volume_add_volume_le (by simp) (hKm.union (measurableSet_singleton a))
      (by simp) (hLm.union (measurableSet_singleton b))).trans
      (measure_mono (add_subset_add (union_subset hKA (by simpa using ha))
        (union_subset hLB (by simpa using hb))))

/-- Weighted one-dimensional **Brunn–Minkowski theorem** for Lebesgue-measurable sets.
The coefficients may vanish; extended multiplication uses `0 * ∞ = 0`. Taking
`c = 1 - θ` and `d = θ` gives the convex-combination form for every `θ ∈ [0,1]`. -/
theorem mul_volume_add_mul_volume_le {A B : Set ℝ} (hAn : A.Nonempty)
    (hAm : NullMeasurableSet A volume) (hBn : B.Nonempty)
    (hBm : NullMeasurableSet B volume) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ENNReal.ofReal c * volume A + ENNReal.ofReal d * volume B ≤
      volume (c • A + d • B) := by
  first
  | have h := volume_add_volume_le_of_nullMeasurableSet hAn.smul_set
      (Measure.NullMeasurableSet.const_smul hAm c) hBn.smul_set
      (Measure.NullMeasurableSet.const_smul hBm d)
    simpa [Measure.addHaar_smul, abs_of_nonneg hc, abs_of_nonneg hd] using h

/-- Real-valued one-dimensional Brunn–Minkowski inequality. Finiteness of the outer
volume of the sum implies finiteness of both input volumes. -/
theorem volume_real_add_volume_real_le {A B : Set ℝ} (hAn : A.Nonempty)
    (hAm : NullMeasurableSet A volume) (hBn : B.Nonempty)
    (hBm : NullMeasurableSet B volume) (hfin : volume (A + B) ≠ ∞) :
    volume.real A + volume.real B ≤ volume.real (A + B) := by
  first
  | have h := volume_add_volume_le_of_nullMeasurableSet hAn hAm hBn hBm
    have hA : volume A ≠ ∞ := ne_top_of_le_ne_top hfin ((le_self_add).trans h)
    have hB : volume B ≠ ∞ := ne_top_of_le_ne_top hfin ((le_add_self).trans h)
    simpa [measureReal_def, ENNReal.toReal_add hA hB] using ENNReal.toReal_mono hfin h

/-- Real-valued weighted one-dimensional Brunn–Minkowski inequality. The outer volume
of the weighted sum must be finite; a zero coefficient still permits an infinite input volume. -/
theorem mul_volume_real_add_mul_volume_real_le {A B : Set ℝ} (hAn : A.Nonempty)
    (hAm : NullMeasurableSet A volume) (hBn : B.Nonempty)
    (hBm : NullMeasurableSet B volume) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hfin : volume (c • A + d • B) ≠ ∞) :
    c * volume.real A + d * volume.real B ≤ volume.real (c • A + d • B) := by
  first
  | have h := mul_volume_add_mul_volume_le hAn hAm hBn hBm hc hd
    have hA : ENNReal.ofReal c * volume A ≠ ∞ :=
      ne_top_of_le_ne_top hfin (le_self_add.trans h)
    have hB : ENNReal.ofReal d * volume B ≠ ∞ :=
      ne_top_of_le_ne_top hfin (le_add_self.trans h)
    simpa [measureReal_def, ENNReal.toReal_add hA hB, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd] using ENNReal.toReal_mono hfin h

end TauCeti.Real
end -- closes the original EOF section from source line 35
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/MeasureTheory/Measure/Lebesgue/BrunnMinkowski/Real.lean -/

/- BEGIN SOURCE: TauCeti/MeasureTheory/Integral/PrekopaLeindler.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

-- Proof-only: weighted AM-GM, the minimum below a geometric mean, the layer-cake formula in
-- `ℝ≥0∞` and one-dimensional Brunn–Minkowski.

/-!
# The Prékopa–Leindler inequality

For a measure on a real module, `Measure.HasPrekopaLeindler θ` records the weighted
Prékopa–Leindler inequality for measurable `ℝ≥0∞`-valued functions.  Its pointwise hypothesis
is imposed on the chosen measurable representatives, rather than only almost everywhere, so it is
stable under taking sections.

The property tensorizes: if two measures have the Prékopa–Leindler property at the same
weight, then their product measure has it as well.  Tonelli's theorem first applies the inequality
in the second variable and then applies it to the resulting marginal integrals in the first
variable, so only the second factor needs to be s-finite.  Iterating over the coordinates, a
finite product of σ-finite measures with the property has it as well.

The property is also transported by measure-preserving maps which preserve the weighted affine
combination.  This makes tensorization usable after changing linear coordinates or projecting to a
marginal.

Lebesgue measure on `ℝ` has the property for every weight `0 ≤ θ ≤ 1`; the endpoints are
monotonicity of the integral.  The interior case rests on a version of the inequality for the
minimum: if `f` and `g` have the same supremum and `min (f x) (g y) ≤ h (c * x + d * y)`, then
each superlevel set of `h` contains the weighted Minkowski sum of those of `f` and `g`, which are
nonempty below the common supremum, so one-dimensional Brunn–Minkowski and the layer-cake formula
give `c ∫ f + d ∫ g ≤ ∫ h`.  Normalizing the suprema of bounded `f` and `g` to one and applying
the weighted AM-GM inequality gives Prékopa–Leindler, and truncation removes the boundedness.
Tensorization then gives the inequality for Lebesgue measure on `ι → ℝ`, and linear isometries
transport it to every finite-dimensional real inner product space.

Applied once in the second variable, the inequality says that a marginal
`x ↦ ∫⁻ y, f (x, y) ∂ν` of a log-concave function `f` is log-concave. For the indicator of a
convex set this is Brunn's principle in log-concave form: the measures of the parallel slices of
a convex set form a log-concave function, so for a symmetric convex set the central slice is the
largest. This is the form in which Vaaler's cube-slicing theorem uses the inequality.

## Main results

* `MeasureTheory.Measure.HasPrekopaLeindler`: the measurable extended-integral inequality.
* `MeasureTheory.Measure.HasPrekopaLeindler.prod`: tensorization over product measures.
* `MeasureTheory.Measure.HasPrekopaLeindler.pi`: tensorization over finite products.
* `MeasureTheory.Measure.HasPrekopaLeindler.map`: transport by a measure-preserving affine map.
* `MeasureTheory.Measure.HasPrekopaLeindler.withDensity`,
  `MeasureTheory.Measure.HasPrekopaLeindler.restrict`: log-concave densities and restriction to
  convex sets preserve the property.
* `TauCeti.Real.mul_lintegral_add_mul_lintegral_le`: the inequality for the minimum on `ℝ`.
* `TauCeti.Real.hasPrekopaLeindler_volume`: the **Prékopa–Leindler inequality** on `ℝ`.
* `TauCeti.hasPrekopaLeindler_volume_pi`, `TauCeti.hasPrekopaLeindler_volume`: the inequality on
  `ι → ℝ` and on finite-dimensional real inner product spaces.
* `TauCeti.LogConcave.lintegral_prod_right`, `TauCeti.LogConcave.setLIntegral_prod_right`:
  marginals of log-concave functions are log-concave.
* `Convex.logConcave_measure_preimage_prodMk`: the slice measures of a convex set are
  log-concave.
* `Convex.measure_preimage_prodMk_le_measure_preimage_prodMk_zero`: the central slice of a
  symmetric convex set is the largest.

## References

* A. Prékopa, *Logarithmic concave measures with application to stochastic programming*, Acta
  Scientiarum Mathematicarum **32** (1971), 301–316.
* L. Leindler, *On a certain converse of Hölder's inequality II*, Acta Scientiarum Mathematicarum
  **33** (1972), 217–223.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS, 2001, Section 4.3.
* R. J. Gardner, *The Brunn–Minkowski inequality*, Bull. Amer. Math. Soc. **39** (2002),
  355–405, for the one-dimensional level-set argument.
* Terence Tao, [The Brunn–Minkowski inequality for nilpotent groups]
  (https://terrytao.wordpress.com/2011/09/16/the-brunn-minkowski-inequality-for-nilpotent-groups/).
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Lemma C.3.4, for marginals of log-concave functions. The statements and proofs of the marginal
  results are adapted from the Apache-2.0 formalization in `rwst/Subspace-Theorems` (files
  `ArithmeticHeights/LogConcave.lean` and `ArithmeticHeights/CubeSlicing.lean`), by Ralf Stephan.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
  [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- A measure has the **Prékopa–Leindler property** at weight `θ` if every three measurable
nonnegative extended-valued functions satisfying the pointwise weighted geometric-mean bound also
satisfy the corresponding bound on their integrals.

The pointwise bound is deliberately imposed on the supplied measurable representatives.  This is
the form which tensorizes without choosing new representatives on individual sections. -/
def HasPrekopaLeindler (mu : Measure E) (theta : ℝ) : Prop :=
  ∀ {f g h : E → ENNReal}, Measurable f → Measurable g → Measurable h →
    (∀ x y, (f x).rpow (1 - theta) * (g y).rpow theta ≤
      h ((1 - theta) • x + theta • y)) →
    (∫⁻ x, f x ∂mu).rpow (1 - theta) * (∫⁻ x, g x ∂mu).rpow theta ≤
      ∫⁻ x, h x ∂mu

/-- The Prékopa–Leindler property unfolded into its measurable-function formulation. -/
theorem hasPrekopaLeindler_def (mu : Measure E) (theta : ℝ) :
    mu.HasPrekopaLeindler theta ↔
      ∀ {f g h : E → ENNReal}, Measurable f → Measurable g → Measurable h →
        (∀ x y, (f x).rpow (1 - theta) * (g y).rpow theta ≤
          h ((1 - theta) • x + theta • y)) →
        (∫⁻ x, f x ∂mu).rpow (1 - theta) * (∫⁻ x, g x ∂mu).rpow theta ≤
          ∫⁻ x, h x ∂mu :=
  Iff.rfl

/-- A Dirac mass has the Prékopa–Leindler property at every weight. -/
theorem hasPrekopaLeindler_dirac (a : E) (theta : ℝ) :
    (Measure.dirac a).HasPrekopaLeindler theta := by
  first
  | intro f g h hf hg hh hfg
    rw [lintegral_dirac' _ hf, lintegral_dirac' _ hg, lintegral_dirac' _ hh]
    simpa only [← add_smul, sub_add_cancel, one_smul] using hfg a a

/-- Transport the Prékopa–Leindler property through a measure-preserving map
which preserves the weighted affine combination. -/
theorem HasPrekopaLeindler.map {mu : Measure E} {nu : Measure F} {theta : ℝ}
    (hmu : mu.HasPrekopaLeindler theta) (e : E → F) (he : MeasurePreserving e mu nu)
    (haffine : ∀ x y, e ((1 - theta) • x + theta • y) =
      (1 - theta) • e x + theta • e y) :
    nu.HasPrekopaLeindler theta := by
  first
  | intro f g h hf hg hh hfg
    have hbound := hmu (hf.comp he.measurable) (hg.comp he.measurable) (hh.comp he.measurable)
      fun x y => by simpa only [Function.comp_apply, haffine] using hfg (e x) (e y)
    simpa only [Function.comp_apply, he.lintegral_comp hf, he.lintegral_comp hg,
      he.lintegral_comp hh] using hbound

/-- **Tensorization of Prékopa–Leindler.** If `mu` and `nu` satisfy the inequality at the same
weight, then so does their product measure. -/
theorem HasPrekopaLeindler.prod {mu : Measure E} {nu : Measure F} [SFinite nu]
    {theta : ℝ} (hmu : mu.HasPrekopaLeindler theta) (hnu : nu.HasPrekopaLeindler theta) :
    (mu.prod nu).HasPrekopaLeindler theta := by
  first
  | intro f g h hf hg hh hfg
    let fMarginal : E → ENNReal := fun x => ∫⁻ y, f (x, y) ∂nu
    let gMarginal : E → ENNReal := fun x => ∫⁻ y, g (x, y) ∂nu
    let hMarginal : E → ENNReal := fun x => ∫⁻ y, h (x, y) ∂nu
    have hfMarginal : Measurable fMarginal := hf.lintegral_prod_right'
    have hgMarginal : Measurable gMarginal := hg.lintegral_prod_right'
    have hhMarginal : Measurable hMarginal := hh.lintegral_prod_right'
    have hmarginal (x y : E) :
        (fMarginal x).rpow (1 - theta) * (gMarginal y).rpow theta ≤
          hMarginal ((1 - theta) • x + theta • y) := by
      apply hnu (hf.comp (measurable_const.prodMk measurable_id))
        (hg.comp (measurable_const.prodMk measurable_id))
        (hh.comp (measurable_const.prodMk measurable_id))
      intro a b
      simpa only [Function.comp_apply, id_eq, Prod.smul_mk, Prod.add_def] using hfg (x, a) (y, b)
    have hresult := hmu hfMarginal hgMarginal hhMarginal hmarginal
    rw [lintegral_prod f hf.aemeasurable, lintegral_prod g hg.aemeasurable,
      lintegral_prod h hh.aemeasurable]
    exact hresult

/-- Pull the Prékopa–Leindler property back along a measure-preserving measurable equivalence
whose forward map preserves the weighted affine combination. -/
theorem HasPrekopaLeindler.of_measurePreserving {mu : Measure E} {nu : Measure F} {theta : ℝ}
    (hnu : nu.HasPrekopaLeindler theta) (e : E ≃ᵐ F) (he : MeasurePreserving e mu nu)
    (haffine : ∀ x y, e ((1 - theta) • x + theta • y) = (1 - theta) • e x + theta • e y) :
    mu.HasPrekopaLeindler theta :=
  hnu.map e.symm he.symm fun x y ↦ e.injective <| by
    simp only [haffine, MeasurableEquiv.apply_symm_apply]

/-- **Tensorization of Prékopa–Leindler over finite products.** If σ-finite measures `μ i`
on finitely many real modules all satisfy the inequality at the same weight, then so does their
product measure. -/
theorem HasPrekopaLeindler.pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, AddCommMonoid (α i)] [∀ i, Module ℝ (α i)]
    {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] {theta : ℝ}
    (h : ∀ i, (μ i).HasPrekopaLeindler theta) :
    (Measure.pi μ).HasPrekopaLeindler theta := by
  first
    -- First treat the index types `Fin n`, splitting off the zeroth coordinate inductively.
  | have hfin : ∀ (n : ℕ) (α : Fin n → Type _) [∀ i, MeasurableSpace (α i)]
        [∀ i, AddCommMonoid (α i)] [∀ i, Module ℝ (α i)] (μ : ∀ i, Measure (α i))
        [∀ i, SigmaFinite (μ i)], (∀ i, (μ i).HasPrekopaLeindler theta) →
        (Measure.pi μ).HasPrekopaLeindler theta := by
      intro n
      induction n with
      | zero =>
        intro α _ _ _ μ _ _
        rw [Measure.pi_of_empty μ isEmptyElim]
        exact hasPrekopaLeindler_dirac _ _
      | succ n ih =>
        intro α _ _ _ μ _ h f g k hf hg hk hfgk
        refine HasPrekopaLeindler.of_measurePreserving
          (HasPrekopaLeindler.prod (h 0) (ih _ (fun j ↦ μ (Fin.succAbove 0 j)) fun j ↦ h _))
          (MeasurableEquiv.piFinSuccAbove α 0) (measurePreserving_piFinSuccAbove μ 0)
          (fun x y ↦ ?_) hf hg hk hfgk
        -- Both components of `piFinSuccAbove` are coordinate evaluations, hence linear.
        ext j <;> rfl
    intro f g k hf hg hk hfgk
    let e := Fintype.equivFin ι
    refine HasPrekopaLeindler.map (hfin _ (fun j ↦ α (e.symm j)) (fun j ↦ μ (e.symm j)) fun j ↦ h _)
      (MeasurableEquiv.piCongrLeft α e.symm) (measurePreserving_piCongrLeft μ e.symm)
      (fun x y ↦ ?_) hf hg hk hfgk
    ext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    simp [MeasurableEquiv.piCongrLeft_apply_apply]

/-- **A log-concave density preserves Prékopa–Leindler.** If `mu` has the Prékopa–Leindler
property at a weight `0 ≤ θ ≤ 1` and `φ` is measurable and log-concave, then `mu.withDensity φ`
has it as well. For instance, the Gaussian density `exp (-π ‖x‖ ^ 2)` is log-concave. -/
theorem HasPrekopaLeindler.withDensity {mu : Measure E} {theta : ℝ}
    (hmu : mu.HasPrekopaLeindler theta) (hθ₀ : 0 ≤ theta) (hθ₁ : theta ≤ 1) {φ : E → ℝ≥0∞}
    (hφ : Measurable φ) (hlc : TauCeti.LogConcave φ) :
    (mu.withDensity φ).HasPrekopaLeindler theta := by
  first
  | intro f g h hf hg hh hfg
    simp only [lintegral_withDensity_eq_lintegral_mul _ hφ hf,
      lintegral_withDensity_eq_lintegral_mul _ hφ hg, lintegral_withDensity_eq_lintegral_mul _ hφ hh]
    refine hmu (hφ.mul hf) (hφ.mul hg) (hφ.mul hh) fun x y ↦ ?_
    have h1θ : 0 ≤ 1 - theta := by linarith
    simp only [Pi.mul_apply, ENNReal.rpow_eq_pow] at hfg ⊢
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ hθ₀]
    calc φ x ^ (1 - theta) * f x ^ (1 - theta) * (φ y ^ theta * g y ^ theta)
        = φ x ^ (1 - theta) * φ y ^ theta * (f x ^ (1 - theta) * g y ^ theta) := by ring
      _ ≤ _ := mul_le_mul' (hlc.rpow_mul_rpow_le h1θ hθ₀ (by ring)) (hfg x y)

/-- The restriction of a measure with the Prékopa–Leindler property at a weight `0 ≤ θ ≤ 1` to a
measurable convex set has the Prékopa–Leindler property as well. -/
theorem HasPrekopaLeindler.restrict {mu : Measure E} {theta : ℝ}
    (hmu : mu.HasPrekopaLeindler theta) (hθ₀ : 0 ≤ theta) (hθ₁ : theta ≤ 1) {s : Set E}
    (hs : MeasurableSet s) (hsc : Convex ℝ s) : (mu.restrict s).HasPrekopaLeindler theta := by
  first
  | rw [← withDensity_indicator_one hs]
    exact hmu.withDensity hθ₀ hθ₁ (measurable_one.indicator hs) (hsc.logConcave_indicator 1)

end MeasureTheory.Measure

namespace TauCeti.Real

/-- At each level `s`, the weighted volumes of the superlevel sets of `f` and `g` are bounded by
the volume of the superlevel set of `h`: below the common supremum the two sets are nonempty and
one-dimensional Brunn–Minkowski applies, and above it they are empty. -/
private theorem mul_volume_add_mul_volume_lt_le {f g h : ℝ → ℝ≥0∞} (hf : AEMeasurable f)
    (hg : AEMeasurable g) (hfg : ⨆ x, f x = ⨆ y, g y) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hmin : ∀ x y, min (f x) (g y) ≤ h (c * x + d * y)) (s : ℝ≥0∞) :
    ENNReal.ofReal c * volume {x | s < f x} + ENNReal.ofReal d * volume {y | s < g y} ≤
      volume {z | s < h z} := by
  first
  | by_cases hs : s < ⨆ x, f x
    · obtain ⟨x, hx⟩ := lt_iSup_iff.1 hs
      obtain ⟨y, hy⟩ := lt_iSup_iff.1 (hfg ▸ hs)
      refine (mul_volume_add_mul_volume_le ⟨x, hx⟩ (hf.nullMeasurable measurableSet_Ioi)
        ⟨y, hy⟩ (hg.nullMeasurable measurableSet_Ioi) hc hd).trans (measure_mono ?_)
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact (lt_min hx hy).trans_le (hmin x y)
    · have hf0 : {x | s < f x} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ hs (hx.trans_le (le_iSup f x))
      have hg0 : {y | s < g y} = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ hs (hfg ▸ hy.trans_le (le_iSup g y))
      simp [hf0, hg0]

/-- **Prékopa–Leindler inequality for the minimum** on `ℝ`. If `f` and `g` have the same
supremum and `h (c * x + d * y)` dominates `min (f x) (g y)` for all `x` and `y`, then
`c ∫ f + d ∫ g ≤ ∫ h`. The coefficients may vanish, and the common supremum and the integrals may
be infinite. -/
theorem mul_lintegral_add_mul_lintegral_le {f g h : ℝ → ℝ≥0∞} (hf : AEMeasurable f)
    (hg : AEMeasurable g) (hh : AEMeasurable h) (hfg : ⨆ x, f x = ⨆ y, g y) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hmin : ∀ x y, min (f x) (g y) ≤ h (c * x + d * y)) :
    ENNReal.ofReal c * (∫⁻ x, f x) + ENNReal.ofReal d * ∫⁻ y, g y ≤ ∫⁻ z, h z := by
  first
    -- The layer-cake formula in `ℝ≥0∞`, at the exponent one.
  | have hlayer {u : ℝ → ℝ≥0∞} (hu : AEMeasurable u) :
        ∫⁻ x, u x = ∫⁻ t in Ioi 0, volume {x | ENNReal.ofReal t < u x} := by
      simpa using lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume hu one_pos
    rw [hlayer hf, hlayer hg, hlayer hh, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (le_lintegral_add _ _).trans <| lintegral_mono fun t ↦
      mul_volume_add_mul_volume_lt_le hf hg hfg hc hd hmin _

/-- The one-dimensional Prékopa–Leindler inequality at an interior weight, for `f` and `g` with
finite suprema. -/
private theorem rpow_mul_rpow_le_of_iSup_ne_top {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hF : ⨆ x, f x ≠ ∞) (hG : ⨆ y, g y ≠ ∞)
    (hfgh : ∀ x y, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) :
    (∫⁻ x, f x) ^ (1 - θ) * (∫⁻ y, g y) ^ θ ≤ ∫⁻ z, h z := by
  first
  | set F := ⨆ x, f x
    set G := ⨆ y, g y
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
    rcases eq_or_ne F 0 with hF0 | hF0
    · simp [ENNReal.iSup_eq_zero.1 hF0, ENNReal.zero_rpow_of_pos h1θ]
    rcases eq_or_ne G 0 with hG0 | hG0
    · simp [ENNReal.iSup_eq_zero.1 hG0, ENNReal.zero_rpow_of_pos hθ₀]
    -- Normalize the suprema of `f` and `g` to one, and scale `h` by the matching factor `K⁻¹`.
    set K := F ^ (1 - θ) * G ^ θ
    have hK0 : K ≠ 0 := mul_ne_zero (ENNReal.rpow_pos (pos_iff_ne_zero.2 hF0) hF).ne'
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hG0) hG).ne'
    have hKtop : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h1θ.le hF)
      (ENNReal.rpow_ne_top_of_nonneg hθ₀.le hG)
    have hscale (a b : ℝ≥0∞) :
        (F⁻¹ * a) ^ (1 - θ) * (G⁻¹ * b) ^ θ = K⁻¹ * (a ^ (1 - θ) * b ^ θ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ.le, ENNReal.mul_rpow_of_nonneg _ _ hθ₀.le,
        ENNReal.inv_rpow, ENNReal.inv_rpow, ENNReal.mul_inv (.inr (ENNReal.rpow_ne_top_of_nonneg
        hθ₀.le hG)) (.inl (ENNReal.rpow_ne_top_of_nonneg h1θ.le hF))]
      ring
    have hsup : ⨆ x, F⁻¹ * f x = ⨆ y, G⁻¹ * g y := by
      rw [← ENNReal.mul_iSup, ← ENNReal.mul_iSup, ENNReal.inv_mul_cancel hF0 hF,
        ENNReal.inv_mul_cancel hG0 hG]
    have key := mul_lintegral_add_mul_lintegral_le (hf.const_mul _).aemeasurable
      (hg.const_mul _).aemeasurable (hh.const_mul K⁻¹).aemeasurable hsup h1θ.le hθ₀.le
      fun x y ↦ (ENNReal.min_le_rpow_one_sub_mul_rpow _ _ hθ₀.le hθ₁.le).trans <| by
        rw [hscale]
        gcongr
        exact hfgh x y
    rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg, lintegral_const_mul _ hh] at key
    have hamgm := ENNReal.geom_mean_le_arith_mean2_weighted (Real.toNNReal (1 - θ))
      (Real.toNNReal θ) (F⁻¹ * ∫⁻ x, f x) (G⁻¹ * ∫⁻ y, g y) (by
        rw [← Real.toNNReal_add h1θ.le hθ₀.le, sub_add_cancel, Real.toNNReal_one])
    rw [Real.coe_toNNReal _ h1θ.le, Real.coe_toNNReal _ hθ₀.le, hscale] at hamgm
    rw [← ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2 hKtop) (ENNReal.inv_ne_top.2 hK0)]
    exact hamgm.trans key

/-- The **Prékopa–Leindler inequality** on `ℝ`: Lebesgue measure has the Prékopa–Leindler
property at every weight `0 ≤ θ ≤ 1`. -/
theorem hasPrekopaLeindler_volume {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (volume : Measure ℝ).HasPrekopaLeindler θ := by
  first
  | intro f g h hf hg hh hfgh
    simp only [ENNReal.rpow_eq_pow] at hfgh ⊢
    rcases hθ₀.eq_or_lt with rfl | hθ₀
    · simpa using lintegral_mono fun x ↦ by simpa using hfgh x x
    rcases hθ₁.eq_or_lt with rfl | hθ₁
    · simpa using lintegral_mono fun y ↦ by simpa using hfgh y y
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
    -- Truncate `f` and `g` at finite heights and pass to the limit by monotone convergence.
    have htrunc {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
        ∫⁻ x, u x = ⨆ n : ℕ, ∫⁻ x, min (u x) n := by
      rw [← lintegral_iSup (fun n ↦ hu.min measurable_const)
        fun m n hmn x ↦ min_le_min_left _ (Nat.cast_le.2 hmn)]
      simp [← inf_iSup_eq, ENNReal.iSup_natCast]
    have hbdd {u : ℝ → ℝ≥0∞} (n : ℕ) : ⨆ x, min (u x) n ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iSup_le fun _ ↦ min_le_right _ _)
    have key (m n : ℕ) :
        (∫⁻ x, min (f x) m) ^ (1 - θ) * (∫⁻ y, min (g y) n) ^ θ ≤ ∫⁻ z, h z :=
      rpow_mul_rpow_le_of_iSup_ne_top hθ₀ hθ₁ (hf.min measurable_const)
        (hg.min measurable_const) hh (hbdd m) (hbdd n) fun x y ↦
        (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) h1θ.le)
          (ENNReal.rpow_le_rpow (min_le_left _ _) hθ₀.le)).trans (hfgh x y)
    rw [htrunc hf, htrunc hg, ← ENNReal.orderIsoRpow_apply _ h1θ,
      ← ENNReal.orderIsoRpow_apply _ hθ₀, OrderIso.map_iSup, OrderIso.map_iSup, ENNReal.iSup_mul]
    exact iSup_le fun m ↦ by
      rw [ENNReal.mul_iSup]
      exact iSup_le fun n ↦ by simpa using key m n

end TauCeti.Real

namespace TauCeti

/-- The **Prékopa–Leindler inequality** on `ι → ℝ`: Lebesgue measure on a finite power of `ℝ` has
the Prékopa–Leindler property at every weight `0 ≤ θ ≤ 1`. -/
theorem hasPrekopaLeindler_volume_pi (ι : Type*) [Fintype ι] {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) : (volume : Measure (ι → ℝ)).HasPrekopaLeindler θ := by
  first
  | intro f g h hf hg hh hfgh
    exact Measure.HasPrekopaLeindler.pi (fun _ ↦ Real.hasPrekopaLeindler_volume hθ₀ hθ₁)
      hf hg hh hfgh

/-- The **Prékopa–Leindler inequality** on a finite-dimensional real inner product space, such as
`EuclideanSpace ℝ (Fin n)`: its volume has the Prékopa–Leindler property at every weight
`0 ≤ θ ≤ 1`. -/
theorem hasPrekopaLeindler_volume (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) : (volume : Measure E).HasPrekopaLeindler θ := by
  first
  | intro f g h hf hg hh hfgh
    let b := stdOrthonormalBasis ℝ E
    exact Measure.HasPrekopaLeindler.map (hasPrekopaLeindler_volume_pi (Fin _) hθ₀ hθ₁)
      (b.repr.symm ∘ WithLp.toLp 2)
      (b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp _))
      (fun x y ↦ by simp) hf hg hh hfgh

end TauCeti

/-! ### Marginals of log-concave functions -/

namespace TauCeti

section AddCommMonoid

variable {E F : Type*} [MeasurableSpace E] [AddCommMonoid E] [Module ℝ E]
  [MeasurableSpace F] [AddCommMonoid F] [Module ℝ F] {ν : Measure F}

/-- **Marginals of log-concave functions are log-concave** (Prékopa; Bombieri–Gubler, Lemma
C.3.4). If `f : E × F → ℝ≥0∞` is measurable and log-concave and `ν` has the Prékopa–Leindler
property at every weight, then `x ↦ ∫⁻ y, f (x, y) ∂ν` is log-concave. No measure on `E` and no
finiteness of the integrals is needed. -/
theorem LogConcave.lintegral_prod_right
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {f : E × F → ℝ≥0∞}
    (hf : Measurable f) (hlc : LogConcave f) :
    LogConcave fun x ↦ ∫⁻ y, f (x, y) ∂ν := by
  first
  | refine logConcave_def.2 fun x₁ x₂ a b ha hb hab ↦ ?_
    obtain rfl : a = 1 - b := by linarith
    have hPL := hν hb (by linarith) (hf.comp measurable_prodMk_left)
      (hf.comp measurable_prodMk_left) (hf.comp measurable_prodMk_left) fun y₁ y₂ ↦ by
        simpa [ENNReal.rpow_eq_pow] using
          hlc.rpow_mul_rpow_le (x := (x₁, y₁)) (y := (x₂, y₂)) ha hb hab
    simpa [ENNReal.rpow_eq_pow] using hPL

/-- **Marginals over a convex set of log-concave functions are log-concave** (Bombieri–Gubler,
Lemma C.3.4). If `f : E × F → ℝ≥0∞` is measurable and log-concave, `s ⊆ F` is measurable and
convex, and `ν` has the Prékopa–Leindler property at every weight, then
`x ↦ ∫⁻ y in s, f (x, y) ∂ν` is log-concave. -/
theorem LogConcave.setLIntegral_prod_right
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {f : E × F → ℝ≥0∞}
    (hf : Measurable f) (hlc : LogConcave f) {s : Set F} (hs : MeasurableSet s)
    (hsc : Convex ℝ s) :
    LogConcave fun x ↦ ∫⁻ y in s, f (x, y) ∂ν := by
  first
  | have h := (hlc.mul ((hsc.linear_preimage (LinearMap.snd ℝ E F)).logConcave_indicator 1)
      ).lintegral_prod_right hν (hf.mul (measurable_const.indicator (hs.preimage measurable_snd)))
    convert h using 2 with x
    rw [← lintegral_indicator hs]
    congr 1 with y
    by_cases hy : y ∈ s <;> simp [hy]

/-- **Brunn's principle, in log-concave form.** For a measurable convex set `s ⊆ E × F` and a
measure `ν` with the Prékopa–Leindler property at every weight, the measure of the slices,
`x ↦ ν (Prod.mk x ⁻¹' s)`, is log-concave. -/
theorem _root_.Convex.logConcave_measure_preimage_prodMk
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {s : Set (E × F)}
    (hs : MeasurableSet s) (hsc : Convex ℝ s) :
    LogConcave fun x ↦ ν (Prod.mk x ⁻¹' s) := by
  first
  | convert (hsc.logConcave_indicator 1).lintegral_prod_right hν
      (measurable_const.indicator hs) using 2 with x
    rw [← lintegral_indicator_one (measurable_prodMk_left hs)]
    exact lintegral_congr fun y ↦ by by_cases hy : (x, y) ∈ s <;> simp [hy]

end AddCommMonoid

variable {E F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
  [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {ν : Measure F}

/-- **The central slice of a symmetric convex set is the largest.** For a measurable convex set
`s ⊆ E × F` with `-s = s` and a negation-invariant measure `ν` with the Prékopa–Leindler
property at every weight, every slice `Prod.mk x ⁻¹' s` has measure at most that of the central
slice `Prod.mk 0 ⁻¹' s`. -/
theorem _root_.Convex.measure_preimage_prodMk_le_measure_preimage_prodMk_zero
    [MeasurableNeg F] [ν.IsNegInvariant]
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) {s : Set (E × F)}
    (hs : MeasurableSet s) (hsc : Convex ℝ s) (hneg : ∀ p ∈ s, -p ∈ s) (x : E) :
    ν (Prod.mk x ⁻¹' s) ≤ ν (Prod.mk 0 ⁻¹' s) := by
  first
  | refine (hsc.logConcave_measure_preimage_prodMk hν hs).apply_le_apply_zero (fun x ↦ ?_) x
    have hslice : Prod.mk (-x) ⁻¹' s = -(Prod.mk x ⁻¹' s) := by
      ext y
      simp only [mem_preimage, Set.mem_neg]
      exact ⟨fun h ↦ by simpa using hneg _ h, fun h ↦ by simpa using hneg _ h⟩
    dsimp only
    rw [hslice, Measure.measure_neg]

end TauCeti
end -- closes the original EOF section from source line 92
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/MeasureTheory/Integral/PrekopaLeindler.lean -/

/- BEGIN SOURCE: TauCeti/MeasureTheory/Measure/Lebesgue/EqHaar.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Haar measure under dilations and affine maps

The dimension root of outer volume scales by the absolute value of a real dilation
in a positive-dimensional real inner product space. The identity applies to arbitrary
sets and infinite outer volumes, and supplies the scaling law for volume inequalities.

An affine map of a finite-dimensional real normed space multiplies every additive Haar measure
by the absolute value of the determinant of its linear part
(`MeasureTheory.Measure.addHaar_image_affineMap`, and
`MeasureTheory.Measure.addHaar_image_affineEquiv` for affine equivalences), the affine form of
Mathlib's `MeasureTheory.Measure.addHaar_image_linearMap`.

A linear map into a finite-dimensional real normed space that is not surjective has almost every
fibre empty for every additive Haar measure on the codomain
(`LinearMap.ae_preimage_singleton_eq_empty`), since its range is a strict subspace.

For an invertible real square matrix `A` and nonnegative bounds `a i`, the region
`{x | ∀ i, |(A *ᵥ x) i| ≤ a i}` cut out by the linear forms of `A` has volume
`2 ^ n * (∏ i, a i) / |det A|`, where `n` is the size of `A`
(`Matrix.volume_setOf_forall_abs_mulVec_le`). It is the preimage of a coordinate box under `A`;
this is the volume computation behind Minkowski's linear forms theorem.

We also bound the additive Haar measure of the closure of a set in a finite-dimensional real
normed space by the measure of the unit ball times the dimension power of its diameter. This is
the elementary estimate converting coverings by sets of small diameter into measure bounds.
Combined with the diameter bound for Lipschitz images, it bounds the measure of the closure of
the image of a set under a Lipschitz map.

An element of finite order acting linearly on a finite-dimensional real space preserves every
additive Haar measure, because its determinant has finite order and so absolute value one
(`MeasureTheory.Measure.addHaar_preimage_smul_of_isOfFinOrder`). Hence a finite group acting
linearly preserves every additive Haar measure
(`MeasureTheory.Measure.smulInvariantMeasure_addHaar`).
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dimension-root volume scales linearly under every real dilation, including zero.
This identity holds for arbitrary sets and infinite outer volumes. -/
theorem volume_smul_rpow {A : Set E} (hn : Module.finrank ℝ E ≠ 0) (c : ℝ) :
    volume (c • A) ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
      ENNReal.ofReal |c| * volume A ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  first
  | rw [Measure.addHaar_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      abs_pow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast (abs_nonneg c) hn]

end TauCeti

namespace MeasureTheory.Measure

section Affine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The image of a set under an affine map has Haar measure equal to the absolute value of the
determinant of the linear part times the measure of the set. -/
theorem addHaar_image_affineMap (f : F →ᵃ[ℝ] F) (s : Set F) :
    μ (f '' s) = ENNReal.ofReal |LinearMap.det f.linear| * μ s := by
  first
  | have hf : f '' s = (fun y ↦ y + f 0) '' (f.linear '' s) := by
      rw [image_image]
      exact image_congr fun x _ ↦ by simpa using f.map_vadd 0 x
    rw [hf, image_add_right, measure_preimage_add_right, addHaar_image_linearMap]

/-- The image of a set under an affine equivalence has Haar measure equal to the absolute value of
the determinant of the linear part times the measure of the set. -/
theorem addHaar_image_affineEquiv (f : F ≃ᵃ[ℝ] F) (s : Set F) :
    μ (f '' s) = ENNReal.ofReal |LinearMap.det (f.linear : F →ₗ[ℝ] F)| * μ s :=
  addHaar_image_affineMap μ (f : F →ᵃ[ℝ] F) s

end Affine

section Diameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The closure of a set of diameter `d` in an `n`-dimensional real normed space has additive
Haar measure at most `μ (ball 0 1) * d ^ n`, since it lies in a closed ball of radius `d`.
This holds for every set, including empty and unbounded ones. -/
theorem addHaar_closure_le_mul_ediam_pow (μ : Measure E) [μ.IsAddHaarMeasure] (s : Set E) :
    μ (closure s) ≤ μ (Metric.ball 0 1) * Metric.ediam s ^ Module.finrank ℝ E := by
  first
  | rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    by_cases hs : Metric.ediam s = ∞
    · have hE : Module.finrank ℝ E ≠ 0 := by
        intro hE
        have : Subsingleton E := Module.finrank_zero_iff.1 hE
        rw [Metric.ediam_subsingleton Set.subsingleton_of_subsingleton] at hs
        exact ENNReal.zero_ne_top hs
      rw [hs, ENNReal.top_pow hE, ENNReal.mul_top (Metric.measure_ball_pos μ 0 one_pos).ne']
      exact le_top
    have hb : Bornology.IsBounded s := Metric.isBounded_iff_ediam_ne_top.2 hs
    have hsub : closure s ⊆ Metric.closedBall x (Metric.diam s) := fun y hy ↦ by
      rw [Metric.mem_closedBall, ← Metric.diam_closure]
      exact Metric.dist_le_diam_of_mem hb.closure hy (subset_closure hx)
    calc μ (closure s) ≤ μ (Metric.closedBall x (Metric.diam s)) := measure_mono hsub
      _ = μ (Metric.ball 0 1) * Metric.ediam s ^ Module.finrank ℝ E := by
        rw [addHaar_closedBall μ x Metric.diam_nonneg, mul_comm,
          ENNReal.ofReal_pow Metric.diam_nonneg, Metric.diam, ENNReal.ofReal_toReal hs]

end Diameter

section FiniteOrder

variable {G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- An element of finite order acting linearly on a finite-dimensional real space preserves
every additive Haar measure. Its determinant has finite order in `ℝ`, hence absolute value
one. -/
theorem addHaar_preimage_smul_of_isOfFinOrder [Monoid G] [DistribMulAction G E]
    [SMulCommClass G ℝ E] {g : G} (hg : IsOfFinOrder g) (s : Set E) :
    μ ((g • ·) ⁻¹' s) = μ s := by
  first
  | set L := DistribMulAction.toModuleEnd ℝ E g
    have habs : |LinearMap.det L| = 1 :=
      ((((absHom (α := ℝ)).toMonoidHom).comp
        (LinearMap.det.comp (DistribMulAction.toModuleEnd ℝ E))).isOfFinOrder hg).eq_one
        (abs_nonneg _)
    have hdet : LinearMap.det L ≠ 0 := fun h => by simp [h] at habs
    have h := addHaar_preimage_linearMap μ hdet s
    rwa [abs_inv, habs, inv_one, ENNReal.ofReal_one, one_mul] at h

/-- A finite group acting linearly on a finite-dimensional real space preserves every additive
Haar measure. -/
theorem smulInvariantMeasure_addHaar [Group G] [Finite G] [DistribMulAction G E]
    [SMulCommClass G ℝ E] : SMulInvariantMeasure G E μ :=
  ⟨fun g s _ => addHaar_preimage_smul_of_isOfFinOrder μ (isOfFinOrder_of_finite g) s⟩

end FiniteOrder

end MeasureTheory.Measure

namespace LinearMap

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A linear map that is not surjective has almost every fibre empty, for every additive Haar
measure on its finite-dimensional codomain. -/
theorem ae_preimage_singleton_eq_empty (μ : Measure F) [μ.IsAddHaarMeasure] (L : E →ₗ[ℝ] F)
    (hL : ¬Function.Surjective L) :
    ∀ᵐ y ∂μ, L ⁻¹' {y} = ∅ := by
  first
  | filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.addHaar_submodule μ _ (mt range_eq_top.mp hL))] with y hy
    exact eq_empty_of_forall_notMem fun x hx ↦ hy ⟨x, hx⟩

end LinearMap

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The region cut out by the linear forms of an invertible real square matrix `A`: for
nonnegative bounds `a i`, the set of `x : ι → ℝ` with `|(A *ᵥ x) i| ≤ a i` for every `i` has
volume `2 ^ n * (∏ i, a i) / |det A|`, where `n` is the cardinality of `ι`. This includes the case
of an empty `ι`, where both sides are `1`. -/
theorem volume_setOf_forall_abs_mulVec_le (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) {a : ι → ℝ}
    (ha : 0 ≤ a) :
    volume {x : ι → ℝ | ∀ i, |(A *ᵥ x) i| ≤ a i} =
      ENNReal.ofReal (2 ^ Fintype.card ι * (∏ i, a i) / |A.det|) := by
  first
  | have hS : {x : ι → ℝ | ∀ i, |(A *ᵥ x) i| ≤ a i} = toLin' A ⁻¹' Icc (-a) a := by
      ext x
      simp [abs_le, Pi.le_def, forall_and]
    rw [hS, Measure.addHaar_preimage_linearMap _ (by rwa [LinearMap.det_toLin']),
      LinearMap.det_toLin', Real.volume_Icc_pi]
    simp_rw [Pi.neg_apply, sub_neg_eq_add, ← two_mul]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg zero_le_two (ha i),
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, inv_mul_eq_div]

end Matrix

namespace LipschitzOnWith

open MeasureTheory
open scoped NNReal

variable {X E : Type*} [PseudoEMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The closure of the image of a set `A` under a `K`-Lipschitz map into an `n`-dimensional real
normed space has additive Haar measure at most `μ (ball 0 1) * K ^ n * ediam A ^ n`. -/
theorem addHaar_closure_image_le_mul_ediam_pow (μ : Measure E) [μ.IsAddHaarMeasure] {K : ℝ≥0}
    {f : X → E} {A : Set X} (hf : LipschitzOnWith K f A) :
    μ (closure (f '' A)) ≤
      μ (Metric.ball 0 1) * K ^ Module.finrank ℝ E * Metric.ediam A ^ Module.finrank ℝ E := by
  first
  | have hdiam : Metric.ediam (f '' A) ≤ K * Metric.ediam A :=
      Metric.ediam_image_le_iff.2 fun x hx x' hx' ↦
        (hf hx hx').trans (by gcongr; exact Metric.edist_le_ediam_of_mem hx hx')
    calc μ (closure (f '' A)) ≤ μ (Metric.ball 0 1) * Metric.ediam (f '' A) ^ Module.finrank ℝ E :=
          Measure.addHaar_closure_le_mul_ediam_pow μ _
      _ ≤ μ (Metric.ball 0 1) * (K * Metric.ediam A) ^ Module.finrank ℝ E := by gcongr
      _ = _ := by rw [mul_pow, mul_assoc]

end LipschitzOnWith
end -- closes the original EOF section from source line 47
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/MeasureTheory/Measure/Lebesgue/EqHaar.lean -/

/- BEGIN SOURCE: TauCeti/MeasureTheory/Measure/Lebesgue/BrunnMinkowski/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Brunn–Minkowski in finite-dimensional Euclidean spaces

The Brunn–Minkowski inequality bounds the outer volume of a Minkowski sum from below
by the sum of the dimension roots of the input volumes. We work with Lebesgue-measurable
sets and do not require their sum to be measurable. Nonemptiness is retained even when
an input has zero volume.

The multiplicative formulation bounds the volume of a convex combination by a weighted
geometric mean of volumes. The additive formulation bounds its dimension root by a
weighted sum of dimension roots, for arbitrary nonnegative coefficients. Real-valued
versions assume finite outer volume of the weighted sum. These inequalities support
convex isoperimetric estimates and concavity of outer parallel volumes.

## References

* R. J. Gardner, *The Brunn–Minkowski inequality*, Bull. Amer. Math. Soc. **39** (2002),
  355–405, for the deduction from Prékopa–Leindler by indicators and rescaling.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The multiplicative Brunn–Minkowski inequality, with outer volume on the right.
The weight is strictly between zero and one; input volumes may be zero or infinite. -/
theorem volume_rpow_mul_volume_rpow_le {A B : Set E}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    volume A ^ (1 - θ) * volume B ^ θ ≤ volume ((1 - θ) • A + θ • B) := by
  first
  | obtain ⟨K, hKA, hK, hKv⟩ := hA.exists_measurable_subset_ae_eq
    obtain ⟨L, hLB, hL, hLv⟩ := hB.exists_measurable_subset_ae_eq
    let S := toMeasurable volume ((1 - θ) • A + θ • B)
    have hS : MeasurableSet S := measurableSet_toMeasurable _ _
    have hPL : (volume : Measure E).HasPrekopaLeindler θ :=
      hasPrekopaLeindler_volume E hθ₀.le hθ₁.le
    rw [Measure.hasPrekopaLeindler_def] at hPL
    have key := hPL (f := K.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (g := L.indicator (fun _ ↦ (1 : ℝ≥0∞))) (h := S.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (measurable_const.indicator hK) (measurable_const.indicator hL)
      (measurable_const.indicator hS)
      (fun x y ↦ by
        by_cases hx : x ∈ K
        · by_cases hy : y ∈ L
          · have hz : (1 - θ) • x + θ • y ∈ S :=
              subset_toMeasurable volume _ (add_mem_add (smul_mem_smul_set (hKA hx))
                (smul_mem_smul_set (hLB hy)))
            simp [hx, hy, hz]
          · simp [hy, ENNReal.zero_rpow_of_pos hθ₀]
        · simp [hx, ENNReal.zero_rpow_of_pos (sub_pos.2 hθ₁)])
    simpa only [lintegral_indicator_const hK, lintegral_indicator_const hL,
      lintegral_indicator_const hS, one_mul, measure_congr hKv, measure_congr hLv,
      S, measure_toMeasurable, ENNReal.rpow_eq_pow] using key

/-- The additive lower bound in terms of positive dimension roots of the input volumes. -/
private theorem volume_pow_add_root_le {A B : Set E}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hAv : volume A = ENNReal.ofReal (a ^ Module.finrank ℝ E))
    (hBv : volume B = ENNReal.ofReal (b ^ Module.finrank ℝ E)) :
    ENNReal.ofReal ((a + b) ^ Module.finrank ℝ E) ≤ volume (A + B) := by
  first
    -- Both rescaled volumes are `(a + b) ^ dim`, and their weighted sum is `A + B`.
  | let θ := b / (a + b)
    have hθ₀ : 0 < θ := div_pos hb (add_pos ha hb)
    have hθ₁ : θ < 1 := (div_lt_one (add_pos ha hb)).2 (lt_add_of_pos_left _ ha)
    have hscale {S : Set E} {r : ℝ} (hr : 0 < r)
        (hSv : volume S = ENNReal.ofReal (r ^ Module.finrank ℝ E)) :
        volume (((a + b) / r) • S) =
          ENNReal.ofReal ((a + b) ^ Module.finrank ℝ E) := by
      rw [Measure.addHaar_smul_of_nonneg volume (by positivity), hSv,
        ← ENNReal.ofReal_mul (by positivity), div_pow,
        div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
    have hleft : (1 - θ) * ((a + b) / a) = 1 := by
      dsimp [θ]
      field_simp
      ring
    have hright : θ * ((a + b) / b) = 1 := by
      dsimp [θ]
      field_simp
    have key := volume_rpow_mul_volume_rpow_le
      (Measure.NullMeasurableSet.const_smul hA ((a + b) / a))
      (Measure.NullMeasurableSet.const_smul hB ((a + b) / b)) hθ₀ hθ₁
    rw [hscale ha hAv, hscale hb hBv,
      ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hθ₁.le) hθ₀.le,
      sub_add_cancel, ENNReal.rpow_one, smul_smul, smul_smul,
      hleft, hright, one_smul, one_smul] at key
    exact key

/-- Weighted **Brunn–Minkowski inequality** with arbitrary nonnegative coefficients.
It includes the convex-combination weights `1 - θ, θ` for every `θ ∈ [0,1]`.
Zero coefficients and infinite input volumes use extended multiplication `0 * ∞ = 0`. -/
theorem mul_volume_rpow_add_mul_volume_rpow_le {A B : Set E}
    (hn : Module.finrank ℝ E ≠ 0) (hAn : A.Nonempty) (hA : NullMeasurableSet A volume)
    (hBn : B.Nonempty) (hB : NullMeasurableSet B volume)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ENNReal.ofReal c * volume A ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      ENNReal.ofReal d * volume B ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        volume (c • A + d • B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  first
    -- Apply the volume argument to the dilated sets, retaining zero coefficients.
  | let C := c • A
    let D := d • B
    have hC := Measure.NullMeasurableSet.const_smul hA c
    have hD := Measure.NullMeasurableSet.const_smul hB d
    suffices h : volume C ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
        volume D ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
          volume (C + D) ^ ((Module.finrank ℝ E : ℝ)⁻¹) by
      simpa only [C, D, volume_smul_rpow hn, abs_of_nonneg hc, abs_of_nonneg hd] using h
    have hp : 0 < (Module.finrank ℝ E : ℝ)⁻¹ := by positivity
    have hAle : volume C ≤ volume (C + D) := by
      obtain ⟨b, hb⟩ := (hBn.smul_set : D.Nonempty)
      calc
        volume C = volume (C + {b}) := by simp
        _ ≤ volume (C + D) := measure_mono (add_subset_add Subset.rfl (by simpa using hb))
    have hBle : volume D ≤ volume (C + D) := by
      obtain ⟨a, ha⟩ := (hAn.smul_set : C.Nonempty)
      calc
        volume D = volume ({a} + D) := by simp
        _ ≤ volume (C + D) := measure_mono (add_subset_add (by simpa using ha) Subset.rfl)
    -- Translation bounds settle infinite and zero volumes.
    by_cases hAfin : volume C = ∞
    · have hsum : volume (C + D) = ∞ := top_unique (hAfin ▸ hAle)
      simp [hAfin, hsum, ENNReal.top_rpow_of_pos hp]
    by_cases hBfin : volume D = ∞
    · have hsum : volume (C + D) = ∞ := top_unique (hBfin ▸ hBle)
      simp [hBfin, hsum, ENNReal.top_rpow_of_pos hp]
    by_cases hAz : volume C = 0
    · simpa only [hAz, ENNReal.zero_rpow_of_pos hp, zero_add] using
        ENNReal.rpow_le_rpow hBle hp.le
    by_cases hBz : volume D = 0
    · simpa only [hBz, ENNReal.zero_rpow_of_pos hp, add_zero] using
        ENNReal.rpow_le_rpow hAle hp.le
    -- Positive finite volumes admit dimension roots for the rescaling lemma.
    let a := (volume C).toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹)
    let b := (volume D).toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹)
    have ha : 0 < a := Real.rpow_pos_of_pos (ENNReal.toReal_pos hAz hAfin) _
    have hb : 0 < b := Real.rpow_pos_of_pos (ENNReal.toReal_pos hBz hBfin) _
    have hAv : volume C = ENNReal.ofReal (a ^ Module.finrank ℝ E) := by
      rw [Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn, ENNReal.ofReal_toReal hAfin]
    have hBv : volume D = ENNReal.ofReal (b ^ Module.finrank ℝ E) := by
      rw [Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn, ENNReal.ofReal_toReal hBfin]
    have key := ENNReal.rpow_le_rpow (volume_pow_add_root_le hC hD ha hb hAv hBv) hp.le
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
      Real.pow_rpow_inv_natCast (by positivity) hn, ENNReal.ofReal_add ha.le hb.le] at key
    simpa only [a, b, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal hAfin, ENNReal.ofReal_toReal hBfin] using key

/-- **Brunn–Minkowski inequality** for nonempty Lebesgue-measurable sets
in a positive-dimensional real inner product space. The sum has its outer volume and
need not be measurable or have finite volume. -/
theorem volume_rpow_add_volume_rpow_le {A B : Set E}
    (hn : Module.finrank ℝ E ≠ 0) (hAn : A.Nonempty) (hA : NullMeasurableSet A volume)
    (hBn : B.Nonempty) (hB : NullMeasurableSet B volume) :
    volume A ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      volume B ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        volume (A + B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  first
  | simpa only [ENNReal.ofReal_one, one_mul, one_smul] using
      mul_volume_rpow_add_mul_volume_rpow_le hn hAn hA hBn hB
        (c := 1) (d := 1) zero_le_one zero_le_one

/-- Real-valued weighted **Brunn–Minkowski inequality**. Only the weighted sum is
required to have finite outer volume: an input with zero coefficient may have infinite volume. -/
theorem mul_volume_real_rpow_add_mul_volume_real_rpow_le {A B : Set E}
    (hn : Module.finrank ℝ E ≠ 0) (hAn : A.Nonempty) (hA : NullMeasurableSet A volume)
    (hBn : B.Nonempty) (hB : NullMeasurableSet B volume)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hfin : volume (c • A + d • B) ≠ ∞) :
    c * volume.real A ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      d * volume.real B ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        volume.real (c • A + d • B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  first
  | have h := mul_volume_rpow_add_mul_volume_rpow_le hn hAn hA hBn hB hc hd
    have hsum := ENNReal.rpow_ne_top_of_nonneg (by positivity :
      0 ≤ (Module.finrank ℝ E : ℝ)⁻¹) hfin
    have hAfin := ne_top_of_le_ne_top hsum (le_self_add.trans h)
    have hBfin := ne_top_of_le_ne_top hsum (le_add_self.trans h)
    simpa only [ENNReal.toReal_add hAfin hBfin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd, ← ENNReal.toReal_rpow,
      measureReal_def] using ENNReal.toReal_mono hsum h

/-- Real-valued **Brunn–Minkowski inequality**. The sum's outer volume must be finite;
this implies finiteness of both input volumes. -/
theorem volume_real_rpow_add_volume_real_rpow_le {A B : Set E}
    (hn : Module.finrank ℝ E ≠ 0) (hAn : A.Nonempty) (hA : NullMeasurableSet A volume)
    (hBn : B.Nonempty) (hB : NullMeasurableSet B volume) (hfin : volume (A + B) ≠ ∞) :
    volume.real A ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      volume.real B ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        volume.real (A + B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  first
  | simpa only [one_mul, one_smul] using
      mul_volume_real_rpow_add_mul_volume_real_rpow_le hn hAn hA hBn hB
        (c := 1) (d := 1) zero_le_one zero_le_one (by simpa only [one_smul] using hfin)

end TauCeti
end -- closes the original EOF section from source line 31
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/MeasureTheory/Measure/Lebesgue/BrunnMinkowski/Basic.lean -/

/- BEGIN SOURCE: VolumePolynomials/PlanarLinearExtrusion.lean -/
section


@[expose] public section

/-!
# Extrusion in an arbitrary planar direction

The determinant-coordinate version avoids normalization by the Euclidean
length of the direction. The area increment is the one-dimensional Lebesgue
measure of the image under `x ↦ det(v,x)`. It follows from the horizontal
fiber theorem by a determinant-one linear change of coordinates.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise ENNReal

namespace VolumePolynomials.PlanarExtrusion

abbrev Plane := ℝ × ℝ

instance plane_volume_isAddHaarMeasure : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- The standard oriented planar determinant. -/
def determinant (v x : Plane) : ℝ := v.1 * x.2 - v.2 * x.1

/-- The closed segment from the origin to `v`. -/
def originSegment (v : Plane) : Set Plane := (fun s : ℝ => s • v) '' Icc 0 1

/-- The length-one centered parameter interval in direction `v`. -/
def centeredSegment (v : Plane) : Set Plane :=
  (fun s : ℝ => s • v) '' Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)

/-- The linear map with columns `v` and `w`. -/
def frameMap (v w : Plane) : Plane →ₗ[ℝ] Plane where
  toFun p := p.1 • v + p.2 • w
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' := by
    intro a x
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add,
      RingHom.id_apply]

theorem frameMap_det (v w : Plane) : LinearMap.det (frameMap v w) = determinant v w := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr, frameMap, determinant, mul_comm]

theorem exists_unit_frame {v : Plane} (hv : v ≠ 0) :
    ∃ w : Plane, determinant v w = 1 := by
  by_cases h : v.1 = 0
  · have h₂ : v.2 ≠ 0 := by
      intro hz
      apply hv
      exact Prod.ext h hz
    refine ⟨(-(v.2)⁻¹, 0), ?_⟩
    simp [determinant, h, h₂]
  · refine ⟨(0, (v.1)⁻¹), ?_⟩
    simp [determinant, h]

/-- A determinant-one frame is an actual linear equivalence. -/
def frameEquiv (v w : Plane) (hw : determinant v w = 1) : Plane ≃ₗ[ℝ] Plane :=
  (frameMap v w).equivOfDetNeZero (by rw [frameMap_det, hw]; exact one_ne_zero)

@[simp] theorem frameEquiv_apply (v w : Plane) (hw : determinant v w = 1) (x : Plane) :
    frameEquiv v w hw x = x.1 • v + x.2 • w := rfl

theorem frameEquiv_det (v w : Plane) (hw : determinant v w = 1) :
    LinearMap.det (frameEquiv v w hw : Plane →ₗ[ℝ] Plane) = 1 := by
  change LinearMap.det (frameMap v w) = 1
  rw [frameMap_det, hw]

theorem determinant_frame (v w : Plane) (hw : determinant v w = 1) (x : Plane) :
    determinant v (frameEquiv v w hw x) = x.2 := by
  rw [frameEquiv_apply]
  have h : determinant v (x.1 • v + x.2 • w) = x.2 * determinant v w := by
    simp only [determinant, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]
    ring
  rw [h, hw, mul_one]

theorem inverse_frame_snd (v w : Plane) (hw : determinant v w = 1) (x : Plane) :
    ((frameEquiv v w hw).symm x).2 = determinant v x := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (determinant_frame v w hw ((frameEquiv v w hw).symm x)).symm

theorem frame_image_horizontal (v w : Plane) (hw : determinant v w = 1) :
    frameEquiv v w hw '' horizontal 1 = originSegment v := by
  ext x
  constructor
  · rintro ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    change z = 0 at hz
    subst z
    refine ⟨s, hs, ?_⟩
    simp
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(s, 0), ⟨hs, rfl⟩, ?_⟩
    simp

theorem area_image_linear (f : Plane →ₗ[ℝ] Plane) (C : Set Plane) :
    volume.real (f '' C) = |LinearMap.det f| * volume.real C := by
  simp only [measureReal_def]
  rw [Measure.addHaar_image_linearMap volume f C, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Transport of the horizontal extrusion theorem by a determinant-one map. -/
theorem area_add_linear_horizontal
    {C : Set Plane} (hC : IsCompact C) (hc : Convex ℝ C)
    (e : Plane ≃ₗ[ℝ] Plane) (he : LinearMap.det (e : Plane →ₗ[ℝ] Plane) = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C + e '' horizontal t) =
      volume.real C + t * volume.real (projection (e.symm '' C)) := by
  let D : Set Plane := e.symm '' C
  have hD : IsCompact D := hC.image e.symm.toContinuousLinearEquiv.continuous
  have hcD : Convex ℝ D := hc.linear_image (e.symm : Plane →ₗ[ℝ] Plane)
  have hDC : e '' D = C := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hzx⟩
      have hz' : z = x := by simpa only [LinearEquiv.apply_symm_apply] using hzx
      exact hz' ▸ hz
    · intro hx
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  have hsum : e '' (D + horizontal t) = C + e '' horizontal t := by
    rw [Set.image_add e, hDC]
  have harea : ∀ S : Set Plane, volume.real (e '' S) = volume.real S := by
    intro S
    simpa [he] using area_image_linear (e : Plane →ₗ[ℝ] Plane) S
  calc
    volume.real (C + e '' horizontal t) = volume.real (D + horizontal t) := by
      rw [← hsum, harea]
    _ = volume.real D + t * volume.real (projection D) := area_add_horizontal hD hcD ht
    _ = volume.real C + t * volume.real (projection D) := by
      rw [← harea D, hDC]

/-- Arbitrary-direction planar extrusion, including the zero direction. -/
theorem area_add_originSegment {C : Set Plane} (hC : IsCompact C) (hc : Convex ℝ C)
    (v : Plane) :
    volume.real (C + originSegment v) =
      volume.real C + volume.real (determinant v '' C) := by
  by_cases hv : v = 0
  · subst v
    have hseg : originSegment (0 : Plane) = {0} := by
      simp [originSegment]
    have hproj : volume.real (determinant (0 : Plane) '' C) = 0 := by
      have hsub : determinant (0 : Plane) '' C ⊆ {0} := by
        rintro x ⟨y, hy, rfl⟩
        simp [determinant]
      have hm : volume (determinant (0 : Plane) '' C) = 0 :=
        measure_mono_null hsub (measure_singleton 0)
      simp [measureReal_def, hm]
    simp [hseg, hproj, Set.singleton_zero]
  · obtain ⟨w, hw⟩ := exists_unit_frame hv
    have hproj : projection ((frameEquiv v w hw).symm '' C) = determinant v '' C := by
      rw [projection, Set.image_image]
      congr 1
      funext x
      exact inverse_frame_snd v w hw x
    have h := area_add_linear_horizontal hC hc (frameEquiv v w hw)
      (frameEquiv_det v w hw) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [frame_image_horizontal, hproj, one_mul] using h

theorem centeredSegment_eq_translate (v : Plane) :
    centeredSegment v = {(-(1 / 2 : ℝ)) • v} + originSegment v := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(-(1 / 2 : ℝ)) • v, rfl, (s + 1 / 2) • v, ?_, ?_⟩
    · exact ⟨s + 1 / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    · change (-(1 / 2 : ℝ)) • v + (s + 1 / 2) • v = s • v
      rw [← add_smul]
      congr 1
      ring
  · rintro ⟨a, ha, b, ⟨s, hs, rfl⟩, rfl⟩
    change a = (-(1 / 2 : ℝ)) • v at ha
    subst a
    refine ⟨s - 1 / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    change (s - 1 / 2) • v = (-(1 / 2 : ℝ)) • v + s • v
    rw [← add_smul]
    congr 1
    ring

/-- Centering a segment changes no area; this is the zonotope-ready form. -/
theorem area_add_centeredSegment {C : Set Plane} (hC : IsCompact C) (hc : Convex ℝ C)
    (v : Plane) :
    volume.real (C + centeredSegment v) =
      volume.real C + volume.real (determinant v '' C) := by
  rw [centeredSegment_eq_translate, ← add_assoc, add_comm C, add_assoc]
  rw [Set.singleton_add]
  simp only [measureReal_def, Set.image_add_left, measure_preimage_add]
  simpa only [measureReal_def] using area_add_originSegment hC hc v

end VolumePolynomials.PlanarExtrusion
end -- closes the original EOF section from source line 20
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/PlanarLinearExtrusion.lean -/

/- BEGIN SOURCE: VolumePolynomials/PlanarZonotope.lean -/
section


@[expose] public section

/-!
# Area and directional widths of arbitrary finite planar zonotopes

These are identities for Lebesgue measure of actual Minkowski sums of actual
segments. Repeated, collinear, and zero generating vectors are all allowed.
The only geometric input is the extrusion theorem proved from Fubini.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarExtrusion

/-- Length is additive under Minkowski addition of nonempty compact intervals. -/
theorem length_add_compact_convex {S T : Set ℝ}
    (hS : IsCompact S) (hSc : Convex ℝ S) (hSn : S.Nonempty)
    (hT : IsCompact T) (hTc : Convex ℝ T) (hTn : T.Nonempty) :
    volume.real (S + T) = volume.real S + volume.real T := by
  have hs : S = Icc (sInf S) (sSup S) :=
    eq_Icc_of_connected_compact ⟨hSn, Real.convex_iff_isPreconnected.mp hSc⟩ hS
  have ht : T = Icc (sInf T) (sSup T) :=
    eq_Icc_of_connected_compact ⟨hTn, Real.convex_iff_isPreconnected.mp hTc⟩ hT
  have hab : sInf S ≤ sSup S := csInf_le_csSup hSn hS.bddBelow hS.bddAbove
  have hcd : sInf T ≤ sSup T := csInf_le_csSup hTn hT.bddBelow hT.bddAbove
  rw [hs, ht, Icc_add_Icc hab hcd, Real.volume_real_Icc_of_le (add_le_add hab hcd),
    Real.volume_real_Icc_of_le hab, Real.volume_real_Icc_of_le hcd]
  ring

/-- Determinant in the second entry, bundled as a linear map. -/
def determinantMap (v : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun := determinant v
  map_add' := by
    intro x y
    simp only [determinant, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' := by
    intro a x
    simp only [determinant, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem determinantMap_apply (v x : Plane) : determinantMap v x = determinant v x := rfl

theorem continuous_determinant (v : Plane) : Continuous (determinant v) :=
  (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)

theorem centeredSegment_compact (v : Plane) : IsCompact (centeredSegment v) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

theorem centeredSegment_convex (v : Plane) : Convex ℝ (centeredSegment v) :=
  (convex_Icc _ _).linear_image (LinearMap.toSpanSingleton ℝ Plane v)

theorem zero_mem_centeredSegment (v : Plane) : (0 : Plane) ∈ centeredSegment v := by
  refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp

theorem length_image_mul (k : ℝ) (S : Set ℝ) :
    volume.real ((fun s : ℝ => k * s) '' S) = |k| * volume.real S := by
  have h := congrArg ENNReal.toReal
    (Measure.addHaar_image_linearMap (volume : Measure ℝ)
      (k • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) S)
  simpa [measureReal_def, LinearMap.det_ring, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg k)] using h

theorem length_determinant_centeredSegment (v w : Plane) :
    volume.real (determinant v '' centeredSegment w) = |determinant v w| := by
  have himage : determinant v '' centeredSegment w =
      (fun s : ℝ => determinant v w * s) '' Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    rw [centeredSegment, Set.image_image]
    congr 1
    funext s
    simp only [Function.comp_apply, determinant, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [himage, length_image_mul]
  norm_num

/-- The finite Minkowski sum of centered generating segments. -/
def zonotope : List Plane → Set Plane
  | [] => {0}
  | v :: vs => zonotope vs + centeredSegment v

@[simp] theorem zonotope_singleton (v : Plane) : zonotope [v] = centeredSegment v := by
  simp [zonotope, Set.singleton_zero]

theorem zonotope_append (xs ys : List Plane) :
    zonotope (xs ++ ys) = zonotope xs + zonotope ys := by
  induction xs with
  | nil => simp [zonotope, Set.singleton_zero]
  | cons v xs ih => simp [zonotope, ih, add_assoc, add_comm, add_left_comm]

theorem zonotope_range_succ (u : ℕ → Plane) (N : ℕ) :
    zonotope ((List.range (N + 1)).map u) =
      zonotope ((List.range N).map u) + centeredSegment (u N) := by
  simp [List.range_succ, List.map_append, zonotope_append]

theorem zonotope_compact (vs : List Plane) : IsCompact (zonotope vs) := by
  induction vs with
  | nil => exact isCompact_singleton
  | cons v vs ih => exact ih.add (centeredSegment_compact v)

theorem zonotope_convex (vs : List Plane) : Convex ℝ (zonotope vs) := by
  induction vs with
  | nil => exact convex_singleton 0
  | cons v vs ih => exact ih.add (centeredSegment_convex v)

theorem zero_mem_zonotope (vs : List Plane) : (0 : Plane) ∈ zonotope vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      exact ⟨0, ih, 0, zero_mem_centeredSegment v, zero_add 0⟩

theorem determinant_width_zonotope (v : Plane) (vs : List Plane) :
    volume.real (determinant v '' zonotope vs) =
      (vs.map (fun w => |determinant v w|)).sum := by
  induction vs with
  | nil => simp [zonotope, determinant, measureReal_def]
  | cons w vs ih =>
      change volume.real (determinantMap v '' (zonotope vs + centeredSegment w)) = _
      rw [Set.image_add (determinantMap v)]
      have hlen := length_add_compact_convex
        ((zonotope_compact vs).image (continuous_determinant v))
        ((zonotope_convex vs).linear_image (determinantMap v))
        ((show (zonotope vs).Nonempty from ⟨0, zero_mem_zonotope vs⟩).image _)
        ((centeredSegment_compact w).image (continuous_determinant v))
        ((centeredSegment_convex w).linear_image (determinantMap v))
        ((show (centeredSegment w).Nonempty from ⟨0, zero_mem_centeredSegment w⟩).image _)
      change volume.real (determinant v '' zonotope vs + determinant v '' centeredSegment w) = _
      rw [hlen]
      change volume.real (determinant v '' zonotope vs) +
        volume.real (determinant v '' centeredSegment w) = _
      rw [ih, length_determinant_centeredSegment]
      simp [add_comm]

/-- Sum of absolute determinants over every unordered pair of occurrences. -/
def pairArea : List Plane → ℝ
  | [] => 0
  | v :: vs => pairArea vs + (vs.map (fun w => |determinant v w|)).sum

theorem pairArea_append_singleton (vs : List Plane) (w : Plane) :
    pairArea (vs ++ [w]) = pairArea vs + (vs.map (fun v => |determinant v w|)).sum := by
  induction vs with
  | nil => simp [pairArea]
  | cons v vs ih =>
      simp only [List.cons_append, pairArea, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]
      ring

theorem list_sum_map_range (f : ℕ → ℝ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ, List.map_append, List.sum_append,
      Finset.sum_range_succ, ih]

theorem pairArea_range_succ (u : ℕ → Plane) (N : ℕ) :
    pairArea ((List.range (N + 1)).map u) = pairArea ((List.range N).map u) +
      ∑ i ∈ Finset.range N, |determinant (u i) (u N)| := by
  simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
    pairArea_append_singleton, List.map_map, Function.comp_def, list_sum_map_range]

theorem pairArea_range (u : ℕ → Plane) (N : ℕ) :
    pairArea ((List.range N).map u) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, |determinant (u i) (u j)| := by
  induction N with
  | zero => simp [pairArea]
  | succ N ih => rw [pairArea_range_succ, Finset.sum_range_succ, ih]

/-- The exact planar zonotope area identity, with no general-position assumption. -/
theorem area_zonotope (vs : List Plane) : volume.real (zonotope vs) = pairArea vs := by
  induction vs with
  | nil => simp [zonotope, pairArea, measureReal_def]
  | cons v vs ih =>
      rw [zonotope, area_add_centeredSegment (zonotope_compact vs) (zonotope_convex vs),
        ih, determinant_width_zonotope, pairArea]

theorem area_zonotope_range (u : ℕ → Plane) (N : ℕ) :
    volume.real (zonotope ((List.range N).map u)) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, |determinant (u i) (u j)| := by
  rw [area_zonotope, pairArea_range]

theorem determinant_width_zonotope_range (v : Plane) (u : ℕ → Plane) (N : ℕ) :
    volume.real (determinant v '' zonotope ((List.range N).map u)) =
      ∑ i ∈ Finset.range N, |determinant v (u i)| := by
  rw [determinant_width_zonotope, List.map_map, list_sum_map_range]
  rfl

end VolumePolynomials.PlanarExtrusion
end -- closes the original EOF section from source line 16
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/PlanarZonotope.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Convex/Measure.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Measure of convex sets

The frontier of a convex set in a finite-dimensional real normed space is null for any additive
Haar measure (`Convex.addHaar_frontier`). Consequently, almost every point of the set is in its
interior (`Convex.ae_mem_interior`), so the interior meets every set that the convex set meets in
positive measure (`Convex.interior_inter_nonempty_of_addHaar_inter_ne_zero`). A convex set has
positive Haar measure exactly when its interior is nonempty, equivalently when its affine span is
the whole space
(`Convex.addHaar_pos_iff_interior_nonempty`, `Convex.addHaar_pos_iff_affineSpan_eq_top`).

For the same reason, convex sets with disjoint interiors are almost everywhere disjoint
(`Convex.aedisjoint_of_disjoint_interior`), and so are unions of countably many of them
(`TauCeti.aedisjoint_iUnion_of_convex`). Hence Haar measure is additive over countable families of
convex sets with pairwise disjoint interiors (`TauCeti.addHaar_iUnion_of_convex`), and finitely
many interior-disjoint translates of a convex set `K` have total measure `card ι * μ K`
(`Convex.addHaar_iUnion_vadd`). These are the volume computations for packings of lattice
translates of a convex body in the proof of the upper half of Minkowski's second theorem by
M. Henk, *Successive minima and lattice points*, Rend. Circ. Mat. Palermo (2) Suppl. 70 (2002),
377–384, §3, arXiv:math/0204158.

A convex set containing a ball of radius `r > 0` and a point at distance `L` from its centre has
measure at least `2 ^ (-(n + 1)) * μ (ball 0 1) * L * r ^ (n - 1)`, which is the order of the
volume of the cone spanned by the ball and the point
(`Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le`). This is the volume estimate behind the
Aleksandrov maximum principle for the Monge–Ampère equation.

A convex set with nonempty interior in a finite-dimensional real normed space has finite
Haar measure exactly when it is bounded. Consequently, a set of positive finite measure
which agrees almost everywhere with a convex set has a compact convex representative
with nonempty interior. No Borel measurability or closedness of the original set is needed.
This permits geometric arguments on compact convex sets to apply to essentially convex sets.

The boundedness argument uses `Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le`, the
ball-and-point volume estimate. The representative is the closure of the convex set;
Mathlib's `Convex.addHaar_frontier` ensures that taking this closure changes only a null set.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Metric Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}

/-- Almost every point of a convex set in a finite-dimensional real normed space is an interior
point, since the frontier of the set is null for every additive Haar measure. -/
theorem Convex.ae_mem_interior (hs : Convex ℝ s) : ∀ᵐ x ∂μ, x ∈ s → x ∈ interior s :=
  (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ)).symm.le

/-- If a convex set in a finite-dimensional real normed space meets a set `t` in positive additive
Haar measure, then its interior meets `t`, since almost every point of the convex set is
interior. -/
theorem Convex.interior_inter_nonempty_of_addHaar_inter_ne_zero (hs : Convex ℝ s) {t : Set E}
    (h : μ (s ∩ t) ≠ 0) : (interior s ∩ t).Nonempty := by
  first
  | by_contra hne
    have hnull : μ (s \ interior s) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 (hs.ae_mem_interior.mono fun x hx h ↦ h.2 (hx h.1))
    exact h (measure_mono_null (fun x (hx : x ∈ s ∩ t) ↦
      (⟨hx.1, fun hi ↦ hne ⟨x, hi, hx.2⟩⟩ : x ∈ s \ interior s)) hnull)

/-- A convex set in a finite-dimensional real normed space has zero additive Haar measure exactly
when its interior is empty. -/
theorem Convex.addHaar_eq_zero_iff_interior_eq_empty (hs : Convex ℝ s) :
    μ s = 0 ↔ interior s = ∅ := by
  first
  | rw [← measure_interior_of_null_frontier (hs.addHaar_frontier μ)]
    exact isOpen_interior.measure_eq_zero_iff μ

/-- A convex set in a finite-dimensional real normed space has positive additive Haar measure
exactly when its interior is nonempty. -/
theorem Convex.addHaar_pos_iff_interior_nonempty (hs : Convex ℝ s) :
    0 < μ s ↔ (interior s).Nonempty := by
  first
  | simpa only [pos_iff_ne_zero, Set.nonempty_iff_ne_empty] using
      not_congr hs.addHaar_eq_zero_iff_interior_eq_empty

/-- A convex set in a finite-dimensional real normed space has positive additive Haar measure
exactly when its affine span is the whole space. -/
theorem Convex.addHaar_pos_iff_affineSpan_eq_top (hs : Convex ℝ s) :
    0 < μ s ↔ affineSpan ℝ s = ⊤ := by
  first
  | rw [hs.addHaar_pos_iff_interior_nonempty, hs.interior_nonempty_iff_affineSpan_eq_top]

/-- **A convex set containing a ball and a point is large.** In a finite-dimensional real normed
space `E` of dimension `n`, if a convex set `s` contains the ball of radius `r > 0` about `x` and
the point `y`, then `dist y x * r ^ (n - 1) * μ (ball 0 1) ≤ 2 ^ (n + 1) * μ s` for every
additive Haar measure `μ`. -/
theorem Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le [Nontrivial E] (hs : Convex ℝ s) {x y : E}
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ s) (hy : y ∈ s) :
    ENNReal.ofReal (dist y x * r ^ (finrank ℝ E - 1)) * μ (ball 0 1) ≤
      2 ^ (finrank ℝ E + 1) * μ s := by
  first
  | set n := finrank ℝ E
    set L := dist y x
    have hL₀ : 0 ≤ L := dist_nonneg
    rcases hL₀.eq_or_lt with hL | hL
    · rw [← hL, zero_mul, ENNReal.ofReal_zero, zero_mul]
      exact bot_le
    -- The set `s` contains the balls of radius `r / 2` about the points of the segment from `x` to
    -- the midpoint of `x` and `y`. The centres `c j = x + (j * r / L) • (y - x)` for
    -- `j ≤ m = ⌊L / (2 * r)⌋` lie on that half-segment at mutual distance at least `r`, so the
    -- `m + 1 > L / (2 * r)` balls about them are pairwise disjoint.
    set m := ⌊L / (2 * r)⌋₊
    set c : ℕ → E := fun j => x + ((j : ℝ) * r / L) • (y - x)
    have hyx : ‖y - x‖ = L := (dist_eq_norm y x).symm
    have hdist : ∀ i j : ℕ, dist (c i) (c j) = |(i : ℝ) - j| * r := fun i j => by
      simp only [c, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hyx,
        Real.norm_eq_abs, ← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hr]
      rw [abs_of_pos hL]
      field_simp
    have hsub : ∀ j ∈ Finset.range (m + 1), ball (c j) (r / 2) ⊆ s := fun j hj z hz => by
      set t := (j : ℝ) * r / L
      have ht₀ : 0 ≤ t := by positivity
      have ht : t ≤ 1 / 2 := by
        have hj : (j : ℝ) ≤ L / (2 * r) :=
          (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans
            (Nat.floor_le (by positivity))
        rw [div_le_iff₀ hL]
        rw [le_div_iff₀ (by positivity)] at hj
        linarith
      -- `z = (1 - t) • b + t • y` with `b = x + (1 - t)⁻¹ • (z - c j)` in `ball x r`.
      have hb : x + (1 - t)⁻¹ • (z - c j) ∈ ball x r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos (by linarith), ← dist_eq_norm, inv_mul_lt_iff₀ (by linarith)]
        rw [mem_ball] at hz
        nlinarith
      convert hs (hball hb) hy (by linarith : (0 : ℝ) ≤ 1 - t) ht₀ (by ring) using 1
      have hc : c j = x + t • (y - x) := rfl
      rw [smul_add, smul_smul, mul_inv_cancel₀ (by linarith : (1 - t) ≠ 0), one_smul, hc]
      first | module
    have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint fun j => ball (c j) (r / 2) :=
      fun i _ j _ hij => ball_disjoint_ball <| by
        rw [hdist, add_halves]
        have : (1 : ℝ) ≤ |(i : ℝ) - j| := by
          rcases lt_or_gt_of_ne hij with h | h
          · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
            exact le_abs.2 (Or.inr (by linarith))
          · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
            exact le_abs.2 (Or.inl (by linarith))
        nlinarith
    have hn : 1 ≤ n := finrank_pos
    have hm : L / (2 * r) < m + 1 := Nat.lt_floor_add_one _
    calc ENNReal.ofReal (L * r ^ (n - 1)) * μ (ball 0 1)
        ≤ ENNReal.ofReal (2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n)) * μ (ball 0 1) := by
          gcongr ENNReal.ofReal ?_ * _
          have hrn : r ^ n = r * r ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
          have h2 : (2 : ℝ) ^ (n + 1) * (r / 2) ^ n = 2 * r ^ n := by
            rw [div_pow, pow_succ]
            field_simp
          rw [div_lt_iff₀ (by positivity)] at hm
          calc L * r ^ (n - 1) ≤ (m + 1) * (2 * r) * r ^ (n - 1) := by gcongr
            _ = 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n) := by
              rw [mul_left_comm (2 ^ (n + 1) : ℝ), h2, hrn]
              ring
      _ = 2 ^ (n + 1) * ∑ j ∈ Finset.range (m + 1), μ (ball (c j) (r / 2)) := by
          simp only [addHaar_ball μ _ (by positivity : 0 ≤ r / 2), Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
          push_cast
          rw [ENNReal.ofReal_add (by positivity) zero_le_one]
          simp [mul_assoc, n]
      _ = 2 ^ (n + 1) * μ (⋃ j ∈ Finset.range (m + 1), ball (c j) (r / 2)) := by
          rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball]
      _ ≤ 2 ^ (n + 1) * μ s := by
          gcongr
          exact iUnion₂_subset hsub

open Function
open scoped Pointwise

/-- Two convex sets in a finite-dimensional real normed space whose interiors are disjoint meet in
a null set for every additive Haar measure, since each differs from its interior by a subset of
its null frontier. The sets need not be closed, bounded or full-dimensional. -/
theorem Convex.aedisjoint_of_disjoint_interior (hs : Convex ℝ s) {t : Set E} (ht : Convex ℝ t)
    (h : Disjoint (interior s) (interior t)) : AEDisjoint μ s t :=
  h.aedisjoint.congr (interior_ae_eq_of_null_frontier (hs.addHaar_frontier μ)).symm
    (interior_ae_eq_of_null_frontier (ht.addHaar_frontier μ)).symm

namespace TauCeti

/-- **Unions of convex sets with disjoint interiors.** If every interior of a member of the
countable family `A` is disjoint from every interior of a member of the countable family `B`, and
all members are convex, then the unions `⋃ i, A i` and `⋃ j, B j` meet in a null set for every
additive Haar measure. The unions need not be convex, and the members need not be closed or
bounded. -/
theorem aedisjoint_iUnion_of_convex {ι κ : Sort*} [Countable ι] [Countable κ] {A : ι → Set E}
    {B : κ → Set E} (hA : ∀ i, Convex ℝ (A i)) (hB : ∀ j, Convex ℝ (B j))
    (h : ∀ i j, Disjoint (interior (A i)) (interior (B j))) :
    AEDisjoint μ (⋃ i, A i) (⋃ j, B j) :=
  AEDisjoint.iUnion_left_iff.2 fun i ↦ AEDisjoint.iUnion_right_iff.2 fun j ↦
    (hA i).aedisjoint_of_disjoint_interior (hB j) (h i j)

/-- **Additivity over convex sets with disjoint interiors.** For a countable family of convex
sets whose interiors are pairwise disjoint, the additive Haar measure of the union is the sum of
the measures of the members, although the members may share boundary points. -/
theorem addHaar_iUnion_of_convex {ι : Type*} [Countable ι] {A : ι → Set E}
    (hA : ∀ i, Convex ℝ (A i)) (h : Pairwise (Disjoint on fun i ↦ interior (A i))) :
    μ (⋃ i, A i) = ∑' i, μ (A i) :=
  measure_iUnion₀ (fun _ _ hij ↦ (hA _).aedisjoint_of_disjoint_interior (hA _) (h hij))
    fun i ↦ (hA i).nullMeasurableSet μ

end TauCeti

/-- **Volume of interior-disjoint translates.** If the translates `v i +ᵥ interior K` of the
interior of a convex set `K` are pairwise disjoint, then the union of the finitely many translates
`v i +ᵥ K` has `card ι` times the additive Haar measure of `K`. The translates may share boundary
points, and `K` need not be closed, bounded or full-dimensional. -/
theorem Convex.addHaar_iUnion_vadd {K : Set E} (hK : Convex ℝ K) {ι : Type*} [Fintype ι]
    {v : ι → E} (h : Pairwise (Disjoint on fun i ↦ v i +ᵥ interior K)) :
    μ (⋃ i, v i +ᵥ K) = Fintype.card ι * μ K := by
  first
  | rw [TauCeti.addHaar_iUnion_of_convex (fun i ↦ hK.vadd (v i))
      (by simpa only [interior_vadd] using h)]
    simp

open Bornology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ] {s : Set E}

/-- A convex set with nonempty interior has finite Haar measure if and only if it is bounded.
The interior hypothesis is essential: an unbounded proper subspace has zero ambient measure. -/
theorem isBounded_iff_measure_ne_top_of_convex (hs : Convex ℝ s)
    (hi : (interior s).Nonempty) : IsBounded s ↔ μ s ≠ ∞ := by
  first
  | refine ⟨fun hb ↦ hb.measure_lt_top.ne, fun hfin ↦ ?_⟩
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact (Set.toFinite s).isBounded
    obtain ⟨x, hx⟩ := hi
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    have hunit : 0 < (μ (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_ne_top
    have hcoeff : 0 < r ^ (finrank ℝ E - 1) * (μ (ball (0 : E) 1)).toReal :=
      mul_pos (pow_pos hr _) hunit
    refine (isBounded_iff_subset_closedBall x).2
      ⟨(2 ^ (finrank ℝ E + 1) * (μ s).toReal) /
        (r ^ (finrank ℝ E - 1) * (μ (ball (0 : E) 1)).toReal), fun y hy ↦ ?_⟩
    rw [mem_closedBall, le_div_iff₀ hcoeff]
    have h := ENNReal.toReal_mono (by finiteness :
        (2 : ℝ≥0∞) ^ (finrank ℝ E + 1) * μ s ≠ ∞)
      (hs.ofReal_dist_mul_pow_mul_addHaar_ball_le hr hball hy)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal,
      dist_nonneg, le_of_lt hr, mul_assoc] using h

/-- Every positive finite-measure set that agrees almost everywhere with a convex set
has a compact convex representative with nonempty interior. In particular, this applies
to convex sets themselves. Equality is with respect to the given additive Haar measure. -/
theorem exists_isCompact_convex_ae_eq (hpos : 0 < μ s) (hfin : μ s ≠ ∞)
    (hc : ∃ C : Set E, Convex ℝ C ∧ s =ᵐ[μ] C) :
    ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ s =ᵐ[μ] K := by
  first
  | obtain ⟨C, hC, heq⟩ := hc
    have hvol : μ C = μ s := (measure_congr heq).symm
    have hi : (interior C).Nonempty := by
      by_contra hempty
      have hz : μ C = 0 := by
        rw [← measure_interior_of_null_frontier (hC.addHaar_frontier μ),
          Set.not_nonempty_iff_eq_empty.1 hempty, measure_empty]
      exact (hpos.ne' (hvol.symm.trans hz))
    have hb := (isBounded_iff_measure_ne_top_of_convex μ hC hi).2 (hvol.trans_ne hfin)
    exact ⟨closure C, isCompact_of_isClosed_isBounded isClosed_closure hb.closure, hC.closure,
      hi.mono (interior_mono subset_closure),
      heq.trans (closure_ae_eq_of_null_frontier (hC.addHaar_frontier μ)).symm⟩

end MeasureTheory.Measure
end -- closes the original EOF section from source line 50
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Convex/Measure.lean -/

/- BEGIN SOURCE: TauCeti/Data/List/PermanencesMinusVariations.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Permanences minus variations with zero gaps

`List.permanencesMinusVariations` is the integer-valued sign statistic used in
signed subresultant formulas for Cauchy indices. Leading and trailing zeros are
ignored. Two consecutive nonzero entries with `k` intervening zeros contribute
`(-1) ^ (Nat.choose k 2) * sign(a) * sign(b)` when `k` is even, and zero otherwise.
In particular, interior zeros cannot simply be deleted.

The zero-gap recursion characterizes the statistic, and sign-preserving and
sign-reversing maps preserve it; in particular, so does scaling every entry by a
nonzero constant. For a list without zeros it is the number of
adjacent pairs minus twice Mathlib's `List.signVariations`.

## References

S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*,
second edition, Chapter 4 (permanences minus variations of signed subresultants).
-/

public section

namespace TauCeti

private def gapWeight (k : ℕ) : ℤ :=
  if Even k then (-1) ^ (Nat.choose k 2) else 0

private def pmvAux (a : SignType) (k : ℕ) : List SignType → ℤ
  | [] => 0
  | b :: l => if b = 0 then pmvAux a (k + 1) l
    else gapWeight k * (a : ℤ) * (b : ℤ) + pmvAux b 0 l

private theorem pmvAux_zero (k : ℕ) (l : List SignType) :
    pmvAux 0 k l = pmvAux 0 0 l := by
  induction l generalizing k with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = 0
    · simp [pmvAux, hb, ih]
    · simp [pmvAux, hb]

private theorem pmvAux_replicate (a : SignType) (k n : ℕ) :
    pmvAux a k (List.replicate n 0) = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pmvAux, ih]

private theorem pmvAux_replicate_append (a : SignType) (k n : ℕ) (l : List SignType) :
    pmvAux a k (List.replicate n 0 ++ l) = pmvAux a (k + n) l := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, pmvAux, ite_true, ih]
    exact congrArg (fun t => pmvAux a t l) (by omega)

/-- Sum over consecutive nonzero entries, retaining the parity and length of
each intervening zero gap. Leading and trailing zeros contribute nothing. -/
def _root_.List.permanencesMinusVariations {R : Type*} [Zero R] [LinearOrder R]
    (l : List R) : ℤ := pmvAux 0 0 (l.map SignType.sign)

variable {R S : Type*} [Zero R] [LinearOrder R] [Zero S] [LinearOrder S]

@[simp] theorem _root_.List.permanencesMinusVariations_nil :
    ([] : List R).permanencesMinusVariations = 0 := (rfl)

@[simp] theorem _root_.List.permanencesMinusVariations_zero_cons (l : List R) :
    (0 :: l).permanencesMinusVariations = l.permanencesMinusVariations := by
  simp [List.permanencesMinusVariations, pmvAux, pmvAux_zero]

@[simp] theorem _root_.List.permanencesMinusVariations_singleton (a : R) :
    [a].permanencesMinusVariations = 0 := by
  simp [List.permanencesMinusVariations, pmvAux]

@[simp] theorem _root_.List.permanencesMinusVariations_replicate_zero (n : ℕ) :
    (List.replicate n (0 : R)).permanencesMinusVariations = 0 := by
  simp [List.permanencesMinusVariations, pmvAux_replicate]

/-- A prefix of zeros is ignored. -/
@[simp] theorem _root_.List.permanencesMinusVariations_replicate_zero_append
    (n : ℕ) (l : List R) :
    (List.replicate n 0 ++ l).permanencesMinusVariations =
      l.permanencesMinusVariations := by
  simp [List.permanencesMinusVariations, pmvAux_replicate_append, pmvAux_zero]

private theorem pmvAux_append_replicate (a : SignType) (k n : ℕ) (l : List SignType) :
    pmvAux a k (l ++ List.replicate n 0) = pmvAux a k l := by
  induction l generalizing a k with
  | nil => simp [pmvAux, pmvAux_replicate]
  | cons b l ih => simp [pmvAux, ih]

/-- A suffix of zeros is ignored. -/
@[simp] theorem _root_.List.permanencesMinusVariations_append_replicate_zero
    (l : List R) (n : ℕ) :
    (l ++ List.replicate n 0).permanencesMinusVariations =
      l.permanencesMinusVariations := by
  simp [List.permanencesMinusVariations, pmvAux_append_replicate]

/-- A list with only its head possibly nonzero has no adjacent nonzero pair. -/
@[simp] theorem _root_.List.permanencesMinusVariations_cons_replicate_zero
    (a : R) (n : ℕ) : (a :: List.replicate n 0).permanencesMinusVariations = 0 := by
  simpa using List.permanencesMinusVariations_append_replicate_zero [a] n

/-- Recursion across a zero gap ending at a nonzero entry. This also specifies
the sign correction for even gaps and the cancellation for odd gaps. -/
theorem _root_.List.permanencesMinusVariations_cons_replicate_zero_append
    {a b : R} (hb : b ≠ 0) (k : ℕ) (l : List R) :
    (a :: (List.replicate k 0 ++ b :: l)).permanencesMinusVariations =
      (if Even k then (-1 : ℤ) ^ (Nat.choose k 2) *
        (SignType.sign a : ℤ) * (SignType.sign b : ℤ) else 0) +
      (b :: l).permanencesMinusVariations := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [List.permanencesMinusVariations, pmvAux, ha, hb,
      pmvAux_replicate_append, gapWeight]

/-- Without an intervening zero, an adjacent pair contributes the product of
its signs. -/
theorem _root_.List.permanencesMinusVariations_cons_cons {a b : R}
    (hb : b ≠ 0) (l : List R) :
    (a :: b :: l).permanencesMinusVariations =
      (SignType.sign a : ℤ) * (SignType.sign b : ℤ) +
        (b :: l).permanencesMinusVariations := by
  simpa using List.permanencesMinusVariations_cons_replicate_zero_append hb 0 l

private theorem pmvAux_append_cons (s a : SignType) (ha : a ≠ 0) (k : ℕ)
    (l m : List SignType) :
    pmvAux s k (l ++ a :: m) = pmvAux s k (l ++ [a]) + pmvAux a 0 m := by
  induction l generalizing s k with
  | nil => simp [pmvAux, ha]
  | cons b l ih =>
    simp only [List.cons_append, pmvAux, ih]
    split_ifs <;> omega

/-- Joining two blocks whose boundary entries are nonzero adds precisely the
contribution of the intervening zero gap to their separate statistics. -/
theorem _root_.List.permanencesMinusVariations_append_replicate_zero_cons
    (l m : List R) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ) :
    (l ++ a :: (List.replicate k 0 ++ b :: m)).permanencesMinusVariations =
      (l ++ [a]).permanencesMinusVariations +
        (if Even k then (-1 : ℤ) ^ (Nat.choose k 2) *
          (SignType.sign a : ℤ) * (SignType.sign b : ℤ) else 0) +
        (b :: m).permanencesMinusVariations := by
  simp only [List.permanencesMinusVariations, List.map_append, List.map_cons,
    List.map_replicate, sign_zero, List.map_nil]
  rw [pmvAux_append_cons _ _ (sign_ne_zero.mpr ha)]
  simp [pmvAux_replicate_append, pmvAux, hb, gapWeight, add_assoc]

/-- The statistic depends only on the ordered list of signs, including zeros. -/
theorem _root_.List.permanencesMinusVariations_congr {l : List R} {m : List S}
    (h : l.map SignType.sign = m.map SignType.sign) :
    l.permanencesMinusVariations = m.permanencesMinusVariations := by
  simp only [List.permanencesMinusVariations, h]

/-- Sign-preserving maps preserve permanences minus variations. -/
theorem _root_.List.permanencesMinusVariations_map {f : R → S}
    (hf : ∀ x, SignType.sign (f x) = SignType.sign x) (l : List R) :
    (l.map f).permanencesMinusVariations = l.permanencesMinusVariations := by
  apply List.permanencesMinusVariations_congr
  simp only [List.map_map]
  exact List.map_congr_left fun x _ => hf x

@[simp] theorem _root_.List.permanencesMinusVariations_map_sign (l : List R) :
    (l.map SignType.sign).permanencesMinusVariations = l.permanencesMinusVariations := by
  apply List.permanencesMinusVariations_map
  intro x
  cases SignType.sign x <;> decide

private theorem pmvAux_neg (a : SignType) (k : ℕ) (l : List SignType) :
    pmvAux (-a) k (l.map (- ·)) = pmvAux a k l := by
  induction l generalizing a k with
  | nil => rfl
  | cons b l ih => simp [pmvAux, ih]

/-- Reversing every sign preserves the products of consecutive nonzero signs. -/
theorem _root_.List.permanencesMinusVariations_map_of_sign_eq_neg {f : R → S}
    (hf : ∀ x, SignType.sign (f x) = -SignType.sign x) (l : List R) :
    (l.map f).permanencesMinusVariations = l.permanencesMinusVariations := by
  have h : (l.map f).map SignType.sign = (l.map SignType.sign).map (- ·) := by
    simp only [List.map_map]
    exact List.map_congr_left fun x _ => hf x
  simp only [List.permanencesMinusVariations, h]
  simpa using pmvAux_neg 0 0 (l.map SignType.sign)

/-- Multiplying every entry by a nonzero constant preserves permanences minus
variations. -/
@[simp] theorem _root_.List.permanencesMinusVariations_map_mul_left {K : Type*} [Ring K]
    [LinearOrder K] [IsStrictOrderedRing K] {c : K} (hc : c ≠ 0) (l : List K) :
    (l.map (c * ·)).permanencesMinusVariations = l.permanencesMinusVariations := by
  rcases hc.lt_or_gt with hc | hc
  · exact List.permanencesMinusVariations_map_of_sign_eq_neg
      (fun x => by simp [sign_mul, sign_neg hc]) l
  · exact List.permanencesMinusVariations_map (fun x => by simp [sign_mul, sign_pos hc]) l

/-- On a list with no zeros, permanences minus variations is the number of
adjacent pairs minus twice the number of sign changes. -/
theorem _root_.List.permanencesMinusVariations_eq_length_sub_two_mul_signVariations
    (l : List R) (h : ∀ a ∈ l, a ≠ 0) :
    l.permanencesMinusVariations = ((l.length - 1 : ℕ) : ℤ) - 2 * l.signVariations := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have ha := h a (by simp)
      have hb := h b (by simp)
      have ht : ∀ x ∈ b :: l, x ≠ 0 := fun x hx => h x (by simp [hx])
      rw [List.permanencesMinusVariations_cons_cons hb,
        List.signVariations_cons_cons_of_ne_zero _ ha hb, ih ht]
      have hs : (SignType.sign a : ℤ) * (SignType.sign b : ℤ) =
          1 - 2 * (if SignType.sign a = SignType.sign b then (0 : ℤ) else 1) := by
        have ha' := sign_ne_zero.mpr ha
        have hb' := sign_ne_zero.mpr hb
        revert ha' hb'
        cases SignType.sign a <;> cases SignType.sign b <;> decide
      simp only [hs, List.length_cons, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one, Nat.cast_ite, Nat.cast_zero]
      omega

end TauCeti
end -- closes the original EOF section from source line 30
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/List/PermanencesMinusVariations.lean -/

/- BEGIN SOURCE: TauCeti/Data/Set/Lattice.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Sets cut out by conditions on a tuple of values

A set defined by a condition `Φ` on the tuple of values of a family of functions is the union,
over the tuples satisfying `Φ`, of the fibres of the family over those tuples.

## Main results

* `TauCeti.setOf_apply_eq_biUnion_iInter`:
  `{x | Φ (g · x)} = ⋃ ε ∈ {ε | Φ ε}, ⋂ i, {x | g i x = ε i}`.
-/

public section

open Set

namespace TauCeti

/-- The set of points where a family of functions `g i` satisfies a condition `Φ` on its tuple of
values is the union, over the tuples `ε` satisfying `Φ`, of the sets where `g i = ε i` for all
`i`. -/
theorem setOf_apply_eq_biUnion_iInter {α β ι : Type*} (g : ι → α → β) (Φ : (ι → β) → Prop) :
    {x | Φ fun i => g i x} = ⋃ ε ∈ {ε | Φ ε}, ⋂ i, {x | g i x = ε i} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨ε, hε, h⟩ => (funext h).symm ▸ hε⟩

end TauCeti
end -- closes the original EOF section from source line 22
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/Set/Lattice.lean -/

/- BEGIN SOURCE: TauCeti/MeasureTheory/SetAlgebra.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Algebras of sets generated by sign conditions

Given a class of functions `α → R`, consider the algebra of sets generated by their zero sets
`{x | f x = 0}` and positivity sets `{x | 0 < f x}`. Every member of it is described by a condition
on the signs of finitely many functions of the class.

## Main results

* `TauCeti.exists_eq_setOf_sign_of_mem_generateSetAlgebra`: the sign-condition normal form.
* `MeasureTheory.IsSetAlgebra.preimage`: the sets whose preimages under a fixed map lie in an
  algebra of sets form an algebra of sets.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- **Sign-condition normal form.** Every member of the algebra of sets generated by the zero sets
and the positivity sets of the functions `f : α → R` satisfying `P` is described by a condition on
the signs of finitely many functions satisfying `P`. -/
theorem exists_eq_setOf_sign_of_mem_generateSetAlgebra {α R : Type*} [Zero R] [LinearOrder R]
    {P : (α → R) → Prop} {t : Set α}
    (ht : t ∈ generateSetAlgebra ({t | ∃ f, P f ∧ t = {x | f x = 0}} ∪
      {t | ∃ f, P f ∧ t = {x | 0 < f x}})) :
    ∃ (m : ℕ) (f : Fin m → α → R), (∀ i, P (f i)) ∧
      ∃ Φ : (Fin m → SignType) → Prop, t = {x | Φ fun i => SignType.sign (f i x)} := by
  induction ht using generateSetAlgebra_induction with
  | base u hu =>
    rcases hu with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
    · exact ⟨1, fun _ => f, fun _ => hf, fun ε => ε 0 = 0, by simp⟩
    · exact ⟨1, fun _ => f, fun _ => hf, fun ε => ε 0 = 1, by simp [sign_eq_one_iff]⟩
  | empty => exact ⟨0, Fin.elim0, fun i => i.elim0, fun _ => False, by simp⟩
  | compl u _ ih =>
    obtain ⟨m, f, hf, Φ, rfl⟩ := ih
    exact ⟨m, f, hf, fun ε => ¬Φ ε, compl_ofPred _⟩
  | union u v _ _ ihu ihv =>
    obtain ⟨m, f, hf, Φ, rfl⟩ := ihu
    obtain ⟨m', f', hf', Φ', rfl⟩ := ihv
    refine ⟨m + m', Fin.append f f', Fin.addCases (by simpa using hf) (by simpa using hf'),
      fun ε => Φ (fun i => ε (Fin.castAdd m' i)) ∨ Φ' (fun i => ε (Fin.natAdd m i)), ?_⟩
    ext x
    simp

end TauCeti

namespace MeasureTheory.IsSetAlgebra

/-- The sets whose preimages under a map `g` lie in an algebra of sets form an algebra of sets.
Combined with `IsSetAlgebra.generateSetAlgebra_subset`, this shows that a preimage of a member of
a generated algebra lies in a given algebra once the preimages of the generators do. -/
theorem preimage {α β : Type*} {𝒜 : Set (Set β)} (h𝒜 : IsSetAlgebra 𝒜) (g : β → α) :
    IsSetAlgebra {t : Set α | g ⁻¹' t ∈ 𝒜} where
  empty_mem := h𝒜.empty_mem
  compl_mem _ ht := h𝒜.compl_mem ht
  union_mem _ _ ht ht' := h𝒜.union_mem ht ht'

end MeasureTheory.IsSetAlgebra
end -- closes the original EOF section from source line 25
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/MeasureTheory/SetAlgebra.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Semialgebraic sets

A subset of `σ → R`, for a commutative ring `R` with a chosen linear order, is *semialgebraic* when
it is a finite Boolean combination of polynomial zero sets `{x | p(x) = 0}` and positivity sets
`{x | 0 < p(x)}`. We define `TauCeti.IsSemialgebraic` as membership in the algebra of sets
(`MeasureTheory.generateSetAlgebra`) generated by these basic sets. This is the intrinsic,
quantifier-free definition. When `R` is a real closed field, closure under coordinate projection is
the Tarski–Seidenberg theorem, a consequence of cylindrical algebraic decomposition; projection
closure is not built into the definition.

Every closure property proved here follows directly from the definition:

* the Boolean operations, including finite unions and intersections;
* every polynomial sign condition, such as `{x | p(x) ≤ q(x)}` or `{x | sign p(x) = ε}`;
* any condition on the signs of finitely many polynomials
  (`TauCeti.isSemialgebraic_setOf_sign_eval`), in particular a prescribed permanences minus
  variations of their values (`TauCeti.isSemialgebraic_setOf_permanencesMinusVariations_eval`);
* the vanishing of a prescribed set of coefficients of a polynomial family
  `P : Polynomial (MvPolynomial σ R)` (`TauCeti.isSemialgebraic_setOf_forall_coeff_eq_zero`);
* inverse images under polynomial maps (`TauCeti.IsSemialgebraic.preimage_eval`), and hence
  under changes of coordinates, in particular coordinate permutations;
* products, in the form `σ ⊕ τ → R` and in the form `Fin (m + n) → R`;
* the sections `{x : Fin n → R | Fin.cons t x ∈ s}` and `{y : Fin 1 → R | Fin.cons (y 0) x ∈ s}`
  of a subset of `Fin (n + 1) → R`, which are the horizontal and vertical slices of a cylinder
  over `Fin n → R` with distinguished coordinate `0`; the vertical slice is a subset of
  `Fin 1 → R`, the one-coordinate space of the definition.

Conversely, every semialgebraic set is described by a condition on the signs of finitely many
polynomials (`TauCeti.IsSemialgebraic.exists_eq_setOf_sign_eval`), and so membership in it depends
on only finitely many coordinates (`TauCeti.IsSemialgebraic.exists_finset_mem_iff_of_eqOn`).

Closure under projection is recorded as the property `TauCeti.HasSemialgebraicProjections R` of the
ordered ring `R`, with field `TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail`.
Its consequences, such as quantifier elimination and the image and composition laws of
semialgebraic functions, are stated under this assumption.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Chapter 2, for semi-algebraic sets.

The generated algebra of sets is Mathlib's `MeasureTheory.generateSetAlgebra`, from
`Mathlib/MeasureTheory/SetAlgebra.lean` by Etienne Marion.
-/

public section

open MvPolynomial MeasureTheory Set

namespace TauCeti

variable {σ τ R : Type*} [CommRing R] [LinearOrder R]

/-- A set `s ⊆ σ → R` is *semialgebraic* if it belongs to the algebra of sets (closed under
complements and finite unions) generated by the polynomial zero sets `{x | p(x) = 0}` and the
positivity sets `{x | 0 < p(x)}`, for `p : MvPolynomial σ R`. -/
def IsSemialgebraic (s : Set (σ → R)) : Prop :=
  s ∈ generateSetAlgebra
    (range (fun p : MvPolynomial σ R => {x | eval x p = 0}) ∪
      range (fun p : MvPolynomial σ R => {x | 0 < eval x p}))

/-- A set is semialgebraic if and only if it belongs to the algebra of sets generated by the
polynomial zero sets and the polynomial positivity sets. -/
theorem isSemialgebraic_def {s : Set (σ → R)} :
    IsSemialgebraic s ↔ s ∈ generateSetAlgebra
      (range (fun p : MvPolynomial σ R => {x | eval x p = 0}) ∪
        range (fun p : MvPolynomial σ R => {x | 0 < eval x p})) :=
  Iff.rfl

/-- The zero set of a polynomial is semialgebraic. -/
theorem isSemialgebraic_eval_eq_zero (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p = 0} :=
  self_subset_generateSetAlgebra (Or.inl ⟨p, rfl⟩)

/-- The positivity set of a polynomial is semialgebraic. -/
theorem isSemialgebraic_eval_pos (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | 0 < eval x p} :=
  self_subset_generateSetAlgebra (Or.inr ⟨p, rfl⟩)

/-- The semialgebraic sets form an algebra of sets. -/
theorem isSetAlgebra_setOf_isSemialgebraic :
    IsSetAlgebra {s : Set (σ → R) | IsSemialgebraic s} :=
  isSetAlgebra_generateSetAlgebra

/-- The semialgebraic sets form the smallest algebra of sets containing every polynomial zero set
and every polynomial positivity set. -/
theorem setOf_isSemialgebraic_subset {ℬ : Set (Set (σ → R))} (hℬ : IsSetAlgebra ℬ)
    (eq_zero : ∀ p : MvPolynomial σ R, {x | eval x p = 0} ∈ ℬ)
    (pos : ∀ p : MvPolynomial σ R, {x | 0 < eval x p} ∈ ℬ) :
    {s : Set (σ → R) | IsSemialgebraic s} ⊆ ℬ :=
  hℬ.generateSetAlgebra_subset <| union_subset (range_subset_iff.2 eq_zero)
    (range_subset_iff.2 pos)

/-- Induction principle for semialgebraic sets: a property of sets that holds for polynomial zero
sets, polynomial positivity sets and the empty set, and is preserved by complements and binary
unions, holds for every semialgebraic set. -/
@[elab_as_elim]
theorem IsSemialgebraic.induction {motive : Set (σ → R) → Prop}
    (eq_zero : ∀ p : MvPolynomial σ R, motive {x | eval x p = 0})
    (pos : ∀ p : MvPolynomial σ R, motive {x | 0 < eval x p})
    (empty : motive ∅) (compl : ∀ s, IsSemialgebraic s → motive s → motive sᶜ)
    (union : ∀ s t, IsSemialgebraic s → IsSemialgebraic t → motive s → motive t →
      motive (s ∪ t))
    {s : Set (σ → R)} (hs : IsSemialgebraic s) : motive s := by
  induction hs using generateSetAlgebra_induction with
  | base u hu => rcases hu with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> simp only [eq_zero, pos]
  | empty => exact empty
  | compl u hu ih => exact compl u hu ih
  | union u v hu hv ihu ihv => exact union u v hu hv ihu ihv

/-! ### Boolean operations -/

/-- The empty set is semialgebraic. -/
@[simp]
theorem isSemialgebraic_empty : IsSemialgebraic (∅ : Set (σ → R)) :=
  isSetAlgebra_setOf_isSemialgebraic.empty_mem

/-- The whole space is semialgebraic. -/
@[simp]
theorem isSemialgebraic_univ : IsSemialgebraic (univ : Set (σ → R)) :=
  isSetAlgebra_setOf_isSemialgebraic.univ_mem

/-- The complement of a semialgebraic set is semialgebraic. -/
theorem IsSemialgebraic.compl {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic sᶜ :=
  isSetAlgebra_setOf_isSemialgebraic.compl_mem hs

/-- A set whose complement is semialgebraic is semialgebraic. -/
theorem IsSemialgebraic.of_compl {s : Set (σ → R)} (hs : IsSemialgebraic sᶜ) :
    IsSemialgebraic s :=
  compl_compl s ▸ hs.compl

/-- The complement of a set is semialgebraic if and only if the set is. -/
@[simp]
theorem isSemialgebraic_compl_iff {s : Set (σ → R)} :
    IsSemialgebraic sᶜ ↔ IsSemialgebraic s :=
  ⟨.of_compl, .compl⟩

/-- The union of two semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.union {s t : Set (σ → R)} (hs : IsSemialgebraic s)
    (ht : IsSemialgebraic t) : IsSemialgebraic (s ∪ t) :=
  isSetAlgebra_setOf_isSemialgebraic.union_mem hs ht

/-- The intersection of two semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.inter {s t : Set (σ → R)} (hs : IsSemialgebraic s)
    (ht : IsSemialgebraic t) : IsSemialgebraic (s ∩ t) :=
  isSetAlgebra_setOf_isSemialgebraic.inter_mem hs ht

/-- The difference of two semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.sdiff {s t : Set (σ → R)} (hs : IsSemialgebraic s)
    (ht : IsSemialgebraic t) : IsSemialgebraic (s \ t) :=
  isSetAlgebra_setOf_isSemialgebraic.sdiff_mem hs ht

/-- A finite union of semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.biUnion {ι : Type*} {S : Set ι} (hS : S.Finite)
    {s : ι → Set (σ → R)} (hs : ∀ i ∈ S, IsSemialgebraic (s i)) :
    IsSemialgebraic (⋃ i ∈ S, s i) := by
  simpa using isSetAlgebra_setOf_isSemialgebraic.biUnion_mem hS.toFinset (by simpa using hs)

/-- A finite intersection of semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.biInter {ι : Type*} {S : Set ι} (hS : S.Finite)
    {s : ι → Set (σ → R)} (hs : ∀ i ∈ S, IsSemialgebraic (s i)) :
    IsSemialgebraic (⋂ i ∈ S, s i) := by
  simpa using isSetAlgebra_setOf_isSemialgebraic.biInter_mem hS.toFinset (by simpa using hs)

/-- A union of finitely many semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.iUnion {ι : Type*} [Finite ι] {s : ι → Set (σ → R)}
    (hs : ∀ i, IsSemialgebraic (s i)) : IsSemialgebraic (⋃ i, s i) := by
  simpa using IsSemialgebraic.biUnion finite_univ fun i _ => hs i

/-- An intersection of finitely many semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraic.iInter {ι : Type*} [Finite ι] {s : ι → Set (σ → R)}
    (hs : ∀ i, IsSemialgebraic (s i)) : IsSemialgebraic (⋂ i, s i) := by
  simpa using IsSemialgebraic.biInter finite_univ fun i _ => hs i

/-! ### Polynomial sign conditions -/

/-- The set where a polynomial does not vanish is semialgebraic. -/
theorem isSemialgebraic_eval_ne_zero (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p ≠ 0} := by
  simpa only [compl_ofPred] using (isSemialgebraic_eval_eq_zero p).compl

/-- The set where two polynomials agree is semialgebraic. -/
theorem isSemialgebraic_eval_eq (p q : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p = eval x q} := by
  simpa [sub_eq_zero] using isSemialgebraic_eval_eq_zero (p - q)

/-- The set where a polynomial is nonpositive is semialgebraic. -/
theorem isSemialgebraic_eval_nonpos (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p ≤ 0} := by
  simpa only [compl_ofPred, not_lt] using (isSemialgebraic_eval_pos p).compl

/-- The set where a polynomial is negative is semialgebraic. -/
theorem isSemialgebraic_eval_neg (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p < 0} := by
  convert ((isSemialgebraic_eval_eq_zero p).union (isSemialgebraic_eval_pos p)).compl using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or, not_lt]
  rw [lt_iff_le_and_ne]
  exact and_comm

/-- The set where a polynomial is nonnegative is semialgebraic. -/
theorem isSemialgebraic_eval_nonneg (p : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | 0 ≤ eval x p} := by
  simpa only [compl_ofPred, not_lt] using (isSemialgebraic_eval_neg p).compl

/-- The set where one polynomial is less than another is semialgebraic. -/
theorem isSemialgebraic_eval_lt [IsOrderedAddMonoid R] (p q : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p < eval x q} := by
  simpa using isSemialgebraic_eval_pos (q - p)

/-- The set where one polynomial is at most another is semialgebraic. -/
theorem isSemialgebraic_eval_le [IsOrderedAddMonoid R] (p q : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R | eval x p ≤ eval x q} := by
  simpa only [compl_ofPred, not_lt] using (isSemialgebraic_eval_lt q p).compl

/-- The set where a polynomial has a prescribed sign is semialgebraic. -/
theorem isSemialgebraic_sign_eval_eq (p : MvPolynomial σ R) (ε : SignType) :
    IsSemialgebraic {x : σ → R | SignType.sign (eval x p) = ε} := by
  rcases ε with _ | _ | _
  · simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using isSemialgebraic_eval_eq_zero p
  · simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] using isSemialgebraic_eval_neg p
  · simpa only [SignType.pos_eq_one, sign_eq_one_iff] using isSemialgebraic_eval_pos p

/-- A sign condition on finitely many polynomials defines a semialgebraic set: membership may
depend in any way on the signs of their values. -/
theorem isSemialgebraic_setOf_sign_eval {ι : Type*} [Finite ι] (p : ι → MvPolynomial σ R)
    (Φ : (ι → SignType) → Prop) :
    IsSemialgebraic {x : σ → R | Φ fun i => SignType.sign (eval x (p i))} := by
  rw [setOf_apply_eq_biUnion_iInter (fun i x => SignType.sign (eval x (p i)))]
  exact .biUnion (toFinite _) fun ε _ => .iInter fun i => isSemialgebraic_sign_eval_eq _ _

/-- A condition on the permanences minus variations of the values of finitely many polynomials
defines a semialgebraic set, since the statistic depends only on the signs of the values. -/
theorem isSemialgebraic_setOf_permanencesMinusVariations_eval
    (l : List (MvPolynomial σ R)) (c : ℤ) :
    IsSemialgebraic {x : σ → R | (l.map (eval x)).permanencesMinusVariations = c} := by
  have h (x : σ → R) : (l.map (eval x)).permanencesMinusVariations =
      (List.ofFn fun i : Fin l.length =>
        SignType.sign (eval x l[i])).permanencesMinusVariations := by
    rw [← List.permanencesMinusVariations_map_sign, List.map_map]
    exact congrArg List.permanencesMinusVariations (List.ofFn_getElem_eq_map l _).symm
  simpa only [h] using isSemialgebraic_setOf_sign_eval (fun i : Fin l.length => l[i])
    fun ε => (List.ofFn ε).permanencesMinusVariations = c

/-- The parameters at which the coefficients of `P` of index in `s` all vanish form a
semialgebraic set. -/
theorem isSemialgebraic_setOf_forall_coeff_eq_zero (P : Polynomial (MvPolynomial σ R))
    (s : Set ℕ) :
    IsSemialgebraic {x : σ → R | ∀ n ∈ s, eval x (P.coeff n) = 0} := by
  have : {x : σ → R | ∀ n ∈ s, eval x (P.coeff n) = 0} =
      ⋂ n ∈ s ∩ P.support, {x | eval x (P.coeff n) = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, Finset.mem_coe]
    refine ⟨fun h n hn => h n hn.1, fun h n hn => ?_⟩
    by_cases hP : n ∈ P.support
    · exact h n ⟨hn, hP⟩
    · rw [Polynomial.notMem_support_iff.mp hP, map_zero]
  rw [this]
  exact .biInter (P.support.finite_toSet.inter_of_right s) fun n _ =>
    isSemialgebraic_eval_eq_zero _

/-! ### Finite sets -/

/-- In finitely many coordinates, a point is semialgebraic. -/
theorem isSemialgebraic_singleton [Finite σ] (a : σ → R) :
    IsSemialgebraic ({a} : Set (σ → R)) := by
  have : ({a} : Set (σ → R)) = ⋂ i, {x | eval x (X i - C (a i)) = 0} := by
    ext x
    simp [funext_iff, sub_eq_zero]
  rw [this]
  exact .iInter fun i => isSemialgebraic_eval_eq_zero _

/-- In finitely many coordinates, a finite set is semialgebraic. -/
theorem _root_.Set.Finite.isSemialgebraic [Finite σ] {s : Set (σ → R)} (hs : s.Finite) :
    IsSemialgebraic s := by
  simpa using IsSemialgebraic.biUnion hs fun a _ => isSemialgebraic_singleton a

/-! ### Inverse images and products -/

/-- The inverse image of a semialgebraic set under a polynomial map is semialgebraic. -/
theorem IsSemialgebraic.preimage_eval {s : Set (τ → R)} (hs : IsSemialgebraic s)
    (f : τ → MvPolynomial σ R) :
    IsSemialgebraic ((fun x i => eval x (f i)) ⁻¹' s) := by
  have hbind (x : σ → R) (p : MvPolynomial τ R) :
      eval (fun i => eval x (f i)) p = eval x (bind₁ f p) := by
    simp only [← coe_aeval_eq_eval]
    exact (aeval_bind₁ x f p).symm
  refine setOf_isSemialgebraic_subset (ℬ := {t | IsSemialgebraic ((fun x i => eval x (f i)) ⁻¹' t)})
    ⟨by simp, fun t ht => ?_, fun t u ht hu => ?_⟩ (fun p => ?_) (fun p => ?_) hs
  · simpa using ht.compl
  · simpa using ht.union hu
  · simpa [hbind] using isSemialgebraic_eval_eq_zero (bind₁ f p)
  · simpa [hbind] using isSemialgebraic_eval_pos (bind₁ f p)

/-- The inverse image of a semialgebraic set under a change of coordinates `x ↦ x ∘ f` is
semialgebraic. -/
theorem IsSemialgebraic.preimage_comp {s : Set (τ → R)} (hs : IsSemialgebraic s) (f : τ → σ) :
    IsSemialgebraic ((fun x : σ → R => x ∘ f) ⁻¹' s) := by
  simpa [Function.comp_def] using hs.preimage_eval fun i => X (f i)

/-- Semialgebraicity is invariant under a bijective change of coordinates, such as a coordinate
permutation. -/
@[simp]
theorem isSemialgebraic_preimage_comp_equiv {s : Set (τ → R)} (e : τ ≃ σ) :
    IsSemialgebraic ((fun x : σ → R => x ∘ e) ⁻¹' s) ↔ IsSemialgebraic s := by
  refine ⟨fun hs => ?_, fun hs => hs.preimage_comp e⟩
  convert hs.preimage_comp e.symm
  ext x
  simp [Function.comp_def]

/-- The product of semialgebraic sets, as a subset of `σ ⊕ τ → R`, is semialgebraic. -/
theorem IsSemialgebraic.preimage_sumArrowEquivProdArrow_prod {s : Set (σ → R)}
    {t : Set (τ → R)} (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s ×ˢ t) :=
  (hs.preimage_comp Sum.inl).inter (ht.preimage_comp Sum.inr)

/-- The product of semialgebraic sets, as a subset of `Fin (m + n) → R`, is semialgebraic. -/
theorem IsSemialgebraic.image_appendEquiv_prod {m n : ℕ} {s : Set (Fin m → R)}
    {t : Set (Fin n → R)} (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    IsSemialgebraic (Fin.appendEquiv m n '' s ×ˢ t) := by
  rw [Equiv.image_eq_preimage_symm]
  exact (hs.preimage_comp (Fin.castAdd n)).inter (ht.preimage_comp (Fin.natAdd m))

/-- The cylinder `Fin.tail ⁻¹' s` over a semialgebraic subset `s` of `Fin n → R`, with
distinguished coordinate `0`, is semialgebraic. -/
theorem IsSemialgebraic.preimage_tail {n : ℕ} {s : Set (Fin n → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic (Fin.tail ⁻¹' s : Set (Fin (n + 1) → R)) :=
  hs.preimage_comp Fin.succ

/-- The horizontal section at height `t` of a semialgebraic subset of `Fin (n + 1) → R`, whose
distinguished coordinate is `0`, is semialgebraic. -/
theorem IsSemialgebraic.preimage_cons_left {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : IsSemialgebraic s) (t : R) :
    IsSemialgebraic {x : Fin n → R | Fin.cons t x ∈ s} := by
  have hf : (fun x i => eval x ((Fin.cons (C t) X : Fin (n + 1) → MvPolynomial (Fin n) R) i)) =
      fun x : Fin n → R => (Fin.cons t x : Fin (n + 1) → R) := by
    funext x i
    cases i using Fin.cases <;> simp
  have h := hs.preimage_eval (Fin.cons (C t) X : Fin (n + 1) → MvPolynomial (Fin n) R)
  rw [hf] at h
  exact h

/-- The vertical section over a base point `x` of a semialgebraic subset of `Fin (n + 1) → R`,
whose distinguished coordinate is `0`, is semialgebraic as a subset of `Fin 1 → R`. -/
theorem IsSemialgebraic.preimage_cons_right {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : IsSemialgebraic s) (x : Fin n → R) :
    IsSemialgebraic {y : Fin 1 → R | Fin.cons (y 0) x ∈ s} := by
  have hf : (fun y i => eval y
      ((Fin.cons (X 0) fun j => C (x j) : Fin (n + 1) → MvPolynomial (Fin 1) R) i)) =
      fun y : Fin 1 → R => (Fin.cons (y 0) x : Fin (n + 1) → R) := by
    funext y i
    cases i using Fin.cases <;> simp
  have h := hs.preimage_eval
    (Fin.cons (X 0) fun j => C (x j) : Fin (n + 1) → MvPolynomial (Fin 1) R)
  rw [hf] at h
  exact h

/-! ### Sign-condition normal form -/

/-- **Sign-condition normal form.** Every semialgebraic set is described by a condition on the
signs of finitely many polynomials. -/
theorem IsSemialgebraic.exists_eq_setOf_sign_eval {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial σ R) (Φ : (Fin m → SignType) → Prop),
      s = {x | Φ fun i => SignType.sign (eval x (p i))} := by
  obtain ⟨m, f, hf, Φ, rfl⟩ := exists_eq_setOf_sign_of_mem_generateSetAlgebra
    (P := fun f : (σ → R) → R => ∃ p, f = fun x => eval x p) <| generateSetAlgebra_mono
      (union_subset_union (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)
        (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)) hs
  choose p hp using hf
  exact ⟨m, p, Φ, by simp only [hp]⟩

/-- **Finitely many coordinates.** Membership in a semialgebraic set depends on only finitely
many coordinates: those of the variables of the polynomials describing it. -/
theorem IsSemialgebraic.exists_finset_mem_iff_of_eqOn {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    ∃ F : Finset σ, ∀ x y : σ → R, EqOn x y F → (x ∈ s ↔ y ∈ s) := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  refine ⟨Finset.univ.biUnion fun i => (p i).vars, fun x y hxy => ?_⟩
  have h (i : Fin m) : eval x (p i) = eval y (p i) :=
    eval₂Hom_congr' rfl (fun j hj _ => hxy (by simpa using ⟨i, hj⟩)) rfl
  simp [h]

/-! ### Projection closure -/

variable (R) in
/-- Semialgebraic subsets of the coordinate spaces over `R` *have semialgebraic projections* if,
for every `n`, forgetting the coordinate `0` (`Fin.tail`) maps semialgebraic subsets of
`Fin (n + 1) → R` to semialgebraic subsets of `Fin n → R`. For `R = ℝ` this is the
Tarski–Seidenberg theorem, proved by cylindrical algebraic decomposition in
`TauCeti.Geometry.RealAlgebraic.CAD.Existence`. It fails for some ordered fields: over `ℚ`,
forgetting `t` maps the parabola `{(t, x) | t ^ 2 = x}` to the set of rational squares, which is
dense and codense in the positive rationals and so is not semialgebraic. -/
class HasSemialgebraicProjections : Prop where
  /-- Forgetting the coordinate `0` maps semialgebraic sets to semialgebraic sets. -/
  isSemialgebraic_image_tail {n : ℕ} {s : Set (Fin (n + 1) → R)} :
    IsSemialgebraic s → IsSemialgebraic (Fin.tail '' s)

end TauCeti
end -- closes the original EOF section from source line 64
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Basic.lean -/

/- BEGIN SOURCE: VolumePolynomials/BivariateCoordinates.lean -/
section


@[expose] public section

/-! # Faithful conversion between two polynomial representations -/

open Polynomial
open scoped Polynomial.Bivariate

namespace VolumePolynomials

/-- Coordinate zero becomes the outer variable; coordinate one the inner variable. -/
noncomputable def twoVariableEquiv :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] ℝ[X][Y] :=
  (Polynomial.Bivariate.equivMvPolynomial ℝ).symm.trans Polynomial.Bivariate.swap

theorem twoVariableEquiv_eval (p : MvPolynomial (Fin 2) ℝ) (s y : ℝ) :
    (twoVariableEquiv p).evalEval y s = MvPolynomial.eval ![s, y] p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [twoVariableEquiv, Polynomial.Bivariate.swap_C_C]
  | add p q hp hq =>
      simpa only [map_add, evalEval_add, MvPolynomial.eval_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
      rw [map_mul, evalEval_mul, MvPolynomial.eval_mul, hp]
      congr 1
      fin_cases i <;>
        simp [twoVariableEquiv,
          Polynomial.Bivariate.swap_X, Polynomial.Bivariate.swap_Y,
          evalEval_C]

/-- Swapping the two variables preserves their actual scalar evaluations. -/
theorem bivariate_eval_swap (p : ℝ[X][Y]) (s y : ℝ) :
    (Polynomial.Bivariate.swap p).evalEval s y = p.evalEval y s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, evalEval_add, hp, hq]
  | monomial n a =>
      rw [Polynomial.Bivariate.swap_monomial, evalEval_mul, evalEval_map_C,
        evalEval_C]
      simp only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C, eval_X]

/-- Substituting a polynomial into the outer variable commutes with scalar evaluation. -/
theorem bivariate_eval_polynomial (p : ℝ[X][Y]) (q : ℝ[X]) (y : ℝ) :
    (p.eval q).eval y = p.evalEval y (q.eval y) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [eval_add, evalEval_add, hp, hr]
  | monomial n a => simp only [eval_monomial, eval_mul, eval_pow, evalEval, eval_C]

end VolumePolynomials
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BivariateCoordinates.lean -/

/- BEGIN SOURCE: VolumePolynomials/LogObstruction.lean -/
section


@[expose] public section

/-!
# The analytic obstruction behind the logarithmic boundary gap

This file proves the nonalgebraicity mechanism used in Corollary 5.6 of
*Volume polynomials and the Heine–Shephard problem*. The results are about
ordinary real polynomials and their actual evaluations. No assertion about
mixed volumes or semialgebraic sets is assumed in their definitions.
-/

open Filter Polynomial Asymptotics
open scoped Topology Polynomial.Bivariate

namespace VolumePolynomials

/-- The elementary two-sided logarithmic estimates imply the two asymptotic
properties needed below. The upper constant need not be optimal. -/
theorem growth_of_two_sided_log_bounds {g : ℝ → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hbound : ∀ᶠ x in atTop, c * Real.log x ≤ g x ∧ g x ≤ C * Real.log x) :
    Tendsto g atTop atTop ∧ g =O[atTop] Real.log := by
  constructor
  · exact tendsto_atTop_mono' atTop (hbound.mono fun _ h => h.1)
      (Tendsto.const_mul_atTop hc Real.tendsto_log_atTop)
  · apply IsBigO.of_bound C
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x hx hxone
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hxone
    have hg : 0 ≤ g x := (mul_nonneg hc.le hlog).trans hx.1
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg, abs_of_nonneg hlog] using hx.2

/-- Every polynomial of a logarithmically bounded function is negligible
compared with the independent variable. -/
theorem polynomial_comp_logBound_div_tendsto_zero
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hlog : g =O[atTop] Real.log) (p : ℝ[X]) :
    Tendsto (fun x => p.eval (g x) / x) atTop (𝓝 0) := by
  have hp : p.eval =O[atTop] fun y => y ^ p.natDegree := by
    simpa using p.isBigO_atTop_of_degree_le (X ^ p.natDegree)
      (by simp)
  have hpow : (fun x => g x ^ p.natDegree) =O[atTop]
      fun x => Real.log x ^ p.natDegree := hlog.pow _
  exact (((hp.comp_tendsto hg).trans hpow).trans_isLittleO
    Real.isLittleO_pow_log_id_atTop).tendsto_div_nhds_zero

/-- Allowing polynomial dependence on `1 / x` preserves the preceding bound. -/
theorem bivariate_comp_logBound_div_tendsto_zero
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hlog : g =O[atTop] Real.log) (p : ℝ[X][Y]) :
    Tendsto (fun x => p.evalEval (g x) x⁻¹ / x) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [evalEval_add, add_div, zero_add] using hp.add hq
  | monomial n a =>
      have h := (polynomial_comp_logBound_div_tendsto_zero hg hlog a).mul
        (tendsto_inv_atTop_zero.pow n)
      simpa only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C,
        zero_mul, mul_div_right_comm] using h

/-- A nonzero polynomial evaluated along a function tending to infinity cannot
tend to zero. This also covers constant nonzero polynomials. -/
theorem polynomial_comp_not_tendsto_zero
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    {p : ℝ[X]} (hp : p ≠ 0) :
    ¬ Tendsto (fun x => p.eval (g x)) atTop (𝓝 0) := by
  intro h
  by_cases hn : p.natDegree = 0
  · have hpc : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hval : p.coeff 0 = 0 := by
      rw [hpc] at h
      simpa only [eval_C, tendsto_const_nhds_iff] using h
    exact hp (by rw [hpc, hval, C_0])
  · have habs : Tendsto (fun x => |p.eval (g x)|) atTop atTop :=
      (p.abs_tendsto_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp
        (Nat.pos_of_ne_zero hn))).comp hg
    have hzero : Tendsto (fun x => |p.eval (g x)|) atTop (𝓝 0) := by
      simpa using h.abs
    exact (not_tendsto_nhds_of_tendsto_atTop habs 0) hzero

/-- A function tending to infinity with logarithmic growth satisfies no
nonzero polynomial relation with the reciprocal independent variable.
This is the contradiction used after the lowest power of `s` is divided out
in Corollary 5.6, with `x = 1 / s`. -/
theorem no_bivariate_relation_of_logBound
    {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hlog : g =O[atTop] Real.log) {p : ℝ[X][Y]} (hp : p ≠ 0) :
    ¬ (∀ᶠ x in atTop, p.evalEval (g x) x⁻¹ = 0) := by
  intro hrel
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero] at hpq hq
  have hq0 : q.coeff 0 ≠ 0 := by
    simpa only [X_dvd_iff] using hq
  have hqrel : ∀ᶠ x in atTop, q.evalEval (g x) x⁻¹ = 0 := by
    filter_upwards [hrel, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    rw [hpq, evalEval_mul, evalEval_pow, evalEval_X] at hx
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (inv_ne_zero hxpos.ne'))
  have ht := bivariate_comp_logBound_div_tendsto_zero hg hlog q.divX
  have heq : (fun x => (q.coeff 0).eval (g x)) =ᶠ[atTop]
      (fun x => -(q.divX.evalEval (g x) x⁻¹ / x)) := by
    filter_upwards [hqrel] with x hx
    have hsplit := congrArg (fun p : ℝ[X][Y] => p.evalEval (g x) x⁻¹)
      q.X_mul_divX_add
    simp only [evalEval_add, evalEval_mul, evalEval_X, evalEval_C, hx] at hsplit
    rw [div_eq_mul_inv]
    nlinarith [hsplit]
  have hneg : Tendsto (fun x => -(q.divX.evalEval (g x) x⁻¹ / x)) atTop (𝓝 0) := by
    simpa using ht.neg
  exact polynomial_comp_not_tendsto_zero hg hq0 (hneg.congr' heq.symm)

end VolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/LogObstruction.lean -/

/- BEGIN SOURCE: VolumePolynomials/AlgebraicGerms.lean -/
section


@[expose] public section

/-!
# Algebraic closure of eventual polynomial relations

The coefficients are polynomials in an actual real-valued base function.
Germs are used only to transport Mathlib's proved closure of algebraic elements
under addition and multiplication. Every conclusion is then converted back to
an explicit nonzero real bivariate polynomial and an eventual evaluation identity.

This gives the elimination step in the logarithmic boundary argument without
assuming quantifier elimination, a Puiseux expansion, or a resultant identity.
-/

open Filter Polynomial Asymptotics
open scoped Topology Polynomial.Bivariate

namespace VolumePolynomials

/-- An actual nonzero bivariate real polynomial vanishes eventually. -/
def HasPolynomialRelation {α : Type*} (l : Filter α) (s g : α → ℝ) : Prop :=
  ∃ p : ℝ[X][Y], p ≠ 0 ∧ ∀ᶠ x in l, p.evalEval (s x) (g x) = 0

/-- Evaluation of a univariate polynomial in the base function, modulo eventual equality. -/
noncomputable def germPolynomialEvaluation {α : Type*} (l : Filter α) (s : α → ℝ) :
    ℝ[X] →+* Germ l ℝ :=
  (Germ.coeRingHom l).comp (RingHom.pi fun x => Polynomial.evalRingHom (s x))

theorem germPolynomialEvaluation_apply {α : Type*} (l : Filter α) (s : α → ℝ)
    (p : ℝ[X]) :
    germPolynomialEvaluation l s p = Germ.ofFun (fun x => p.eval (s x)) := rfl

theorem aeval_germ {α : Type*} (l : Filter α) (s g : α → ℝ) (p : ℝ[X][Y]) :
    let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
    Polynomial.aeval (Germ.ofFun g : Germ l ℝ) p =
      Germ.ofFun (fun x => p.evalEval (s x) (g x)) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  change Polynomial.aeval (Germ.ofFun g : Germ l ℝ) p =
    Germ.ofFun (fun x => p.evalEval (s x) (g x))
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, hp, hq]
      change Germ.ofFun (fun x => p.evalEval (s x) (g x) + q.evalEval (s x) (g x)) = _
      congr 1
      funext x
      simp only [evalEval_add]
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      change Germ.ofFun (fun x => a.eval (s x) * g x ^ n) =
        Germ.ofFun (fun x => (monomial n a).evalEval (s x) (g x))
      congr 1
      funext x
      simp only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C]

theorem hasPolynomialRelation_iff_isAlgebraic {α : Type*} (l : Filter α)
    (s g : α → ℝ) :
    let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
    HasPolynomialRelation l s g ↔ IsAlgebraic ℝ[X] (Germ.ofFun g : Germ l ℝ) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  constructor
  · rintro ⟨p, hp, hrel⟩
    refine ⟨p, hp, ?_⟩
    rw [aeval_germ]
    exact Germ.coe_eq.mpr hrel
  · rintro ⟨p, hp, hrel⟩
    refine ⟨p, hp, ?_⟩
    rw [aeval_germ] at hrel
    exact Germ.coe_eq.mp hrel

namespace HasPolynomialRelation

variable {α : Type*} {l : Filter α} {s f g : α → ℝ}

theorem congr (hf : HasPolynomialRelation l s f) (hfg : f =ᶠ[l] g) :
    HasPolynomialRelation l s g := by
  obtain ⟨p, hp, hrel⟩ := hf
  refine ⟨p, hp, ?_⟩
  filter_upwards [hrel, hfg] with x hx hfgx
  simpa only [← hfgx] using hx

theorem sub (hf : HasPolynomialRelation l s f) (hg : HasPolynomialRelation l s g) :
    HasPolynomialRelation l s (fun x => f x - g x) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  apply (hasPolynomialRelation_iff_isAlgebraic l s _).mpr
  exact ((hasPolynomialRelation_iff_isAlgebraic l s f).mp hf).sub
    ((hasPolynomialRelation_iff_isAlgebraic l s g).mp hg)

theorem mul (hf : HasPolynomialRelation l s f) (hg : HasPolynomialRelation l s g) :
    HasPolynomialRelation l s (fun x => f x * g x) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  apply (hasPolynomialRelation_iff_isAlgebraic l s _).mpr
  exact ((hasPolynomialRelation_iff_isAlgebraic l s f).mp hf).mul
    ((hasPolynomialRelation_iff_isAlgebraic l s g).mp hg)

theorem pow (hf : HasPolynomialRelation l s f) (n : ℕ) :
    HasPolynomialRelation l s (fun x => f x ^ n) := by
  let : Algebra ℝ[X] (Germ l ℝ) := (germPolynomialEvaluation l s).toAlgebra
  apply (hasPolynomialRelation_iff_isAlgebraic l s _).mpr
  exact ((hasPolynomialRelation_iff_isAlgebraic l s f).mp hf).pow n

end HasPolynomialRelation

/-- The reciprocal of the base coordinate is algebraic wherever it is eventually nonzero. -/
theorem hasPolynomialRelation_inv {α : Type*} {l : Filter α} {s : α → ℝ}
    (hs : ∀ᶠ x in l, s x ≠ 0) :
    HasPolynomialRelation l s (fun x => (s x)⁻¹) := by
  refine ⟨C X * Y - 1, ?_, ?_⟩
  · intro hzero
    have hcoeff := congrArg (fun p : ℝ[X][Y] => p.coeff 1) hzero
    simp [Polynomial.coeff_one] at hcoeff
  · filter_upwards [hs] with x hx
    simp [evalEval_C, hx]

/-- Scaling the difference of two algebraic functions by an inverse coordinate
power produces an explicit eventual polynomial relation. -/
theorem hasPolynomialRelation_scaled_gap {α : Type*} {l : Filter α}
    {s r b : α → ℝ} (hr : HasPolynomialRelation l s r)
    (hb : HasPolynomialRelation l s b) (hs : ∀ᶠ x in l, s x ≠ 0) (n : ℕ) :
    HasPolynomialRelation l s (fun x => (r x - b x) / s x ^ n) := by
  apply ((hr.sub hb).mul ((hasPolynomialRelation_inv hs).pow n)).congr
  exact Filter.Eventually.of_forall fun x => by simp only [div_eq_mul_inv, inv_pow]

/-- A divergent function with logarithmic upper growth is transcendental over
the polynomial ring in the reciprocal independent variable. -/
theorem no_polynomialRelation_of_logBound {g : ℝ → ℝ}
    (hg : Tendsto g atTop atTop) (hlog : g =O[atTop] Real.log) :
    ¬ HasPolynomialRelation atTop (fun x : ℝ => x⁻¹) g := by
  rintro ⟨p, hp, hrel⟩
  apply no_bivariate_relation_of_logBound hg hlog
    (p := Polynomial.Bivariate.swap p)
    (fun h => hp (Polynomial.Bivariate.swap.injective (by simpa using h)))
  simpa only [bivariate_eval_swap] using hrel

end VolumePolynomials
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/AlgebraicGerms.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/AlgebraicDependence.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Polynomial relations on semialgebraic sets with empty interior

A real semialgebraic set with empty interior is contained in the zero set of a single nonzero
polynomial. No boundedness, closedness or regularity assumption is needed. This is the algebraic
step that turns semialgebraic graphs into algebraic relations.

In a finite sign presentation, a point where none of the nonzero defining polynomials vanishes
is an interior point: all the signs are locally constant there. Consequently the product of
the nonzero defining polynomials vanishes on the set. Identically zero polynomials must be
omitted from this product. The empty set is included, with the empty product equal to one.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  Section 2.8 (dimension) and Section 8.1 (Nash functions).
-/

public section

open Filter MvPolynomial Set Topology

namespace TauCeti

/-- A real semialgebraic set with empty interior satisfies a nonzero polynomial equation.
The index type need not be finite: a semialgebraic presentation uses only finitely many
polynomials, each involving only finitely many coordinates. -/
theorem IsSemialgebraic.exists_ne_zero_polynomial_of_interior_eq_empty {σ : Type*}
    {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) (hint : interior s = ∅) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ s, eval x p = 0 := by
  classical
  obtain ⟨m, p, Φ, hpres⟩ := hs.exists_eq_setOf_sign_eval
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ p i ≠ 0
  refine ⟨∏ i ∈ I, p i, Finset.prod_ne_zero_iff.mpr (fun i hi ↦ (Finset.mem_filter.mp hi).2), ?_⟩
  intro x hx
  have hzero : ∃ i ∈ I, eval x (p i) = 0 := by
    by_contra h
    have hne (i : Fin m) (hi : p i ≠ 0) : eval x (p i) ≠ 0 :=
      fun hxi ↦ h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hxi⟩
    have hsign (i : Fin m) :
        ∀ᶠ y in 𝓝 x, SignType.sign (eval y (p i)) = SignType.sign (eval x (p i)) := by
      by_cases hi : p i = 0
      · simp [hi]
      · exact ((continuousAt_sign_of_ne_zero (hne i hi)).comp
          (f := fun y : σ → ℝ ↦ eval y (p i)) (p i).continuous_eval.continuousAt).preimage_mem_nhds
            ((isOpen_discrete _).mem_nhds (mem_singleton _))
    have hmem : s ∈ 𝓝 x := by
      filter_upwards [eventually_all.mpr hsign] with y hy
      rw [hpres] at hx ⊢
      simpa only [mem_ofPred_eq, funext hy] using hx
    have := mem_interior_iff_mem_nhds.mpr hmem
    simp [hint] at this
  obtain ⟨i, hi, hxi⟩ := hzero
  rw [map_prod]
  exact Finset.prod_eq_zero hi hxi

end TauCeti
end -- closes the original EOF section from source line 32
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/AlgebraicDependence.lean -/

/- BEGIN SOURCE: VolumePolynomials/SemialgebraicBoundary.lean -/
section


@[expose] public section

/-!
# Polynomial equations on semialgebraic frontiers

This elementary boundary version of the finite-sign argument avoids a
quantifier-elimination dependency. The proof extends the argument in TauCeti's
`Semialgebraic.AlgebraicDependence`, whose Apache-2.0 source is vendored.
-/

open Filter MvPolynomial Set Topology

namespace VolumePolynomials

/-- Every frontier of a semialgebraic set is contained in a nonzero polynomial
zero set, obtained from the finite defining sign conditions. -/
theorem frontier_polynomial_relation {σ : Type*} {s : Set (σ → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ frontier s, eval x p = 0 := by
  classical
  obtain ⟨m, p, Φ, hpres⟩ := hs.exists_eq_setOf_sign_eval
  let I : Finset (Fin m) := Finset.univ.filter fun i => p i ≠ 0
  refine ⟨∏ i ∈ I, p i,
    Finset.prod_ne_zero_iff.mpr (fun i hi => (Finset.mem_filter.mp hi).2), ?_⟩
  intro x hx
  have hzero : ∃ i ∈ I, eval x (p i) = 0 := by
    by_contra h
    have hne (i : Fin m) (hi : p i ≠ 0) : eval x (p i) ≠ 0 :=
      fun hxi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hxi⟩
    have hsign (i : Fin m) :
        ∀ᶠ y in 𝓝 x, SignType.sign (eval y (p i)) = SignType.sign (eval x (p i)) := by
      by_cases hi : p i = 0
      · simp [hi]
      · exact ((continuousAt_sign_of_ne_zero (hne i hi)).comp
          (f := fun y : σ → ℝ => eval y (p i))
          (p i).continuous_eval.continuousAt).preimage_mem_nhds
            ((isOpen_discrete _).mem_nhds (mem_singleton _))
    have hlocal : ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s) := by
      filter_upwards [eventually_all.mpr hsign] with y hy
      simp only [hpres, mem_ofPred_eq, funext hy]
    rw [frontier_eq_inter_compl_interior] at hx
    change x ∉ interior s ∧ x ∉ interior sᶜ at hx
    by_cases hxs : x ∈ s
    · apply hx.1
      apply mem_interior_iff_mem_nhds.mpr
      exact hlocal.mono fun _ hy => hy.mpr hxs
    · apply hx.2
      apply mem_interior_iff_mem_nhds.mpr
      exact hlocal.mono fun _ hy => by simpa only [mem_compl_iff, hy] using hxs
  obtain ⟨i, hi, hxi⟩ := hzero
  rw [map_prod]
  exact Finset.prod_eq_zero hi hxi

/-- An attained lower endpoint of a vertical fiber is a frontier point. -/
theorem fiber_minimum_mem_frontier {s : Set (Fin 2 → ℝ)} {x b : ℝ}
    (hmem : ![x, b] ∈ s)
    (hminimal : ∀ y : ℝ, ![x, y] ∈ s → b ≤ y) :
    ![x, b] ∈ frontier s := by
  apply (mem_frontier_iff_notMem_interior hmem).mpr
  intro hint
  have hcont : Continuous (fun y : ℝ => ![x, y]) := by
    fun_prop
  have hpre : b ∈ interior ((fun y : ℝ => ![x, y]) ⁻¹' s) :=
    preimage_interior_subset_interior_preimage hcont hint
  have hsub : (fun y : ℝ => ![x, y]) ⁻¹' s ⊆ Ici b := by
    intro y hy
    exact hminimal y hy
  have hbad := interior_mono hsub hpre
  simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at hbad

end VolumePolynomials
end -- closes the original EOF section from source line 11
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/SemialgebraicBoundary.lean -/

/- BEGIN SOURCE: VolumePolynomials/ShapeConditions.lean -/
section


@[expose] public section
noncomputable section

/-!
# A finite rational shape-forcing system

This is an evaluation form of the coefficient conditions in Section 7.  Its
unknowns are the two parameters and all ordinary cubic coefficients in nine
variables.  The polynomial `volumeSymbol w` is the ordinary coefficient
polynomial evaluated at the symbolic weight vector `w`.

The system has 39 equations and eight strict inequalities.  No mixed-volume
coefficient, geometric equality case, or realization condition is built into
its definition.  Membership in the actual volume locus is imposed separately.
-/

open scoped BigOperators

namespace VolumePolynomials.ShapeConditions

abbrev Label := Fin 9
abbrev Variable := Fin 2 ⊕ MultiIndex 9 3
abbrev RationalPolynomial := MvPolynomial Variable ℚ

def e₁ : Label := 0
def e₂ : Label := 1
def e₃ : Label := 2
def sᵥ : Label := 3
def s𝓌 : Label := 4
def s𝓏 : Label := 5
/-- Exact natural bound for the distinguished body label. -/
theorem palomarBodyAIndexBound : (6 : ℕ) < 9 := by decide
/-- Exact natural bound for the first of the two parameter positions. -/
theorem palomarAssignmentIndexBound : (0 : ℕ) < 2 := by decide

def bodyA : Label := ⟨6, palomarBodyAIndexBound⟩
def bodyB : Label := 7
def bodyC : Label := 8

def segmentIndex (i : Fin 6) : Label := i.castLE (by decide)
def frameIndex (i : Fin 3) : Label := i.castLE (by decide)

def parameter : RationalPolynomial := MvPolynomial.X (Sum.inl 0)
def areaParameter : RationalPolynomial := MvPolynomial.X (Sum.inl 1)

def unitWeight {R : Type*} [Zero R] [One R] (i : Label) : Label → R :=
  fun j => if j = i then 1 else 0

def volumeSymbol (w : Label → RationalPolynomial) : RationalPolynomial :=
  ∑ α : MultiIndex 9 3,
    MvPolynomial.X (Sum.inr α) * ∏ i, w i ^ (α.1 i : ℕ)

def extrusionSymbol (w : Label → RationalPolynomial) (h : Label) : RationalPolynomial :=
  volumeSymbol (w + unitWeight h) - volumeSymbol w

def lastWeight : Label → RationalPolynomial :=
  fun i => parameter * unitWeight bodyC i + unitWeight e₁ i

/-- The eighteen zero-volume tests force all six calibrated labels to have
affine dimension at most one, once the frame has positive total volume. -/
def segmentEquations : List RationalPolynomial :=
  (List.finRange 6).flatMap fun h =>
    (List.finRange 3).map fun j =>
      volumeSymbol (unitWeight (segmentIndex h) + unitWeight (frameIndex j))

/-- Explicit equations, with the unspecified cubic coefficients left free. -/
def equations : List RationalPolynomial := segmentEquations ++
  [ volumeSymbol (unitWeight e₁ + unitWeight e₂ + unitWeight e₃) - 1,
    volumeSymbol (unitWeight sᵥ + unitWeight e₂ + unitWeight e₃),
    volumeSymbol (unitWeight sᵥ + unitWeight e₁ + unitWeight e₃) - 1,
    volumeSymbol (unitWeight sᵥ + unitWeight e₁ + unitWeight e₂) - 1,
    volumeSymbol (unitWeight s𝓌 + unitWeight e₂ + unitWeight e₃) - 1,
    volumeSymbol (unitWeight s𝓌 + unitWeight e₁ + unitWeight e₃) - 1,
    volumeSymbol (unitWeight s𝓌 + unitWeight e₁ + unitWeight e₂),
    volumeSymbol (unitWeight s𝓏 + unitWeight e₂ + unitWeight e₃) - 1,
    volumeSymbol (unitWeight s𝓏 + unitWeight e₁ + unitWeight e₃) -
      MvPolynomial.C (2 / 3 : ℚ),
    volumeSymbol (unitWeight s𝓏 + unitWeight e₁ + unitWeight e₂) - 1,
    volumeSymbol (unitWeight sᵥ + unitWeight s𝓌 + unitWeight s𝓏) -
      MvPolynomial.C (4 / 3 : ℚ),
    volumeSymbol (unitWeight bodyA + unitWeight e₁ + unitWeight e₂),
    volumeSymbol (unitWeight bodyB + unitWeight e₁ + unitWeight e₃),
    volumeSymbol (unitWeight bodyC + unitWeight e₂ + unitWeight e₃),
    extrusionSymbol (unitWeight bodyA) sᵥ - extrusionSymbol (unitWeight bodyB) sᵥ,
    extrusionSymbol (unitWeight bodyA + unitWeight bodyB) sᵥ -
      4 * extrusionSymbol (unitWeight bodyA) sᵥ,
    extrusionSymbol (unitWeight bodyB) s𝓌 - extrusionSymbol (unitWeight bodyC) s𝓌,
    extrusionSymbol (unitWeight bodyB + unitWeight bodyC) s𝓌 -
      4 * extrusionSymbol (unitWeight bodyB) s𝓌,
    extrusionSymbol (unitWeight bodyA) s𝓏 - extrusionSymbol lastWeight s𝓏,
    extrusionSymbol (unitWeight bodyA + lastWeight) s𝓏 -
      4 * extrusionSymbol (unitWeight bodyA) s𝓏,
    areaParameter - extrusionSymbol (unitWeight bodyA) e₃ ]

def inequalities : List RationalPolynomial :=
  [ parameter, 1 - parameter,
    extrusionSymbol (unitWeight bodyA) e₃,
    extrusionSymbol (unitWeight bodyB) e₂,
    extrusionSymbol (unitWeight bodyC) e₁,
    extrusionSymbol (unitWeight bodyA) sᵥ,
    extrusionSymbol (unitWeight bodyB) s𝓌,
    extrusionSymbol (unitWeight bodyA) s𝓏 ]

def assignment (lam a : ℝ) (c : Coefficients 9 3) : Variable → ℝ :=
  Sum.elim (fun i => if i = (⟨0, palomarAssignmentIndexBound⟩ : Fin 2) then lam else a) c

def polynomialValue (lam a : ℝ) (c : Coefficients 9 3) : RationalPolynomial →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (assignment lam a c)

def Holds (lam a : ℝ) (c : Coefficients 9 3) : Prop :=
  (∀ p ∈ equations, polynomialValue lam a c p = 0) ∧
  (∀ p ∈ inequalities, 0 < polynomialValue lam a c p)

/-- The actual geometric locus is not absorbed into the polynomial tests. -/
def Feasible (lam a : ℝ) : Prop :=
  ∃ c ∈ VolumeLocus 9 3, Holds lam a c

def extrusionValue (V : (Label → ℝ) → ℝ) (w : Label → ℝ) (h : Label) : ℝ :=
  V (w + unitWeight h) - V w

def lastNumericalWeight (lam : ℝ) : Label → ℝ :=
  fun i => lam * unitWeight bodyC i + unitWeight e₁ i

/-- The exact ordinary-volume meaning of the finite rational system. -/
def OrdinaryConditions (lam a : ℝ) (V : (Label → ℝ) → ℝ) : Prop :=
  (∀ h : Fin 6, ∀ j : Fin 3,
    V (unitWeight (segmentIndex h) + unitWeight (frameIndex j)) = 0) ∧
  (V (unitWeight e₁ + unitWeight e₂ + unitWeight e₃) = 1 ∧
    V (unitWeight sᵥ + unitWeight e₂ + unitWeight e₃) = 0 ∧
    V (unitWeight sᵥ + unitWeight e₁ + unitWeight e₃) = 1 ∧
    V (unitWeight sᵥ + unitWeight e₁ + unitWeight e₂) = 1 ∧
    V (unitWeight s𝓌 + unitWeight e₂ + unitWeight e₃) = 1 ∧
    V (unitWeight s𝓌 + unitWeight e₁ + unitWeight e₃) = 1 ∧
    V (unitWeight s𝓌 + unitWeight e₁ + unitWeight e₂) = 0 ∧
    V (unitWeight s𝓏 + unitWeight e₂ + unitWeight e₃) = 1 ∧
    V (unitWeight s𝓏 + unitWeight e₁ + unitWeight e₃) = (2 / 3 : ℝ) ∧
    V (unitWeight s𝓏 + unitWeight e₁ + unitWeight e₂) = 1 ∧
    V (unitWeight sᵥ + unitWeight s𝓌 + unitWeight s𝓏) = (4 / 3 : ℝ) ∧
    V (unitWeight bodyA + unitWeight e₁ + unitWeight e₂) = 0 ∧
    V (unitWeight bodyB + unitWeight e₁ + unitWeight e₃) = 0 ∧
    V (unitWeight bodyC + unitWeight e₂ + unitWeight e₃) = 0 ∧
    extrusionValue V (unitWeight bodyA) sᵥ = extrusionValue V (unitWeight bodyB) sᵥ ∧
    extrusionValue V (unitWeight bodyA + unitWeight bodyB) sᵥ =
      4 * extrusionValue V (unitWeight bodyA) sᵥ ∧
    extrusionValue V (unitWeight bodyB) s𝓌 = extrusionValue V (unitWeight bodyC) s𝓌 ∧
    extrusionValue V (unitWeight bodyB + unitWeight bodyC) s𝓌 =
      4 * extrusionValue V (unitWeight bodyB) s𝓌 ∧
    extrusionValue V (unitWeight bodyA) s𝓏 = extrusionValue V (lastNumericalWeight lam) s𝓏 ∧
    extrusionValue V (unitWeight bodyA + lastNumericalWeight lam) s𝓏 =
      4 * extrusionValue V (unitWeight bodyA) s𝓏 ∧
    a = extrusionValue V (unitWeight bodyA) e₃) ∧
  (0 < lam ∧ lam < 1 ∧
    0 < extrusionValue V (unitWeight bodyA) e₃ ∧
    0 < extrusionValue V (unitWeight bodyB) e₂ ∧
    0 < extrusionValue V (unitWeight bodyC) e₁ ∧
    0 < extrusionValue V (unitWeight bodyA) sᵥ ∧
    0 < extrusionValue V (unitWeight bodyB) s𝓌 ∧
    0 < extrusionValue V (unitWeight bodyA) s𝓏)

@[simp] theorem equations_length : equations.length = 39 := by
  first
  | simp [equations, segmentEquations, List.length_flatMap, List.map_const]

@[simp] theorem inequalities_length : inequalities.length = 8 := rfl

@[simp] theorem polynomialValue_parameter (lam a : ℝ) (c : Coefficients 9 3) :
    polynomialValue lam a c parameter = lam := by
  first
  | simp [polynomialValue, parameter, assignment]

@[simp] theorem polynomialValue_areaParameter (lam a : ℝ) (c : Coefficients 9 3) :
    polynomialValue lam a c areaParameter = a := by
  first
  | simp [polynomialValue, areaParameter, assignment]

@[simp] theorem polynomialValue_coefficient (lam a : ℝ) (c : Coefficients 9 3)
    (α : MultiIndex 9 3) :
    polynomialValue lam a c (MvPolynomial.X (Sum.inr α)) = c α := by
  first
  | simp [polynomialValue, assignment]

@[simp] theorem polynomialValue_C (lam a : ℝ) (c : Coefficients 9 3) (r : ℚ) :
    polynomialValue lam a c (MvPolynomial.C r) = (r : ℝ) := by
  first
  | simp [polynomialValue]

@[simp] theorem polynomialValue_unitWeight (lam a : ℝ) (c : Coefficients 9 3)
    (i j : Label) :
    polynomialValue lam a c (unitWeight i j) = unitWeight i j := by
  first
  | simp [unitWeight]

/-- Symbolic evaluation is exactly ordinary polynomial evaluation, with no
factorial rescaling of the ordinary coefficients. -/
@[simp] theorem polynomialValue_volumeSymbol (lam a : ℝ) (c : Coefficients 9 3)
    (w : Label → RationalPolynomial) :
    polynomialValue lam a c (volumeSymbol w) =
      evaluate c (fun i => polynomialValue lam a c (w i)) := by
  first
  | classical
    simp [volumeSymbol, evaluate]

@[simp] theorem polynomialValue_extrusionSymbol (lam a : ℝ) (c : Coefficients 9 3)
    (w : Label → RationalPolynomial) (h : Label) :
    polynomialValue lam a c (extrusionSymbol w h) =
      evaluate c ((fun i => polynomialValue lam a c (w i)) + unitWeight h) -
      evaluate c (fun i => polynomialValue lam a c (w i)) := by
  first
  | simp [extrusionSymbol, Pi.add_def]

@[simp] theorem polynomialValue_lastWeight (lam a : ℝ) (c : Coefficients 9 3)
    (i : Label) :
    polynomialValue lam a c (lastWeight i) =
      lam * unitWeight bodyC i + unitWeight e₁ i := by
  first
  | simp [lastWeight]

theorem holds_iff_ordinary (lam a : ℝ) (c : Coefficients 9 3) :
    Holds lam a c ↔ OrdinaryConditions lam a (evaluate c) := by
  first
  | simp only [Holds, equations, List.forall_mem_append, segmentEquations,
      List.forall_mem_flatMap, List.forall_mem_map]
    simp [inequalities, OrdinaryConditions, extrusionValue, lastNumericalWeight,
      Pi.add_def, map_ofNat, sub_eq_zero, sub_pos, and_assoc]
    all_goals
      intros
      rfl

theorem Holds.parameter_range {lam a : ℝ} {c : Coefficients 9 3}
    (h : Holds lam a c) : 0 < lam ∧ lam < 1 := by
  first
  | have h₀ := h.2 parameter (by simp [inequalities])
    have h₁ := h.2 (1 - parameter) (by simp [inequalities])
    simp only [polynomialValue_parameter, map_sub, map_one] at h₀ h₁
    exact ⟨h₀, sub_pos.mp h₁⟩

theorem Holds.segment_zero {lam a : ℝ} {c : Coefficients 9 3}
    (h : Holds lam a c) (i : Fin 6) (j : Fin 3) :
    evaluate c (unitWeight (segmentIndex i) + unitWeight (frameIndex j)) = 0 := by
  first
  | have hm : volumeSymbol (unitWeight (segmentIndex i) + unitWeight (frameIndex j)) ∈
        equations := by
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨i, List.mem_finRange i, ?_⟩
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    simpa [Pi.add_def] using h.1 _ hm

theorem Holds.frame_volume {lam a : ℝ} {c : Coefficients 9 3}
    (h : Holds lam a c) :
    evaluate c (unitWeight e₁ + unitWeight e₂ + unitWeight e₃) = 1 := by
  first
  | have hm := h.1 (volumeSymbol (unitWeight e₁ + unitWeight e₂ + unitWeight e₃) - 1)
      (by simp [equations])
    simpa [Pi.add_def, sub_eq_zero] using hm

theorem Holds.area_value {lam a : ℝ} {c : Coefficients 9 3}
    (h : Holds lam a c) :
    a = evaluate c (unitWeight bodyA + unitWeight e₃) - evaluate c (unitWeight bodyA) := by
  first
  | have hm := h.1 (areaParameter - extrusionSymbol (unitWeight bodyA) e₃)
      (by simp [equations])
    simpa [Pi.add_def, sub_eq_zero] using hm

end VolumePolynomials.ShapeConditions
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/ShapeConditions.lean -/

/- BEGIN SOURCE: VolumePolynomials/ShapeTuple.lean -/
section


@[expose] public section
noncomputable section

open Set
open scoped Pointwise

namespace VolumePolynomials.Holonomy

def axis (i : Fin 3) : ThreeSpace := Pi.single i 1

def calibratedDirection : Fin 6 → ThreeSpace :=
  ![axis 0, axis 1, axis 2, directionV, directionW, directionZ]

/-- A centered segment of the specified full generating vector. -/
def centeredBody (v : ThreeSpace) : Body 3 :=
  segmentBody (-(1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • v)

theorem centeredBody_carrier (v : ThreeSpace) :
    (centeredBody v : Set ThreeSpace) =
      (fun t : ℝ => t • v) '' Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
  first
  | have h := image_segment ℝ (LinearMap.toSpanSingleton ℝ ThreeSpace v).toAffineMap
      (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
    rw [segment_eq_Icc (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at h
    exact h.symm

theorem zero_mem_centeredBody (v : ThreeSpace) : (0 : ThreeSpace) ∈ centeredBody v := by
  first
  | change (0 : ThreeSpace) ∈ (centeredBody v : Set ThreeSpace)
    rw [centeredBody_carrier]
    exact ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ v⟩

theorem centeredBody_eq_translate (v : ThreeSpace) :
    centeredBody v = translateBody (-(1 / 2 : ℝ) • v) (segmentBody 0 v) := by
  first
  | rw [translate_segmentBody, add_zero]
    have heq : -(1 / 2 : ℝ) • v + v = (1 / 2 : ℝ) • v := by
      calc
        _ = (-(1 / 2 : ℝ) + 1) • v := by rw [add_smul, one_smul]
        _ = _ := by norm_num
    rw [heq]
    rfl

@[simp] theorem centeredBody_zero : centeredBody (0 : ThreeSpace) = 0 := by
  first
  | apply ConvexBody.ext
    change segment ℝ (-(1 / 2 : ℝ) • (0 : ThreeSpace))
      ((1 / 2 : ℝ) • (0 : ThreeSpace)) = ({0} : Set ThreeSpace)
    simp

theorem centeredBody_smul_sign (s : ℝ) (hs : |s| = 1) (v : ThreeSpace) :
    centeredBody (s • v) = centeredBody v := by
  first
  | rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
    · simp
    · apply ConvexBody.ext
      simp only [centeredBody, coe_segmentBody, neg_one_smul, smul_neg, neg_smul, neg_neg,
        one_smul]
      simpa only [neg_smul] using
        (segment_symm ℝ ((1 / 2 : ℝ) • v) (-(1 / 2 : ℝ) • v))

@[simp] theorem map_centeredBody (g : ThreeSpace →L[ℝ] ThreeSpace) (v : ThreeSpace) :
    mapBody g (centeredBody v) = centeredBody (g v) := by
  first
  | simp only [centeredBody, map_segmentBody, map_smul]

/-- The coordinate-normalized geometry needed by the projected comparison
argument.  The last three bodies remain arbitrary compact convex sets. -/
structure IsCalibratedTuple (K : Fin 9 → Body 3) : Prop where
  segments : ∀ i : Fin 6,
    K (ShapeConditions.segmentIndex i) = centeredBody (calibratedDirection i)
  zeroA : (0 : ThreeSpace) ∈ K ShapeConditions.bodyA
  zeroB : (0 : ThreeSpace) ∈ K ShapeConditions.bodyB
  zeroC : (0 : ThreeSpace) ∈ K ShapeConditions.bodyC
  planeA : ∀ x ∈ K ShapeConditions.bodyA, x 2 = 0
  planeB : ∀ x ∈ K ShapeConditions.bodyB, x 1 = 0
  planeC : ∀ x ∈ K ShapeConditions.bodyC, x 0 = 0

/-- Provenance of a normalized tuple: one common volume-preserving linear
equivalence and independent translations of the original bodies. -/
def AffinelyNormalized (K K' : Fin 9 → Body 3) : Prop :=
  ∃ g : ThreeSpace ≃L[ℝ] ThreeSpace,
    |LinearMap.det g.toLinearMap| = 1 ∧
    ∃ t : Fin 9 → ThreeSpace, ∀ i,
      K' i = mapBody g.toContinuousLinearMap (translateBody (t i) (K i))

namespace AffinelyNormalized

theorem refl (K : Fin 9 → Body 3) : AffinelyNormalized K K := by
  first
  | refine ⟨ContinuousLinearEquiv.refl ℝ ThreeSpace, ?_, fun _ => 0, ?_⟩
    · change |LinearMap.det (LinearMap.id : ThreeSpace →ₗ[ℝ] ThreeSpace)| = 1
      rw [LinearMap.det_id, abs_one]
    · intro i
      rw [translateBody_zero]
      apply ConvexBody.ext
      exact (Set.image_id' (K i : Set ThreeSpace)).symm

theorem of_translate (K : Fin 9 → Body 3) (t : Fin 9 → ThreeSpace) :
    AffinelyNormalized K (fun i => translateBody (t i) (K i)) := by
  first
  | refine ⟨ContinuousLinearEquiv.refl ℝ ThreeSpace, ?_, t, ?_⟩
    · change |LinearMap.det (LinearMap.id : ThreeSpace →ₗ[ℝ] ThreeSpace)| = 1
      rw [LinearMap.det_id, abs_one]
    · intro i
      apply ConvexBody.ext
      exact (Set.image_id' (translateBody (t i) (K i) : Set ThreeSpace)).symm

theorem of_map (K : Fin 9 → Body 3) (g : ThreeSpace ≃L[ℝ] ThreeSpace)
    (hg : |LinearMap.det g.toLinearMap| = 1) :
    AffinelyNormalized K (fun i => mapBody g.toContinuousLinearMap (K i)) := by
  first
  | exact ⟨g, hg, fun _ => 0, fun i => by rw [translateBody_zero]⟩

theorem trans {K L M : Fin 9 → Body 3}
    (hKL : AffinelyNormalized K L) (hLM : AffinelyNormalized L M) :
    AffinelyNormalized K M := by
  first
  | obtain ⟨g, hg, t, ht⟩ := hKL
    obtain ⟨h, hh, u, hu⟩ := hLM
    refine ⟨g.trans h, ?_, fun i => t i + g.symm (u i), ?_⟩
    · change |LinearMap.det (h.toLinearMap.comp g.toLinearMap)| = 1
      rw [LinearMap.det_comp, abs_mul, hh, hg, mul_one]
    · intro i
      rw [hu i, ht i]
      change mapBody h.toContinuousLinearMap
        (translateBody (u i) (mapBody g.toContinuousLinearMap
          (translateBody (t i) (K i)))) =
        mapBody (h.toContinuousLinearMap.comp g.toContinuousLinearMap)
          (translateBody (t i + g.symm (u i)) (K i))
      rw [← mapBody_comp]
      simp only [mapBody_translate, translateBody_translate, map_add,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, add_comm]

theorem preservesRealizes {K L : Fin 9 → Body 3} {c : Coefficients 9 3}
    (hKL : AffinelyNormalized K L) (hK : Realizes K c) : Realizes L c := by
  first
  | obtain ⟨g, hg, t, ht⟩ := hKL
    have h := (hK.translate t).map_of_abs_det_one g.toContinuousLinearMap hg
    have heq : L = fun i => mapBody g.toContinuousLinearMap
        (translateBody (t i) (K i)) := funext ht
    rw [heq]
    exact h

theorem volumeFunction_eq {K L : Fin 9 → Body 3}
    (hKL : AffinelyNormalized K L) : volumeFunction L = volumeFunction K := by
  first
  | obtain ⟨g, hg, t, ht⟩ := hKL
    have heq : L = fun i => mapBody g.toContinuousLinearMap
        (translateBody (t i) (K i)) := funext ht
    funext w
    rw [heq, volumeFunction_map]
    change |LinearMap.det g.toLinearMap| *
      volumeFunction (fun i => translateBody (t i) (K i)) w = volumeFunction K w
    rw [hg, one_mul, volumeFunction_translate]

end AffinelyNormalized

end VolumePolynomials.Holonomy
end -- closes the original EOF section from source line 8
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/ShapeTuple.lean -/

/- BEGIN SOURCE: VolumePolynomials/FrameCalibration.lean -/
section


@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators Pointwise

namespace VolumePolynomials.Holonomy

/-- The usual oriented determinant of three column vectors. -/
def determinant3 (v w z : ThreeSpace) : ℝ :=
  v 0 * (w 1 * z 2 - w 2 * z 1) -
    v 1 * (w 0 * z 2 - w 2 * z 0) +
    v 2 * (w 0 * z 1 - w 1 * z 0)

theorem frameColumnMap_toMatrix_apply (v : Fin 3 → ThreeSpace) (i j : Fin 3) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
      (frameColumnMap v).toLinearMap i j = v j i := by
  first
  | simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    exact congrFun (frameColumnMap_basis v j) i

theorem frameColumnMap_det_three (v w z : ThreeSpace) :
    LinearMap.det (frameColumnMap ![v, w, z]).toLinearMap = determinant3 v w z := by
  first
  | rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)), Matrix.det_fin_three]
    simp only [frameColumnMap_toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, determinant3]
    ring

/-- This determinant identity is for actual Lebesgue volume of actual segments. -/
theorem volume_three_origin_segments (v w z : ThreeSpace) :
    bodyVolume (segmentBody 0 v + segmentBody 0 w + segmentBody 0 z) =
      |determinant3 v w z| := by
  first
  | have h := bodyVolume_sum_origin_segments ![v, w, z]
    rw [frameColumnMap_det_three] at h
    simpa [Fin.sum_univ_three] using h

theorem volume_coordinate_test₁ (v : ThreeSpace) :
    bodyVolume (segmentBody 0 v + segmentBody 0 (Pi.single 1 1) +
      segmentBody 0 (Pi.single 2 1)) = |v 0| := by
  first
  | rw [volume_three_origin_segments]
    simp [determinant3, Pi.single_apply]

theorem volume_coordinate_test₂ (v : ThreeSpace) :
    bodyVolume (segmentBody 0 v + segmentBody 0 (Pi.single 0 1) +
      segmentBody 0 (Pi.single 2 1)) = |v 1| := by
  first
  | rw [volume_three_origin_segments]
    simp [determinant3, Pi.single_apply]

theorem volume_coordinate_test₃ (v : ThreeSpace) :
    bodyVolume (segmentBody 0 v + segmentBody 0 (Pi.single 0 1) +
      segmentBody 0 (Pi.single 1 1)) = |v 2| := by
  first
  | rw [volume_three_origin_segments]
    simp [determinant3, Pi.single_apply]

theorem determinant3_of_zero_coordinates (v w z : ThreeSpace)
    (hv : v 0 = 0) (hw : w 2 = 0) :
    determinant3 v w z =
      -(w 0) * v 1 * z 2 + w 0 * v 2 * z 1 - z 0 * v 2 * w 1 := by
  first
  | simp only [determinant3, hv, hw]
    ring

theorem calibrated_determinant : |determinant3 directionV directionW directionZ| =
    (4 / 3 : ℝ) := by
  first
  | norm_num [determinant3, directionV, directionW, directionZ]

private theorem sign_mul_self (s : ThreeSpace) (hs : ∀ i, |s i| = 1) (i : Fin 3) :
    s i * s i = 1 := by
  first
  | nlinarith [sq_abs (s i), hs i]

/-- Coordinate reflections as a genuine continuous linear equivalence. -/
def coordinateReflection (s : ThreeSpace) (hs : ∀ i, |s i| = 1) : ThreeSpace ≃L[ℝ] ThreeSpace where
  toFun x i := s i * x i
  invFun x i := s i * x i
  left_inv x := by
    first
    | funext i
      change s i * (s i * x i) = x i
      rw [← mul_assoc, sign_mul_self s hs, one_mul]
  right_inv x := by
    first
    | funext i
      change s i * (s i * x i) = x i
      rw [← mul_assoc, sign_mul_self s hs, one_mul]
  map_add' x y := by funext i; dsimp; ring
  map_smul' c x := by funext i; dsimp; ring
  continuous_toFun := continuous_pi (fun i => continuous_const.mul (continuous_apply i))
  continuous_invFun := continuous_pi (fun i => continuous_const.mul (continuous_apply i))

@[simp] theorem coordinateReflection_apply (s : ThreeSpace) (hs : ∀ i, |s i| = 1)
    (x : ThreeSpace) (i : Fin 3) : coordinateReflection s hs x i = s i * x i := rfl

theorem coordinateReflection_basis (s : ThreeSpace) (hs : ∀ i, |s i| = 1) (i : Fin 3) :
    coordinateReflection s hs (Pi.single i 1) = s i • (Pi.single i 1 : ThreeSpace) := by
  first
  | funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_apply, hj, Ne.symm hj]

theorem coordinateReflection_abs_det (s : ThreeSpace) (hs : ∀ i, |s i| = 1) :
    |LinearMap.det (coordinateReflection s hs).toLinearMap| = 1 := by
  first
  | have hm : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        (coordinateReflection s hs).toLinearMap = Matrix.diagonal s := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [LinearMap.toMatrix_apply, Pi.basisFun_apply]
      · simp [LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.diagonal_apply,
          Pi.single_apply, hij, Ne.symm hij]
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)), hm, Matrix.det_diagonal,
      Finset.abs_prod]
    simp [hs]

/-- The determinant calibration provides one common volume-preserving reflection
and independent orientations of the three oblique segment vectors. -/
theorem calibrate_vectors (v w z : ThreeSpace)
    (hv₀ : v 0 = 0) (hv₁ : |v 1| = 1) (hv₂ : |v 2| = 1)
    (hw₀ : |w 0| = 1) (hw₁ : |w 1| = 1) (hw₂ : w 2 = 0)
    (hz₀ : |z 0| = 1) (hz₁ : |z 1| = (2 / 3 : ℝ)) (hz₂ : |z 2| = 1)
    (hdet : |determinant3 v w z| = (4 / 3 : ℝ)) :
    ∃ g : ThreeSpace ≃L[ℝ] ThreeSpace,
      |LinearMap.det g.toLinearMap| = 1 ∧
      (∀ i : Fin 3, ∃ s : ℝ, |s| = 1 ∧
        g (Pi.single i 1) = s • (Pi.single i 1 : ThreeSpace)) ∧
      ∃ rv rw rz : ℝ, |rv| = 1 ∧ |rw| = 1 ∧ |rz| = 1 ∧
        g (rv • v) = directionV ∧ g (rw • w) = directionW ∧ g (rz • z) = directionZ := by
  first
  | rw [determinant3_of_zero_coordinates v w z hv₀ hw₂] at hdet
    obtain ⟨s₁, s₃, rv, rw, rz, hs₁, hs₃, hrv, hrw, hrz,
        hV₁, hV₂, hW₀, hW₁, hZ₀, hZ₁, hZ₂⟩ :=
      calibration_signs (v 1) (v 2) (w 0) (w 1) (z 0) (z 1) (z 2)
        hv₁ hv₂ hw₀ hw₁ hz₀ hz₁ hz₂ hdet
    let s : ThreeSpace := ![s₁, 1, s₃]
    have hs : ∀ i, |s i| = 1 := by
      intro i
      fin_cases i <;> simp [s, hs₁, hs₃]
    refine ⟨coordinateReflection s hs, coordinateReflection_abs_det s hs,
      fun i => ⟨s i, hs i, coordinateReflection_basis s hs i⟩,
      rv, rw, rz, hrv, hrw, hrz, ?_, ?_, ?_⟩
    · funext i
      change s i * (rv * v i) = directionV i
      fin_cases i
      · simp [s, directionV, hv₀]
      · simpa [s, directionV] using hV₁
      · simpa [s, directionV, mul_comm, mul_left_comm, mul_assoc] using hV₂
    · funext i
      change s i * (rw * w i) = directionW i
      fin_cases i
      · simpa [s, directionW, mul_comm, mul_left_comm, mul_assoc] using hW₀
      · simpa [s, directionW] using hW₁
      · simp [s, directionW, hw₂]
    · funext i
      change s i * (rz * z i) = directionZ i
      fin_cases i
      · simpa [s, directionZ, mul_comm, mul_left_comm, mul_assoc] using hZ₀
      · simpa [s, directionZ] using hZ₁
      · simpa [s, directionZ, mul_comm, mul_left_comm, mul_assoc] using hZ₂


end VolumePolynomials.Holonomy
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FrameCalibration.lean -/

/- BEGIN SOURCE: VolumePolynomials/ShapeEvaluation.lean -/
section


@[expose] public section
noncomputable section

open scoped Pointwise

namespace VolumePolynomials.ShapeConditions

theorem unitWeight_nonneg (i : Label) : ∀ j, (0 : ℝ) ≤ unitWeight i j := by
  first
  | intro j
    simp only [unitWeight]
    split <;> norm_num

theorem unitWeight_eq_single (i : Label) :
    (unitWeight i : Label → ℝ) = Pi.single i 1 := by
  first
  | funext j
    simp [unitWeight, Pi.single_apply]

theorem lastNumericalWeight_nonneg (lam : ℝ) (hlam : 0 ≤ lam) :
    ∀ i, 0 ≤ lastNumericalWeight lam i := by
  first
  | intro i
    exact add_nonneg (mul_nonneg hlam (unitWeight_nonneg bodyC i)) (unitWeight_nonneg e₁ i)

@[simp] theorem weightedSum_unitWeight (K : Label → Body 3) (i : Label) :
    weightedSum K (unitWeight i) = K i := by
  first
  | rw [unitWeight_eq_single, weightedSum_single, one_smul]

@[simp] theorem weightedSum_two (K : Label → Body 3) (i j : Label) :
    weightedSum K (unitWeight i + unitWeight j) = K i + K j := by
  first
  | rw [weightedSum_add K _ _ (unitWeight_nonneg i) (unitWeight_nonneg j),
      weightedSum_unitWeight, weightedSum_unitWeight]

@[simp] theorem weightedSum_three (K : Label → Body 3) (i j k : Label) :
    weightedSum K (unitWeight i + unitWeight j + unitWeight k) = K i + K j + K k := by
  first
  | rw [weightedSum_add K (unitWeight i + unitWeight j) (unitWeight k)
      (fun l => add_nonneg (unitWeight_nonneg i l) (unitWeight_nonneg j l))
      (unitWeight_nonneg k), weightedSum_two, weightedSum_unitWeight]

@[simp] theorem weightedSum_last (K : Label → Body 3) (lam : ℝ) (hlam : 0 ≤ lam) :
    weightedSum K (lastNumericalWeight lam) = lam • K bodyC + K e₁ := by
  first
  | have hweight : lastNumericalWeight lam =
        Pi.single bodyC lam + (unitWeight e₁ : Label → ℝ) := by
      funext i
      simp only [lastNumericalWeight, unitWeight, Pi.add_apply, Pi.single_apply]
      split <;> simp_all
    rw [hweight, weightedSum_add]
    · rw [weightedSum_single, weightedSum_unitWeight]
    · intro i
      simp only [Pi.single_apply]
      split <;> simp_all
    · exact unitWeight_nonneg e₁

theorem extrusionValue_volume (K : Label → Body 3) (w : Label → ℝ) (h : Label)
    (hw : ∀ i, 0 ≤ w i) :
    extrusionValue (volumeFunction K) w h =
      bodyVolume (weightedSum K w + K h) - bodyVolume (weightedSum K w) := by
  first
  | simp only [extrusionValue, volumeFunction]
    rw [weightedSum_add K _ _ hw (unitWeight_nonneg h), weightedSum_unitWeight]

theorem OrdinaryConditions.congr_nonnegative {lam a : ℝ}
    {V W : (Label → ℝ) → ℝ} (hlam : 0 ≤ lam)
    (hVW : ∀ w, (∀ i, 0 ≤ w i) → V w = W w) :
    OrdinaryConditions lam a V ↔ OrdinaryConditions lam a W := by
  first
  | have hunit (i : Label) : V (unitWeight i) = W (unitWeight i) :=
      hVW (unitWeight i) (unitWeight_nonneg i)
    have hpair (i j : Label) :
        V (unitWeight i + unitWeight j) = W (unitWeight i + unitWeight j) :=
      hVW (unitWeight i + unitWeight j)
        (fun k => add_nonneg (unitWeight_nonneg i k) (unitWeight_nonneg j k))
    have htriple (i j k : Label) :
        V (unitWeight i + unitWeight j + unitWeight k) =
          W (unitWeight i + unitWeight j + unitWeight k) :=
      hVW (unitWeight i + unitWeight j + unitWeight k)
        (fun l => add_nonneg
          (add_nonneg (unitWeight_nonneg i l) (unitWeight_nonneg j l))
          (unitWeight_nonneg k l))
    have hlast : V (lastNumericalWeight lam) = W (lastNumericalWeight lam) :=
      hVW (lastNumericalWeight lam) (lastNumericalWeight_nonneg lam hlam)
    have hlast_add (i : Label) :
        V (lastNumericalWeight lam + unitWeight i) =
          W (lastNumericalWeight lam + unitWeight i) :=
      hVW (lastNumericalWeight lam + unitWeight i)
        (fun k => add_nonneg (lastNumericalWeight_nonneg lam hlam k)
          (unitWeight_nonneg i k))
    have hadd_last (i : Label) :
        V (unitWeight i + lastNumericalWeight lam) =
          W (unitWeight i + lastNumericalWeight lam) :=
      hVW (unitWeight i + lastNumericalWeight lam)
        (fun k => add_nonneg (unitWeight_nonneg i k)
          (lastNumericalWeight_nonneg lam hlam k))
    have hadd_last_add (i j : Label) :
        V (unitWeight i + lastNumericalWeight lam + unitWeight j) =
          W (unitWeight i + lastNumericalWeight lam + unitWeight j) :=
      hVW (unitWeight i + lastNumericalWeight lam + unitWeight j)
        (fun k => add_nonneg
          (add_nonneg (unitWeight_nonneg i k) (lastNumericalWeight_nonneg lam hlam k))
          (unitWeight_nonneg j k))
    simp only [OrdinaryConditions, extrusionValue, hunit, hpair, htriple,
      hlast, hlast_add, hadd_last, hadd_last_add]

/-- Exact equivalence of symbolic coefficient tests and their literal geometric
volume evaluations, proved using only weights in the nonnegative orthant. -/
theorem holds_iff_ordinary_volume {lam a : ℝ} {c : Coefficients 9 3}
    {K : Label → Body 3} (hlam : 0 ≤ lam) (hK : Realizes K c) :
    Holds lam a c ↔ OrdinaryConditions lam a (volumeFunction K) := by
  first
  | rw [holds_iff_ordinary]
    exact OrdinaryConditions.congr_nonnegative hlam hK

theorem Holds.ordinary_volume {lam a : ℝ} {c : Coefficients 9 3}
    {K : Label → Body 3} (h : Holds lam a c) (hK : Realizes K c) :
    OrdinaryConditions lam a (volumeFunction K) :=
  (holds_iff_ordinary_volume h.parameter_range.1.le hK).mp h

end VolumePolynomials.ShapeConditions
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/ShapeEvaluation.lean -/

/- BEGIN SOURCE: VolumePolynomials/ShapeNormalization.lean -/
section

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators Pointwise

namespace VolumePolynomials.Holonomy
open ShapeConditions

@[simp] theorem weightedSum_unitWeight_pair (K : Fin 9 → Body 3) (i j : Label) :
    weightedSum K (unitWeight i + unitWeight j) = K i + K j := by
  first
  | rw [weightedSum_add K _ _ (unitWeight_nonneg i) (unitWeight_nonneg j)]
    simp only [weightedSum_unitWeight]

@[simp] theorem weightedSum_unitWeight_triple (K : Fin 9 → Body 3) (i j k : Label) :
    weightedSum K (unitWeight i + unitWeight j + unitWeight k) = K i + K j + K k := by
  first
  | rw [weightedSum_add K (unitWeight i + unitWeight j) (unitWeight k)
      (fun h => add_nonneg (unitWeight_nonneg i h)
      (unitWeight_nonneg j h)) (unitWeight_nonneg k)]
    simp only [weightedSum_unitWeight_pair, weightedSum_unitWeight]

@[simp] theorem volumeFunction_unitWeight_pair (K : Fin 9 → Body 3) (i j : Label) :
    volumeFunction K (unitWeight i + unitWeight j) = bodyVolume (K i + K j) := by
  first
  | simp only [volumeFunction, weightedSum_unitWeight_pair]

@[simp] theorem volumeFunction_unitWeight_triple (K : Fin 9 → Body 3) (i j k : Label) :
    volumeFunction K (unitWeight i + unitWeight j + unitWeight k) =
      bodyVolume (K i + K j + K k) := by
  first
  | simp only [volumeFunction, weightedSum_unitWeight_triple]

/-- The frame and plane constraints read from literal volume evaluations.
This is a proved consequence of `OrdinaryConditions`, not an extra hypothesis
in the eventual shape-forcing theorem. -/
structure BasicCalibration (K : Fin 9 → Body 3) : Prop where
  segmentZero : ∀ i : Fin 6, ∀ j : Fin 3,
    bodyVolume (K (segmentIndex i) + K (frameIndex j)) = 0
  frameVolume : bodyVolume (K e₁ + K e₂ + K e₃) = 1
  v₀ : bodyVolume (K sᵥ + K e₂ + K e₃) = 0
  v₁ : bodyVolume (K sᵥ + K e₁ + K e₃) = 1
  v₂ : bodyVolume (K sᵥ + K e₁ + K e₂) = 1
  w₀ : bodyVolume (K s𝓌 + K e₂ + K e₃) = 1
  w₁ : bodyVolume (K s𝓌 + K e₁ + K e₃) = 1
  w₂ : bodyVolume (K s𝓌 + K e₁ + K e₂) = 0
  z₀ : bodyVolume (K s𝓏 + K e₂ + K e₃) = 1
  z₁ : bodyVolume (K s𝓏 + K e₁ + K e₃) = (2 / 3 : ℝ)
  z₂ : bodyVolume (K s𝓏 + K e₁ + K e₂) = 1
  obliqueVolume : bodyVolume (K sᵥ + K s𝓌 + K s𝓏) = (4 / 3 : ℝ)
  planeA : bodyVolume (K bodyA + K e₁ + K e₂) = 0
  planeB : bodyVolume (K bodyB + K e₁ + K e₃) = 0
  planeC : bodyVolume (K bodyC + K e₂ + K e₃) = 0

theorem OrdinaryConditions.basicCalibration {lam a : ℝ} {K : Fin 9 → Body 3}
    (h : OrdinaryConditions lam a (volumeFunction K)) : BasicCalibration K := by
  first
  | obtain ⟨hf, hv₀, hv₁, hv₂, hw₀, hw₁, hw₂, hz₀, hz₁, hz₂,
      hs, hA, hB, hC, _⟩ := h.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simpa only [volumeFunction_unitWeight_pair] using h.1 i j
    all_goals
      first
      | simpa only [volumeFunction_unitWeight_triple] using hf
      | simpa only [volumeFunction_unitWeight_triple] using hv₀
      | simpa only [volumeFunction_unitWeight_triple] using hv₁
      | simpa only [volumeFunction_unitWeight_triple] using hv₂
      | simpa only [volumeFunction_unitWeight_triple] using hw₀
      | simpa only [volumeFunction_unitWeight_triple] using hw₁
      | simpa only [volumeFunction_unitWeight_triple] using hw₂
      | simpa only [volumeFunction_unitWeight_triple] using hz₀
      | simpa only [volumeFunction_unitWeight_triple] using hz₁
      | simpa only [volumeFunction_unitWeight_triple] using hz₂
      | simpa only [volumeFunction_unitWeight_triple] using hs
      | simpa only [volumeFunction_unitWeight_triple] using hA
      | simpa only [volumeFunction_unitWeight_triple] using hB
      | simpa only [volumeFunction_unitWeight_triple] using hC

theorem BasicCalibration.segments {K : Fin 9 → Body 3} (h : BasicCalibration K)
    (hzero : ∀ i, (0 : ThreeSpace) ∈ K i) :
    ∀ i : Fin 6, ∃ x y : ThreeSpace,
      x ∈ K (segmentIndex i) ∧ y ∈ K (segmentIndex i) ∧
      K (segmentIndex i) = segmentBody x y := by
  first
  | intro i
    obtain ⟨x, y, hx, hy, hxy⟩ := body_is_segment_of_three_zero_volumes
      (K (segmentIndex i)) (K e₁) (K e₂) (K e₃)
      (hzero _) (hzero _) (hzero _) (hzero _)
      (h.segmentZero i 0) (h.segmentZero i 1) (h.segmentZero i 2)
      (by rw [h.frameVolume]; exact zero_lt_one)
    exact ⟨x, y, hx, hy, body_eq_segmentBody hxy⟩

/-- Independent translations put every body through the origin and put an
endpoint of each of the six forced segments at the origin. -/
theorem normalize_segment_origins {lam a : ℝ} (K : Label → Body 3)
    (hcond : OrdinaryConditions lam a (volumeFunction K)) :
    ∃ L : Label → Body 3, ∃ u : Fin 6 → ThreeSpace,
      AffinelyNormalized K L ∧
      (∀ i, (0 : ThreeSpace) ∈ L i) ∧
      (∀ i, L (segmentIndex i) = segmentBody 0 (u i)) ∧
      OrdinaryConditions lam a (volumeFunction L) := by
  first
  | classical
    choose p hp using fun i => (K i).nonempty
    let K₀ : Label → Body 3 := fun i => translateBody (-p i) (K i)
    have hK₀ : AffinelyNormalized K K₀ := AffinelyNormalized.of_translate K _
    have hz₀ : ∀ i, (0 : ThreeSpace) ∈ K₀ i :=
      fun i => zero_mem_translateBody_neg (hp i)
    have hc₀ : OrdinaryConditions lam a (volumeFunction K₀) := by
      rw [hK₀.volumeFunction_eq]
      exact hcond
    choose x y hx hy hxy using BasicCalibration.segments
      (OrdinaryConditions.basicCalibration hc₀) hz₀
    let t : Label → ThreeSpace := fun i => if h : i.val < 6 then -x ⟨i.val, h⟩ else 0
    let L : Label → Body 3 := fun i => translateBody (t i) (K₀ i)
    have hL : AffinelyNormalized K₀ L := AffinelyNormalized.of_translate K₀ t
    refine ⟨L, fun i => y i - x i, hK₀.trans hL, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < 6
      · let j : Fin 6 := ⟨i.val, hi⟩
        have hji : segmentIndex j = i := Fin.ext rfl
        have hx' : x j ∈ K₀ i := by rw [← hji]; exact hx j
        simpa only [L, t, dif_pos hi] using zero_mem_translateBody_neg hx'
      · simpa only [L, t, dif_neg hi, translateBody_zero] using hz₀ i
    · intro i
      have ht : t (segmentIndex i) = -x i := by
        simp only [t, segmentIndex, Fin.coe_castLE, dif_pos i.isLt]
      change translateBody (t (segmentIndex i)) (K₀ (segmentIndex i)) = _
      rw [ht, hxy i, translate_segmentBody, neg_add_cancel, neg_add_eq_sub]
    · rw [hL.volumeFunction_eq]
      exact hc₀

/-- A common determinant-one change of coordinates fixes the frame vectors
exactly.  Its hypotheses still concern the actual nine convex bodies. -/
theorem normalize_coordinate_frame {lam a : ℝ} (K : Label → Body 3)
    (hcond : OrdinaryConditions lam a (volumeFunction K)) :
    ∃ L : Label → Body 3, ∃ u : Fin 6 → ThreeSpace,
      AffinelyNormalized K L ∧
      (∀ i, (0 : ThreeSpace) ∈ L i) ∧
      (∀ i, L (segmentIndex i) = segmentBody 0 (u i)) ∧
      (∀ i : Fin 3, u (i.castLE (by decide)) = axis i) ∧
      OrdinaryConditions lam a (volumeFunction L) := by
  first
  | obtain ⟨P, v, hKP, hzero, hseg, hP⟩ := normalize_segment_origins K hcond
    let vf : Fin 3 → ThreeSpace := fun i => v (i.castLE (by decide))
    have hframe : bodyVolume (∑ i, segmentBody 0 (vf i)) = 1 := by
      simp only [Fin.sum_univ_three, vf, ← hseg, segmentIndex]
      change bodyVolume (P e₁ + P e₂ + P e₃) = 1
      exact (OrdinaryConditions.basicCalibration hP).frameVolume
    obtain ⟨g, hg, hgv⟩ := normalize_origin_segment_frame vf hframe
    let L : Label → Body 3 := fun i => mapBody g.toContinuousLinearMap (P i)
    have hPL : AffinelyNormalized P L := AffinelyNormalized.of_map P g hg
    refine ⟨L, fun i => g (v i), hKP.trans hPL, ?_, ?_, ?_, ?_⟩
    · intro i
      exact ⟨0, hzero i, map_zero g⟩
    · intro i
      change mapBody g.toContinuousLinearMap (P (segmentIndex i)) = _
      rw [hseg, map_segmentBody, map_zero]
      change segmentBody (0 : Space 3) (g (v i)) = segmentBody 0 (g (v i))
      rfl
    · exact hgv
    · rw [hPL.volumeFunction_eq]
      exact hP

/-- A linear map preserving all three coordinate axes preserves each of the
three coordinate planes. -/
theorem coordinate_zero_of_axis_preserving (g : ThreeSpace →L[ℝ] ThreeSpace)
    (hg : ∀ i : Fin 3, ∃ s : ℝ, g (axis i) = s • axis i)
    (x : ThreeSpace) (k : Fin 3) (hx : x k = 0) : g x k = 0 := by
  first
  | classical
    have hdecomp : x = ∑ i : Fin 3, x i • axis i := by
      ext j
      simp [axis, Pi.single_apply]
    rw [hdecomp, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨s, hs⟩ := hg i
    by_cases hik : i = k
    · subst i
      simp only [hx, zero_mul]
    · rw [hs]
      simp [axis, Pi.single_apply, hik, Ne.symm hik]

theorem mapBody_zero_mem (g : ThreeSpace →L[ℝ] ThreeSpace) {K : Body 3}
    (hK : (0 : ThreeSpace) ∈ K) : (0 : ThreeSpace) ∈ mapBody g K :=
  ⟨0, hK, map_zero g⟩

theorem mapBody_coordinate_zero (g : ThreeSpace →L[ℝ] ThreeSpace)
    (hg : ∀ i : Fin 3, ∃ s : ℝ, g (axis i) = s • axis i)
    {K : Body 3} {k : Fin 3} (hK : ∀ x ∈ K, x k = 0) :
    ∀ x ∈ mapBody g K, x k = 0 := by
  first
  | rintro _ ⟨x, hx, rfl⟩
    exact coordinate_zero_of_axis_preserving g hg x k (hK x hx)

/-- Complete calibration from the finite volume tests.  No segment, plane,
normalization, or Minkowski equality is assumed in this statement. -/
theorem normalize_shape_conditions (lam a : ℝ) (K : Label → Body 3)
    (hcond : OrdinaryConditions lam a (volumeFunction K)) :
    ∃ L, AffinelyNormalized K L ∧ IsCalibratedTuple L := by
  first
  | classical
    obtain ⟨Q, u, hKQ, hz, hseg, haxis, hQ⟩ := normalize_coordinate_frame K hcond
    have hc : BasicCalibration Q := OrdinaryConditions.basicCalibration hQ
    have hu₀ : u 0 = axis 0 := by
      have h := haxis 0
      change u 0 = axis 0 at h
      exact h
    have hu₁ : u 1 = axis 1 := by
      have h := haxis 1
      change u 1 = axis 1 at h
      exact h
    have hu₂ : u 2 = axis 2 := by
      have h := haxis 2
      change u 2 = axis 2 at h
      exact h
    have he₁ : Q e₁ = segmentBody 0 (axis 0) := by
      have h := hseg 0
      change Q e₁ = segmentBody 0 (u 0) at h
      exact h.trans (congrArg (segmentBody 0) hu₀)
    have he₂ : Q e₂ = segmentBody 0 (axis 1) := by
      have h := hseg 1
      change Q e₂ = segmentBody 0 (u 1) at h
      exact h.trans (congrArg (segmentBody 0) hu₁)
    have he₃ : Q e₃ = segmentBody 0 (axis 2) := by
      have h := hseg 2
      change Q e₃ = segmentBody 0 (u 2) at h
      exact h.trans (congrArg (segmentBody 0) hu₂)
    have hv : Q sᵥ = segmentBody 0 (u 3) := hseg 3
    have hw : Q s𝓌 = segmentBody 0 (u 4) := hseg 4
    have hzseg : Q s𝓏 = segmentBody 0 (u 5) := hseg 5
    have hv₀ : u 3 0 = 0 := by
      have h := hc.v₀
      simp only [hv, he₂, he₃, axis, volume_coordinate_test₁] at h
      exact abs_eq_zero.mp h
    have hv₁ : |u 3 1| = 1 := by
      simpa only [hv, he₁, he₃, axis, volume_coordinate_test₂] using hc.v₁
    have hv₂ : |u 3 2| = 1 := by
      simpa only [hv, he₁, he₂, axis, volume_coordinate_test₃] using hc.v₂
    have hw₀ : |u 4 0| = 1 := by
      simpa only [hw, he₂, he₃, axis, volume_coordinate_test₁] using hc.w₀
    have hw₁ : |u 4 1| = 1 := by
      simpa only [hw, he₁, he₃, axis, volume_coordinate_test₂] using hc.w₁
    have hw₂ : u 4 2 = 0 := by
      have h := hc.w₂
      simp only [hw, he₁, he₂, axis, volume_coordinate_test₃] at h
      exact abs_eq_zero.mp h
    have hz₀ : |u 5 0| = 1 := by
      simpa only [hzseg, he₂, he₃, axis, volume_coordinate_test₁] using hc.z₀
    have hz₁ : |u 5 1| = (2 / 3 : ℝ) := by
      simpa only [hzseg, he₁, he₃, axis, volume_coordinate_test₂] using hc.z₁
    have hz₂ : |u 5 2| = 1 := by
      simpa only [hzseg, he₁, he₂, axis, volume_coordinate_test₃] using hc.z₂
    have hd : |determinant3 (u 3) (u 4) (u 5)| = (4 / 3 : ℝ) := by
      simpa only [hv, hw, hzseg, volume_three_origin_segments] using hc.obliqueVolume
    obtain ⟨g, hg, hga, rv, rw, rz, hrv, hrw, hrz, hgv, hgw, hgz⟩ :=
      calibrate_vectors (u 3) (u 4) (u 5)
        hv₀ hv₁ hv₂ hw₀ hw₁ hw₂ hz₀ hz₁ hz₂ hd
    have hga' : ∀ i : Fin 3, ∃ s : ℝ, g (axis i) = s • axis i :=
      fun i => ⟨(hga i).choose, (hga i).choose_spec.2⟩
    have hplaneA : ∀ x ∈ Q bodyA, x 2 = 0 := by
      apply coordinate_eq_zero_of_volume_zero (Q bodyA) 0 1 2
        (by decide) (by decide) (by decide) (hz bodyA)
      simpa only [he₁, he₂, coordinateSegment, axis] using hc.planeA
    have hplaneB : ∀ x ∈ Q bodyB, x 1 = 0 := by
      apply coordinate_eq_zero_of_volume_zero (Q bodyB) 0 2 1
        (by decide) (by decide) (by decide) (hz bodyB)
      simpa only [he₁, he₃, coordinateSegment, axis] using hc.planeB
    have hplaneC : ∀ x ∈ Q bodyC, x 0 = 0 := by
      apply coordinate_eq_zero_of_volume_zero (Q bodyC) 1 2 0
        (by decide) (by decide) (by decide) (hz bodyC)
      simpa only [he₂, he₃, coordinateSegment, axis] using hc.planeC
    let R : Label → Body 3 := fun i => mapBody g.toContinuousLinearMap (Q i)
    let t : Label → ThreeSpace := fun i => if h : i.val < 6 then
      -(1 / 2 : ℝ) • g (u ⟨i.val, h⟩) else 0
    let L : Label → Body 3 := fun i => translateBody (t i) (R i)
    have hQR : AffinelyNormalized Q R := AffinelyNormalized.of_map Q g hg
    have hRL : AffinelyNormalized R L := AffinelyNormalized.of_translate R t
    refine ⟨L, (hKQ.trans hQR).trans hRL, ?_⟩
    have hLseg : ∀ i : Fin 6, L (segmentIndex i) = centeredBody (g (u i)) := by
      intro i
      have ht : t (segmentIndex i) = -(1 / 2 : ℝ) • g (u i) := by
        simp only [t, segmentIndex, Fin.coe_castLE, dif_pos i.isLt]
      change translateBody (t (segmentIndex i))
        (mapBody g.toContinuousLinearMap (Q (segmentIndex i))) = _
      rw [ht, hseg, map_segmentBody, map_zero]
      change translateBody (-(1 / 2 : ℝ) • g (u i)) (segmentBody 0 (g (u i))) =
        centeredBody (g (u i))
      exact (centeredBody_eq_translate (g (u i))).symm
    have hLA : L bodyA = R bodyA := by simp [L, t, bodyA]
    have hLB : L bodyB = R bodyB := by simp [L, t, bodyB]
    have hLC : L bodyC = R bodyC := by simp [L, t, bodyC]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hLseg]
      fin_cases i
      · obtain ⟨s, hs, he⟩ := hga 0
        change centeredBody (g (u 0)) = centeredBody (axis 0)
        change g (axis 0) = s • axis 0 at he
        rw [hu₀, he, centeredBody_smul_sign s hs]
      · obtain ⟨s, hs, he⟩ := hga 1
        change centeredBody (g (u 1)) = centeredBody (axis 1)
        change g (axis 1) = s • axis 1 at he
        rw [hu₁, he, centeredBody_smul_sign s hs]
      · obtain ⟨s, hs, he⟩ := hga 2
        change centeredBody (g (u 2)) = centeredBody (axis 2)
        change g (axis 2) = s • axis 2 at he
        rw [hu₂, he, centeredBody_smul_sign s hs]
      · change centeredBody (g (u 3)) = centeredBody directionV
        calc
          centeredBody (g (u 3)) = centeredBody (rv • g (u 3)) :=
            (centeredBody_smul_sign rv hrv _).symm
          _ = centeredBody (g (rv • u 3)) := congrArg centeredBody (map_smul g rv (u 3)).symm
          _ = centeredBody directionV := congrArg centeredBody hgv
      · change centeredBody (g (u 4)) = centeredBody directionW
        calc
          centeredBody (g (u 4)) = centeredBody (rw • g (u 4)) :=
            (centeredBody_smul_sign rw hrw _).symm
          _ = centeredBody (g (rw • u 4)) := congrArg centeredBody (map_smul g rw (u 4)).symm
          _ = centeredBody directionW := congrArg centeredBody hgw
      · change centeredBody (g (u 5)) = centeredBody directionZ
        calc
          centeredBody (g (u 5)) = centeredBody (rz • g (u 5)) :=
            (centeredBody_smul_sign rz hrz _).symm
          _ = centeredBody (g (rz • u 5)) := congrArg centeredBody (map_smul g rz (u 5)).symm
          _ = centeredBody directionZ := congrArg centeredBody hgz
    · rw [hLA]
      exact mapBody_zero_mem _ (hz bodyA)
    · rw [hLB]
      exact mapBody_zero_mem _ (hz bodyB)
    · rw [hLC]
      exact mapBody_zero_mem _ (hz bodyC)
    · rw [hLA]
      exact mapBody_coordinate_zero _ hga' hplaneA
    · rw [hLB]
      exact mapBody_coordinate_zero _ hga' hplaneB
    · rw [hLC]
      exact mapBody_coordinate_zero _ hga' hplaneC

end VolumePolynomials.Holonomy
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/ShapeNormalization.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Convex/Prod.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Fibers of convex subsets of products

For a convex set `s ⊆ V × W`, each fiber `Prod.mk v ⁻¹' s` is convex, and a convex combination
of two fibers, formed by pointwise Minkowski operations, lies in the fiber over the
corresponding convex combination of base points. The second inclusion is the set-level input
for Brunn's concavity principle, which compares fiber volumes by the Brunn–Minkowski inequality.
-/

public section

open Set
open scoped Pointwise

variable {𝕜 V W : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
  [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid W] [Module 𝕜 W] {s : Set (V × W)}

/-- The fibers of a convex subset of a product are convex. -/
theorem Convex.preimage_prodMk (hs : Convex 𝕜 s) (v : V) : Convex 𝕜 (Prod.mk v ⁻¹' s) := by
  first
  | intro y hy z hz a b ha hb hab
    simpa only [mem_preimage, Prod.smul_mk, Prod.mk_add_mk, Convex.combo_self hab] using
      hs hy hz ha hb hab

/-- A convex combination of two fibers of a convex set lies in the fiber over the convex
combination of the base points. -/
theorem Convex.smul_preimage_prodMk_add_smul_preimage_prodMk_subset (hs : Convex 𝕜 s) (p q : V)
    {a b : 𝕜} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • (Prod.mk p ⁻¹' s) + b • (Prod.mk q ⁻¹' s) ⊆ Prod.mk (a • p + b • q) ⁻¹' s := by
  first
  | rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    simpa only [mem_preimage, Prod.smul_mk, Prod.mk_add_mk] using hs hy hz ha hb hab
end -- closes the original EOF section from source line 19
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Convex/Prod.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/InnerProductSpace/Projection/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/


/-!
# Products and norms of orthogonal projections

For submodules `U` and `V` of an inner product space admitting orthogonal projections `P_U` and
`P_V`, the two products `P_U P_V` and `P_V P_U` have the same operator norm. Since
`P_V P_U = (P_U P_V)†`, this is the identity `‖T‖ = ‖T†‖`, stated here without any completeness
hypothesis on the ambient space, where the adjoint of a bounded operator need not exist.

A map `T P_U` that factors through the projection onto a finite-dimensional `U` has rank at most
`dim U`. For subspaces `U` and `V` of the same finite dimension, `U ⊓ Vᗮ` and `V ⊓ Uᗮ` have the
same dimension. The orthogonal complement of a nonzero vector has codimension one, and fewer than
`dim E` vectors have a common nonzero orthogonal vector, which may be taken of norm one.

For finite-dimensional `U` and `V` with `dim V ≤ dim U`, a lower bound `k ‖u‖² ≤ ‖P_V u‖²` for
`u ∈ U` transfers to the same lower bound `k ‖v‖² ≤ ‖P_U v‖²` for `v ∈ V`.

The projection `P_U v` is the point of `v + Uᗮ` of least norm, and it is the only one: a vector
`w` with `‖w‖ ≤ ‖P_U w‖` equals `P_U w`. Equivalently, `v ∈ U` exactly when adding a vector of
`Uᗮ` never decreases the norm of `v`.

Since the kernel of `P_V` is `Vᗮ`, the projection `P_V` is injective on `U` exactly when no
nonzero vector of `U` is orthogonal to `V`.

Compressing the square of the difference `P_U - P_V` to `U`, from either side, gives
`P_U - P_U P_V P_U`.

A linear map agrees with its composition with the orthogonal projection onto the orthogonal
complement of its kernel whenever the kernel admits an orthogonal projection.

## Provenance

The submodule inclusion-adjoint identity is adapted from
`ForTauCeti/Analysis/InnerProductSpace/SinTheta/Perturbation.lean` in the
AIQ-Kitware DKPS formalization (Apache-2.0; Jon Crall and GPT-6).

## Main results

* `Submodule.adjoint_subtype`: the adjoint of subspace inclusion is orthogonal projection
  onto that subspace.
* `Submodule.adjoint_orthogonalProjectionOnto_toLinearMap`: the adjoint of restricted
  orthogonal projection is subspace inclusion.
* `Submodule.norm_starProjection_comp_starProjection_comm`: `‖P_U P_V‖ = ‖P_V P_U‖`.
* `Submodule.finrank_range_comp_starProjection_le`: `rank (T P_U) ≤ dim U`.
* `Submodule.finrank_inf_orthogonal_comm`: `dim (U ⊓ Vᗮ) = dim (V ⊓ Uᗮ)` when `dim U = dim V`.
* `Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one`: `dim (𝕜 ∙ v)ᗮ = dim E - 1`
  for a nonzero vector `v`.
* `TauCeti.exists_ne_zero_forall_inner_eq_zero_of_card_lt_finrank`,
  `TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank`: fewer than `dim E` vectors
  have a common nonzero, and hence a common unit, orthogonal vector.
* `TauCeti.ne_neg_of_inner_eq_zero`: a vector orthogonal to a nonzero vector `b` is not `-b`.
* `Submodule.mul_norm_sq_le_norm_starProjection_sq_of_finrank_le`: for finite-dimensional
  subspaces with `dim V ≤ dim U`, a lower bound on `‖P_V u‖²` over `U` transfers to the same
  bound on `‖P_U v‖²` over `V`.
* `Submodule.eq_starProjection_of_norm_le`: a vector whose norm is at most that of its projection
  is its projection.
* `Submodule.mem_iff_forall_mem_orthogonal_norm_le_norm_add`: `v ∈ U` if and only if
  `‖v‖ ≤ ‖v + w‖` for every `w ∈ Uᗮ`.
* `Submodule.injOn_starProjection_iff_disjoint`: `P_V` is injective on `U` if and only if
  `U ⊓ Vᗮ = ⊥`.
* `Submodule.starProjection_sub_starProjection_sq_mul_starProjection`,
  `Submodule.starProjection_mul_starProjection_sub_starProjection_sq`:
  `(P_U - P_V)² P_U = P_U (P_U - P_V)² = P_U - P_U P_V P_U`.
* `LinearMap.apply_sub_starProjection_ker`,
  `ContinuousLinearMap.comp_starProjection_orthogonal_ker`: maps ignore their kernel component.
-/

public section

noncomputable section

namespace Submodule

open ContinuousLinearMap
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- One half of `norm_starProjection_comp_starProjection_comm`. -/
private theorem norm_starProjection_comp_starProjection_le :
    ‖U.starProjection ∘L V.starProjection‖ ≤ ‖V.starProjection ∘L U.starProjection‖ := by
  first
    -- For `y = P_U P_V x`, `‖y‖² = Re ⟪x, P_V P_U y⟫` because both projections are symmetric and
    -- `P_U y = y`.
  | refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    set y := U.starProjection (V.starProjection x)
    have hy : U.starProjection y = y := starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)
    have hinner : ⟪y, y⟫_𝕜 = ⟪x, V.starProjection y⟫_𝕜 :=
      calc ⟪y, y⟫_𝕜 = ⟪V.starProjection x, U.starProjection y⟫_𝕜 :=
            inner_starProjection_left_eq_right U _ _
        _ = ⟪x, V.starProjection y⟫_𝕜 := by rw [hy, inner_starProjection_left_eq_right]
    have key : ‖y‖ * ‖y‖ ≤ ‖V.starProjection ∘L U.starProjection‖ * ‖x‖ * ‖y‖ := by
      calc ‖y‖ * ‖y‖ = RCLike.re ⟪x, V.starProjection y⟫_𝕜 := by
            rw [← inner_self_eq_norm_mul_norm (𝕜 := 𝕜), hinner]
        _ ≤ ‖x‖ * ‖(V.starProjection ∘L U.starProjection) y‖ := by
            rw [comp_apply, hy]
            exact re_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖V.starProjection ∘L U.starProjection‖ * ‖y‖) := by
            gcongr
            exact le_opNorm _ _
        _ = ‖V.starProjection ∘L U.starProjection‖ * ‖x‖ * ‖y‖ := by ring
    rcases (norm_nonneg y).eq_or_lt with h | h
    · rw [comp_apply, ← h]
      positivity
    · exact le_of_mul_le_mul_right key h

/-- The two products of a pair of orthogonal projections have the same operator norm, that is,
`‖T‖ = ‖T†‖` for `T = P_U P_V`. No completeness of `E` is assumed. -/
theorem norm_starProjection_comp_starProjection_comm :
    ‖U.starProjection ∘L V.starProjection‖ = ‖V.starProjection ∘L U.starProjection‖ :=
  (norm_starProjection_comp_starProjection_le U V).antisymm
    (norm_starProjection_comp_starProjection_le V U)

/-- A map `T P_U` that factors through the projection onto `U` has rank at most `dim U`. -/
theorem finrank_range_comp_starProjection_le {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [FiniteDimensional 𝕜 U] (T : E →ₗ[𝕜] F) :
    Module.finrank 𝕜 (LinearMap.range (T ∘ₗ (U.starProjection : E →ₗ[𝕜] E))) ≤
      Module.finrank 𝕜 U := by
  first
  | rw [LinearMap.range_comp, range_starProjection]
    exact finrank_map_le _ _

omit [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] in
/-- For finite-dimensional subspaces of the same dimension, `U ⊓ Vᗮ` and `V ⊓ Uᗮ` have the same
dimension. -/
theorem finrank_inf_orthogonal_comm [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V]
    (h : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    Module.finrank 𝕜 ↥(U ⊓ Vᗮ) = Module.finrank 𝕜 ↥(V ⊓ Uᗮ) := by
  first
    -- `U ⊓ Vᗮ` and `V ⊓ Uᗮ` are the kernels of `P_V|_U : U → V` and of its adjoint `P_U|_V`, and a
    -- map and its adjoint have the same rank.
  | have hker (U V : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] :
        Module.finrank 𝕜 ↥(U ⊓ Vᗮ) = Module.finrank 𝕜
          (LinearMap.ker (V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype)) := by
      rw [LinearMap.ker_comp, ← map_comap_subtype, finrank_map_subtype_eq]
      exact congrArg (fun W : Submodule 𝕜 E ↦ Module.finrank 𝕜 (W.comap U.subtype))
        ker_orthogonalProjectionOnto.symm
    let T : U →ₗ[𝕜] V := V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype
    have hT : T.adjoint = U.orthogonalProjectionOnto.toLinearMap ∘ₗ V.subtype :=
      ((LinearMap.eq_adjoint_iff _ _).2 fun v u ↦ by simp [T]).symm
    have h₁ := T.finrank_range_add_finrank_ker
    have h₂ := T.adjoint.finrank_range_add_finrank_ker
    rw [T.finrank_range_adjoint, hT, ← hker] at h₂
    rw [← hker] at h₁
    omega

/-- In a finite-dimensional inner product space, the orthogonal complement of the span of a
nonzero vector has codimension one. Unlike `Submodule.finrank_orthogonal_span_singleton`, the
dimension of the ambient space is not fixed in advance. -/
theorem finrank_orthogonal_span_singleton_eq_finrank_sub_one [FiniteDimensional 𝕜 E] {v : E}
    (hv : v ≠ 0) : Module.finrank 𝕜 (𝕜 ∙ v)ᗮ = Module.finrank 𝕜 E - 1 := by
  first
  | have := Module.finrank_pos_iff_exists_ne_zero (R := 𝕜).2 ⟨v, hv⟩
    exact finrank_add_finrank_orthogonal' <| by rw [finrank_span_singleton hv]; omega

/-- For finite-dimensional subspaces with `dim V ≤ dim U`, a lower bound `k ‖u‖² ≤ ‖P_V u‖²` on
the cosines of `U` towards `V` transfers to the same lower bound for `V` towards `U`. -/
theorem mul_norm_sq_le_norm_starProjection_sq_of_finrank_le [FiniteDimensional 𝕜 U]
    [FiniteDimensional 𝕜 V] (h : Module.finrank 𝕜 V ≤ Module.finrank 𝕜 U) {k : ℝ}
    (hU : ∀ u ∈ U, k * ‖u‖ ^ 2 ≤ ‖V.starProjection u‖ ^ 2) {v : E} (hv : v ∈ V) :
    k * ‖v‖ ^ 2 ≤ ‖U.starProjection v‖ ^ 2 := by
  first
  | rcases le_or_gt k 0 with hk | hk
    · exact (mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)).trans (sq_nonneg _)
    -- For `k > 0`, `P_V` maps `U` injectively, so `dim U ≤ dim V`; by the dimension hypothesis the
    -- dimensions agree and `P_V` maps `U` onto `V`.
    let T : U →ₗ[𝕜] V := V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype
    have hT : Function.Injective T := by
      refine (injective_iff_map_eq_zero T).mpr fun u hu => ?_
      have h0 : V.starProjection u = 0 := by
        simpa [T] using congrArg (Subtype.val : V → E) hu
      have := hU u u.2
      rw [h0, norm_zero, zero_pow two_ne_zero] at this
      have : ‖(u : E)‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right this hk) (sq_nonneg _)
      simpa using this
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective hT) h)).mp hT ⟨v, hv⟩
    have hPw : V.starProjection w = v := by
      simpa [T] using congrArg (Subtype.val : V → E) hw
    -- The preimage `w ∈ U` of `v` gives `‖v‖² = ⟪P_U v, w⟫ ≤ ‖P_U v‖ ‖w‖`.
    have hinner : ‖v‖ ^ 2 ≤ ‖U.starProjection v‖ * ‖(w : E)‖ := by
      have : ⟪U.starProjection v, (w : E)⟫_𝕜 = ⟪v, v⟫_𝕜 := calc
        _ = ⟪v, U.starProjection w⟫_𝕜 := inner_starProjection_left_eq_right U v w
        _ = ⟪V.starProjection v, (w : E)⟫_𝕜 := by
          rw [starProjection_eq_self_iff.mpr w.2, starProjection_eq_self_iff.mpr hv]
        _ = ⟪v, v⟫_𝕜 := by rw [inner_starProjection_left_eq_right, hPw]
      have h := norm_inner_le_norm (𝕜 := 𝕜) (U.starProjection v) (w : E)
      rwa [this, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
    -- Combined with `k ‖w‖² ≤ ‖P_V w‖² = ‖v‖²`, this gives `k ‖v‖⁴ ≤ ‖P_U v‖² ‖v‖²`.
    have hw' := hU w w.2
    rw [hPw] at hw'
    rcases (norm_nonneg v).eq_or_lt with hv0 | hv0
    · rw [← hv0, zero_pow two_ne_zero, mul_zero]
      positivity
    have hv2 : 0 < ‖v‖ ^ 2 := by positivity
    nlinarith [norm_nonneg (U.starProjection v), norm_nonneg (w : E),
      mul_le_mul_of_nonneg_left hw' (sq_nonneg ‖U.starProjection v‖),
      pow_le_pow_left₀ (by positivity) hinner 2]

/-- A vector whose norm is at most that of its orthogonal projection onto `U` is that projection,
since the projection never increases the norm and only fixes the norm of vectors of `U`. -/
theorem eq_starProjection_of_norm_le {w : E} (hw : ‖w‖ ≤ ‖U.starProjection w‖) :
    w = U.starProjection w :=
  (starProjection_eq_self_iff.2 ((U.mem_iff_norm_starProjection w).2
    ((U.norm_starProjection_apply_le w).antisymm hw))).symm

/-- A vector lies in `U` if and only if adding a vector of `Uᗮ` never decreases its norm. -/
theorem mem_iff_forall_mem_orthogonal_norm_le_norm_add {v : E} :
    v ∈ U ↔ ∀ w ∈ Uᗮ, ‖v‖ ≤ ‖v + w‖ := by
  first
  | refine ⟨fun hv w hw ↦ ?_, fun h ↦ ?_⟩
    · -- Pythagoras: `‖v + w‖² = ‖v‖² + ‖w‖²`.
      refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v w
        (inner_right_of_mem_orthogonal hv hw)]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    · have hle := h _ (sub_mem_comm_iff.1 (U.sub_starProjection_mem_orthogonal v))
      rw [add_sub_cancel] at hle
      rw [U.eq_starProjection_of_norm_le hle]
      exact U.starProjection_apply_mem v

omit [U.HasOrthogonalProjection] in
/-- The orthogonal projection onto `V` is injective on `U` exactly when `U ⊓ Vᗮ = ⊥`, since its
kernel is `Vᗮ`. -/
theorem injOn_starProjection_iff_disjoint :
    Set.InjOn V.starProjection U ↔ Disjoint U Vᗮ := by
  first
  | simpa using (LinearMap.disjoint_ker_iff_injOn (f := (V.starProjection : E →ₗ[𝕜] E))
      (p := U)).symm

/-- Compressing `(P_U - P_V)²` to `U` on the right gives `P_U - P_U P_V P_U`. -/
theorem starProjection_sub_starProjection_sq_mul_starProjection :
    (U.starProjection - V.starProjection) ^ 2 * U.starProjection =
      U.starProjection - U.starProjection * V.starProjection * U.starProjection := by
  first
  | have hP := U.isIdempotentElem_starProjection
    have hQ := V.isIdempotentElem_starProjection
    simp only [sq, sub_mul, mul_sub, mul_assoc, hP.eq, hQ.mul_self_mul]
    abel

/-- Compressing `(P_U - P_V)²` to `U` on the left gives `P_U - P_U P_V P_U`. -/
theorem starProjection_mul_starProjection_sub_starProjection_sq :
    U.starProjection * (U.starProjection - V.starProjection) ^ 2 =
      U.starProjection - U.starProjection * V.starProjection * U.starProjection := by
  first
  | have hP := U.isIdempotentElem_starProjection
    have hQ := V.isIdempotentElem_starProjection
    simp only [sq, sub_mul, mul_sub, mul_assoc, hP.eq, hQ.eq, hP.mul_self_mul]
    abel

/-- The adjoint of the inclusion `U → E` is the orthogonal projection `E → U`.
Both maps are regarded as finite-dimensional algebraic linear maps. -/
@[simp]
theorem adjoint_subtype [FiniteDimensional 𝕜 E] :
    LinearMap.adjoint U.subtype = U.orthogonalProjectionOnto.toLinearMap := by
  first
  | rw [eq_comm]
    apply (LinearMap.eq_adjoint_iff
      U.orthogonalProjectionOnto.toLinearMap U.subtype).2
    intro x y
    -- Identify the ambient action of the restricted orthogonal projection with
    -- `starProjection`; the inner-product identity is then a projection property.
    change ⟪U.starProjection x, (y : E)⟫_𝕜 = ⟪x, (y : E)⟫_𝕜
    rw [U.inner_starProjection_left_eq_right,
      U.starProjection_eq_self_iff.mpr y.2]

/-- The algebraic adjoint of the orthogonal projection `E → U` is the inclusion `U → E`.
This is the elementary simplification rule for the adjoints of cross-projections and
self-adjoint compressions, together with `LinearMap.adjoint_comp`. -/
@[simp]
theorem adjoint_orthogonalProjectionOnto_toLinearMap [FiniteDimensional 𝕜 E] :
    LinearMap.adjoint U.orthogonalProjectionOnto.toLinearMap = U.subtype := by
  first
  | rw [← U.adjoint_subtype, LinearMap.adjoint_adjoint]

end Submodule

namespace TauCeti

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Fewer than `dim E` vectors have a common nonzero orthogonal vector: the orthogonal complement
of their span is nontrivial. -/
theorem exists_ne_zero_forall_inner_eq_zero_of_card_lt_finrank (s : Finset E)
    (hs : s.card < Module.finrank 𝕜 E) : ∃ e : E, e ≠ 0 ∧ ∀ u ∈ s, ⟪u, e⟫_𝕜 = 0 := by
  first
  | have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos (by omega)
    set K := Submodule.span 𝕜 (s : Set E)
    have hK : Module.finrank 𝕜 K < Module.finrank 𝕜 E := (finrank_span_finset_le_card s).trans_lt hs
    obtain ⟨e, he, he₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Kᗮ) fun h ↦ by
      have := K.finrank_add_finrank_orthogonal
      rw [h, finrank_bot] at this
      omega
    exact ⟨e, he₀, fun u hu ↦ Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hu) he⟩

/-- Fewer than `dim E` vectors have a common orthogonal unit vector. -/
theorem exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (s : Finset E)
    (hs : s.card < Module.finrank 𝕜 E) : ∃ e : E, ‖e‖ = 1 ∧ ∀ u ∈ s, ⟪u, e⟫_𝕜 = 0 := by
  first
  | obtain ⟨e, he₀, he⟩ := exists_ne_zero_forall_inner_eq_zero_of_card_lt_finrank s hs
    exact ⟨(‖e‖⁻¹ : 𝕜) • e, norm_smul_inv_norm he₀, fun u hu ↦ by
      rw [inner_smul_right, he u hu, mul_zero]⟩

/-- A vector orthogonal to a nonzero vector `b` is not `-b`. -/
theorem ne_neg_of_inner_eq_zero {a b : E} (hb : b ≠ 0) (hab : ⟪a, b⟫_𝕜 = 0) : a ≠ -b := by
  first
  | rintro rfl
    rw [inner_neg_left, neg_eq_zero, inner_self_eq_zero] at hab
    exact hb hab

end TauCeti

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- A linear map does not see the component of a vector in its kernel. -/
@[simp]
theorem apply_sub_starProjection_ker (u : E →ₗ[𝕜] F) [u.ker.HasOrthogonalProjection]
    (x : E) : u (x - u.ker.starProjection x) = u x := by
  first
  | have hx := Submodule.starProjection_apply_mem u.ker x
    rw [mem_ker] at hx
    simpa only [map_add, hx, add_zero] using
      congrArg u (sub_add_cancel x (u.ker.starProjection x))

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- Composing a continuous linear map with the orthogonal projection onto the orthogonal
complement of its kernel does not change it. -/
@[simp]
theorem comp_starProjection_orthogonal_ker (u : E →L[𝕜] F) [u.ker.HasOrthogonalProjection] :
    u ∘L u.kerᗮ.starProjection = u := by
  first
  | ext x
    simpa only [comp_apply, Submodule.starProjection_orthogonal_val, coe_coe] using
      u.toLinearMap.apply_sub_starProjection_ker x

end ContinuousLinearMap
end -- closes the original EOF section from source line 80
end -- closes the original EOF section from source line 78
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/InnerProductSpace/Projection/Basic.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/InnerProductSpace/LinearIsometry.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Linear isometries, orthogonal complements, and product decompositions

A linear isometry `f : E →ₗᵢ[ℝ] F` into a finite-dimensional inner product space identifies `F`
with the product of `E` and the orthogonal complement of the range of `f`, by
`(u, w) ↦ f u + w`. Read through this identification, `f` itself is the inclusion `u ↦ (u, 0)` of
the first factor. This is the normal form in which Mathlib's `Manifold.IsImmersionAt` asks for a
map to be written in charts, so this decomposition is what exhibits a linear isometry, and the maps
of spheres and balls it induces, as immersions.

A linear isometry also carries the orthogonal complement of a vector into the orthogonal
complement of its image; this is how it transports the stereographic charts of unit spheres. For
Euclidean spaces, a linear isometry matching a pair of standard basis vectors matches the
corresponding coordinates; this is how it transports the half-space charts of closed balls.

An isometry between the orthogonal complements of two unit vectors extends uniquely to
an ambient isometry sending one vector to the other. This extension works over both real
and complex inner product spaces, without completeness or dimension assumptions.

Orthogonal line coordinates associated with a unit vector identify the ambient space with
the product of its orthogonal hyperplane and the scalar line. The `L²` product version is
isometric; the ordinary product version is a continuous linear equivalence used for line
sections and product integration.

Along a smooth family of linear isometries of a finite-dimensional real inner product space, the
inverses again depend smoothly on the parameter: expanding in an orthonormal basis `bᵢ`,
`(R p)⁻¹ x = ∑ i, ⟪R p bᵢ, x⟫ bᵢ`. So a smooth path of linear isometries moves the unit sphere by
diffeomorphisms.

## Main definitions

* `TauCeti.orthogonalLineIsometry` and `TauCeti.orthogonalLineEquiv`: orthogonal line coordinates.
* `LinearIsometry.prodOrthogonalRangeEquiv`: the continuous linear equivalence
  `E × (range f)ᗮ ≃L[ℝ] F` given by `(u, w) ↦ f u + w`.
* `LinearIsometry.orthogonalComplementSingletonMap`: the restriction of a linear isometry to a map
  `(ℝ ∙ v)ᗮ →ₗᵢ[ℝ] (ℝ ∙ w)ᗮ`, where `w` is the image of `v`.

* `LinearIsometryEquiv.extendOrthogonalComplement`: extend an isometry of orthogonal
  complements by its prescribed action on the radial line.

## Main results

* `LinearIsometry.apply_eq_of_map_single`: a linear isometry of Euclidean spaces sending the `i`-th
  standard basis vector to the `j`-th one reads the `i`-th coordinate off as the `j`-th coordinate
  of the image.
* `LinearMap.eq_of_apply_eq_of_eqOn_orthogonal`: linear maps agreeing on a vector and
  its orthogonal complement are equal, without a unit-norm assumption.
* `LinearIsometryEquiv.eq_extendOrthogonalComplement`: a linear isometry equals the
  extension if it agrees on the unit vector and its orthogonal complement.
* `LinearIsometryEquiv.eq_refl_or_eq_neg`: the only real linear isometry equivalences of `ℝ`
  are the identity and negation.
* `ContDiff.linearIsometryEquiv_symm_apply`: the inverses along a smooth family of linear
  isometries of a finite-dimensional space form a smooth family.
-/

public section

noncomputable section

namespace LinearIsometry

open Module

open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- A linear isometry `f` maps the orthogonal complement of `v` into the orthogonal complement of
`f v`. -/
theorem map_mem_orthogonal_singleton (f : E →ₗᵢ[ℝ] F) {v : E} {w : F} (hw : f v = w) {y : E}
    (hy : y ∈ (ℝ ∙ v)ᗮ) : f y ∈ (ℝ ∙ w)ᗮ := by
  first
  | subst hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢
    rwa [f.inner_map_map]

/-- The restriction of a linear isometry `f` to a linear isometry from the orthogonal complement
of `v` to the orthogonal complement of its image `w`. -/
def orthogonalComplementSingletonMap (f : E →ₗᵢ[ℝ] F) {v : E} {w : F} (hw : f v = w) :
    (ℝ ∙ v)ᗮ →ₗᵢ[ℝ] (ℝ ∙ w)ᗮ where
  toLinearMap := (f.toLinearMap.domRestrict (ℝ ∙ v)ᗮ).codRestrict (ℝ ∙ w)ᗮ fun y ↦
    f.map_mem_orthogonal_singleton hw y.2
  norm_map' y := f.norm_map y

@[simp]
theorem coe_orthogonalComplementSingletonMap_apply (f : E →ₗᵢ[ℝ] F) {v : E} {w : F} (hw : f v = w)
    (y : (ℝ ∙ v)ᗮ) : (f.orthogonalComplementSingletonMap hw y : F) = f y :=
  (rfl)

variable [FiniteDimensional ℝ F]

/-- A linear isometry `f : E →ₗᵢ[ℝ] F` into a finite-dimensional space identifies the product of
`E` with the orthogonal complement of the range of `f` with `F`, by `(u, w) ↦ f u + w`. -/
def prodOrthogonalRangeEquiv (f : E →ₗᵢ[ℝ] F) :
    (E × (LinearMap.range f.toLinearMap)ᗮ) ≃L[ℝ] F :=
  haveI : FiniteDimensional ℝ E := FiniteDimensional.of_injective f.toLinearMap f.injective
  ((f.equivRange.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ _)).trans
    (Submodule.prodEquivOfIsCompl _ _
      (Submodule.isCompl_orthogonal _))).toContinuousLinearEquiv

@[simp]
theorem prodOrthogonalRangeEquiv_apply (f : E →ₗᵢ[ℝ] F) (u : E)
    (w : (LinearMap.range f.toLinearMap)ᗮ) : f.prodOrthogonalRangeEquiv (u, w) = f u + w := by
  first
  | rfl

/-- Through `LinearIsometry.prodOrthogonalRangeEquiv`, the linear isometry `f` is the inclusion of
the first factor. -/
theorem prodOrthogonalRangeEquiv_apply_zero (f : E →ₗᵢ[ℝ] F) (u : E) :
    f.prodOrthogonalRangeEquiv (u, 0) = f u := by
  first
  | simp

section EuclideanSpace

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A linear isometry of Euclidean spaces sending the `i`-th standard basis vector to the `j`-th
one reads the `i`-th coordinate of its argument off as the `j`-th coordinate of the image. -/
theorem apply_eq_of_map_single {L : EuclideanSpace 𝕜 ι →ₗᵢ[𝕜] EuclideanSpace 𝕜 κ} {i : ι} {j : κ}
    (hL : L (EuclideanSpace.single i 1) = EuclideanSpace.single j 1) (u : EuclideanSpace 𝕜 ι) :
    L u j = u i := by
  first
  | have h := L.inner_map_map (EuclideanSpace.single i 1) u
    rw [hL] at h
    simpa [EuclideanSpace.inner_single_left] using h

end EuclideanSpace

end LinearIsometry

namespace LinearMap

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] {x : E}

/-- Linear maps are determined by their value on a vector and their restriction to its
orthogonal complement. The vector need not be a unit vector or even nonzero. -/
theorem eq_of_apply_eq_of_eqOn_orthogonal {f g : E →ₗ[𝕜] F} (hx : f x = g x)
    (h : ∀ v : (𝕜 ∙ x)ᗮ, f v = g v) : f = g := by
  first
  | apply ext_on_codisjoint (𝕜 ∙ x).isCompl_orthogonal.codisjoint
    · exact eqOn_span' (by simpa only [Set.eqOn_singleton] using hx)
    · intro v hv
      exact h ⟨v, hv⟩

end LinearMap

namespace LinearIsometryEquiv

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {x : E} {y : F}

/-- Extend an isometry between the orthogonal complements of two unit vectors by sending
one unit vector to the other. The extension uses Mathlib's
`Submodule.orthogonalDecomposition` and `LinearIsometryEquiv.toSpanUnitSingleton`. -/
noncomputable def extendOrthogonalComplement
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    E ≃ₗᵢ[𝕜] F :=
  (𝕜 ∙ x).orthogonalDecomposition.trans
    (((toSpanUnitSingleton x hx).symm.trans (toSpanUnitSingleton y hy)).withLpProdCongr 2 e |>.trans
      (𝕜 ∙ y).orthogonalDecomposition.symm)

/-- On the orthogonal direct sum, the extension acts on the radial and transverse
components separately. -/
@[simp]
theorem extendOrthogonalComplement_apply_smul_add
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (r : 𝕜) (v : (𝕜 ∙ x)ᗮ) :
    e.extendOrthogonalComplement hx hy (r • x + v) = r • y + e v := by
  first
  | have h := (𝕜 ∙ x).orthogonalDecomposition.apply_symm_apply
      (WithLp.toLp 2 (toSpanUnitSingleton x hx r, v))
    conv_lhs at h =>
      simp only [Submodule.orthogonalDecomposition_symm_apply, WithLp.toLp_fst,
        WithLp.toLp_snd, toSpanUnitSingleton_apply]
    simp only [extendOrthogonalComplement, trans_apply, h, withLpProdCongr_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, symm_apply_apply]
    simp only [Submodule.orthogonalDecomposition_symm_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, toSpanUnitSingleton_apply]

/-- The extension sends the distinguished unit vector to the distinguished target vector. -/
@[simp]
theorem extendOrthogonalComplement_apply_self
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    e.extendOrthogonalComplement hx hy x = y := by
  first
  | simpa using e.extendOrthogonalComplement_apply_smul_add hx hy 1 0

/-- The extension agrees with the original isometry on the orthogonal complement. -/
@[simp]
theorem extendOrthogonalComplement_apply_coe
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (v : (𝕜 ∙ x)ᗮ) : e.extendOrthogonalComplement hx hy v = e v := by
  first
  | simpa using e.extendOrthogonalComplement_apply_smul_add hx hy 0 v

/-- An ambient linear isometry is uniquely determined by its value on a unit vector and
its restriction to the orthogonal complement. -/
theorem eq_extendOrthogonalComplement
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (f : E →ₗᵢ[𝕜] F) (hfx : f x = y)
    (hf : ∀ v : (𝕜 ∙ x)ᗮ, f v = e v) :
    f = (e.extendOrthogonalComplement hx hy).toLinearIsometry := by
  first
  | apply LinearIsometry.toLinearMap_injective
    apply LinearMap.eq_of_apply_eq_of_eqOn_orthogonal (x := x)
    · simpa only [LinearIsometry.coe_toLinearMap, coe_toLinearIsometry,
        extendOrthogonalComplement_apply_self] using hfx
    · intro v
      simpa only [LinearIsometry.coe_toLinearMap, coe_toLinearIsometry,
        extendOrthogonalComplement_apply_coe] using hf v

/-- The only real linear isometry equivalences of the real line are the identity and negation. -/
theorem eq_refl_or_eq_neg (A : ℝ ≃ₗᵢ[ℝ] ℝ) : A = .refl ℝ ℝ ∨ A = .neg ℝ := by
  first
  | have hsq : (A 1) ^ 2 = 1 := by
      simpa only [RCLike.inner_apply, conj_trivial, mul_one, one_mul, pow_two]
        using A.inner_map_map (1 : ℝ) 1
    -- By linearity, `A` is multiplication by `A 1`.
    have hA (x : ℝ) : A x = x * A 1 := by simpa using _root_.map_smul A x (1 : ℝ)
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact .inl (ext fun x ↦ by simp [hA x, h])
    · exact .inr (ext fun x ↦ by simp [hA x, h])

end LinearIsometryEquiv

namespace TauCeti

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The isometric form of orthogonal line coordinates, using the `L²` norm on the product.
Constructed from Mathlib's `Submodule.orthogonalDecomposition` and
`LinearIsometryEquiv.toSpanUnitSingleton`. -/
def orthogonalLineIsometry (e : E) (he : ‖e‖ = 1) :
    WithLp 2 ((ℝ ∙ e)ᗮ × ℝ) ≃ₗᵢ[ℝ] E :=
  (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ _) (.toSpanUnitSingleton e he)).trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).trans
      (ℝ ∙ e).orthogonalDecomposition.symm)

@[simp]
theorem orthogonalLineIsometry_apply (e : E) (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    orthogonalLineIsometry e he (WithLp.toLp 2 (y, t)) = (y : E) + t • e := by
  first
  | simp [orthogonalLineIsometry, add_comm]

/-- Orthogonal line coordinates: the transverse coordinate lies in `eᗮ` and the longitudinal
coordinate is real. This version uses the ordinary product norm;
`orthogonalLineIsometry` supplies the isometric version on the `L²` product. -/
def orthogonalLineEquiv (e : E) (he : ‖e‖ = 1) : ((ℝ ∙ e)ᗮ × ℝ) ≃L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (ℝ ∙ e)ᗮ ℝ).symm.trans
    (orthogonalLineIsometry e he).toContinuousLinearEquiv

/-- The ordinary product coordinates are the isometric coordinates after changing the
product norm to the `L²` norm. -/
theorem orthogonalLineEquiv_def (e : E) (he : ‖e‖ = 1) :
    orthogonalLineEquiv e he =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (ℝ ∙ e)ᗮ ℝ).symm.trans
        (orthogonalLineIsometry e he).toContinuousLinearEquiv := (rfl)

@[simp]
theorem orthogonalLineEquiv_apply (e : E) (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    orthogonalLineEquiv e he (y, t) = (y : E) + t • e :=
  orthogonalLineIsometry_apply e he y t

/-- The longitudinal inverse coordinate is the inner product with the unit direction. -/
@[simp]
theorem orthogonalLineEquiv_symm_snd (e : E) (he : ‖e‖ = 1) (x : E) :
    ((orthogonalLineEquiv e he).symm x).2 = ⟪e, x⟫ := by
  first
  | obtain ⟨⟨y, t⟩, rfl⟩ := (orthogonalLineEquiv e he).surjective x
    have hy : ⟪e, (y : E)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    rw [ContinuousLinearEquiv.symm_apply_apply, orthogonalLineEquiv_apply]
    simp [inner_add_right, inner_smul_right, hy, inner_self_eq_norm_sq_to_K, he]

/-- The transverse inverse coordinate is obtained by subtracting the longitudinal component. -/
@[simp]
theorem orthogonalLineEquiv_symm_fst (e : E) (he : ‖e‖ = 1) (x : E) :
    (((orthogonalLineEquiv e he).symm x).1 : E) = x - ⟪e, x⟫ • e := by
  first
  | have h := (orthogonalLineEquiv e he).apply_symm_apply x
    rw [← Prod.eta (p := (orthogonalLineEquiv e he).symm x),
      orthogonalLineEquiv_apply, orthogonalLineEquiv_symm_snd] at h
    exact eq_sub_iff_add_eq.mpr h

/-- Pythagoras in orthogonal line coordinates. -/
theorem norm_add_smul_sq (e : E) (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    ‖(y : E) + t • e‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  first
  | rw [← orthogonalLineIsometry_apply e he y t,
      (orthogonalLineIsometry e he).norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- A point `y + t • e` in orthogonal line coordinates lies at height `t` along `e`. -/
theorem inner_add_smul (e : E) (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    ⟪e, (y : E) + t • e⟫ = t := by
  first
  | rw [← orthogonalLineEquiv_apply e he, ← orthogonalLineEquiv_symm_snd e he,
      ContinuousLinearEquiv.symm_apply_apply]

end TauCeti

/-! ### Smooth paths of linear isometries -/

open scoped InnerProductSpace in
/-- Along a smooth family of linear isometries of a finite-dimensional real inner product space,
the inverses also depend smoothly on the parameter: expanding in an orthonormal basis `bᵢ`,
`(R p)⁻¹ x = ∑ i, ⟪R p bᵢ, x⟫ bᵢ`. -/
theorem ContDiff.linearIsometryEquiv_symm_apply {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : WithTop ℕ∞} {R : G → F ≃ₗᵢ[ℝ] F} (hR : ContDiff ℝ m fun p : G × F => R p.1 p.2) :
    ContDiff ℝ m fun p : G × F => (R p.1).symm p.2 := by
  first
  | let b := stdOrthonormalBasis ℝ F
    have hexp : (fun p : G × F => (R p.1).symm p.2) =
        fun p => ∑ i, ⟪R p.1 (b i), p.2⟫_ℝ • b i := by
      funext p
      conv_lhs => rw [← b.sum_repr' ((R p.1).symm p.2)]
      simp only [LinearIsometryEquiv.inner_map_eq_flip]
    rw [hexp]
    exact ContDiff.sum fun i _ =>
      ((hR.comp (contDiff_fst.prodMk contDiff_const)).inner ℝ contDiff_snd).smul contDiff_const
end -- closes the original EOF section from source line 73
end -- closes the original EOF section from source line 71
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/InnerProductSpace/LinearIsometry.lean -/

/- BEGIN SOURCE: TauCeti/MeasureTheory/Integral/Lebesgue/Subsequence.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Almost everywhere convergence along a subsequence

If the Lebesgue integrals of nonnegative functions `F n : α → ℝ≥0∞` tend to `0`, then along a
subsequence the functions themselves tend to `0` almost everywhere. Choose the subsequence with
integrals below `2⁻ʲ`: the sum `∑ⱼ F (φ j)` then has finite integral, so it is finite almost
everywhere, and its terms tend to `0` there.

## Main statements

* `TauCeti.exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral`: a subsequence of functions
  whose integrals tend to `0` tends to `0` almost everywhere.
-/

public section

namespace TauCeti

open Filter MeasureTheory Topology
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **A subsequence converging almost everywhere.** If `F n : α → ℝ≥0∞` are almost everywhere
measurable and `∫⁻ F n ∂μ → 0`, then along a subsequence `F (φ j) a → 0` for almost every `a`. -/
theorem exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ n, AEMeasurable (F n) μ) (h : Tendsto (fun n ↦ ∫⁻ a, F n a ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ a ∂μ, Tendsto (fun j ↦ F (φ j) a) atTop (𝓝 0) := by
  first
    -- Along a subsequence with `∫⁻ F (φ j) < 2⁻ʲ`, the sum `∑ⱼ F (φ j) a` has finite integral.
  | obtain ⟨φ, hφ, hlt⟩ := extraction_forall_of_eventually fun j ↦
      h.eventually (gt_mem_nhds (ENNReal.pow_pos (a := 2⁻¹) (by simp) j))
    refine ⟨φ, hφ, ?_⟩
    have hsum : ∫⁻ a, ∑' j, F (φ j) a ∂μ ≠ ∞ := by
      rw [lintegral_tsum fun j ↦ hF (φ j)]
      exact ((ENNReal.tsum_le_tsum fun j ↦ (hlt j).le).trans_lt (by simp)).ne
    -- So the sum is finite almost everywhere, and its terms tend to `0` there.
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j ↦ hF (φ j)) hsum] with a ha
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ha.ne

end TauCeti
end -- closes the original EOF section from source line 27
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/MeasureTheory/Integral/Lebesgue/Subsequence.lean -/

/- BEGIN SOURCE: TauCeti/MeasureTheory/Measure/Lebesgue/OrthogonalSlices.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Orthogonal line coordinates and Lebesgue sections

For a unit vector `e` in a finite-dimensional real inner product space, the coordinates
`(y, t) ↦ y + t • e`, with `y ∈ (ℝ ∙ e)ᗮ`, preserve product volume. Consequently the volume
of a Lebesgue-measurable set is the integral of the lengths of its parallel line sections.
Replacing a set by a volume-a.e. equal representative changes almost every section only
on a one-dimensional null set. This permits line-section arguments for measurable sets
without choosing a Borel representative permanently.
The length of a line section is independent of its base point along the line, in any real module.

Dually, the volume is the integral over heights `t` of the volumes of the hyperplane sections
`{y ∈ (ℝ ∙ e)ᗮ | y + t • e ∈ s}`, and restricting the heights to a Borel set gives the volume
of the corresponding part of the set. Hyperplane sections of bounded sets have finite volume,
and hyperplane sections through interior points have positive volume. The heights of interior
points form an open set, and a set has positive volume at any open set of heights containing the
height of an interior point.

More generally, for any subspace `K`, Tonelli's theorem splits Lebesgue integrals over `E` along
the orthogonal decomposition `E = Kᗮ ⊕ K` (`Submodule.lintegral_eq_lintegral_lintegral_add`),
via Mathlib's `Submodule.measurePreserving_measurableEquivProd`. In these coordinates based at a
point `p`, a product of sets has the product volume, every point `x` is recovered as the sum of
its two coordinates and `p`, and each coordinate moves no farther than `x` does.

The coordinate construction uses Mathlib's `Submodule.orthogonalDecomposition` and
`LinearIsometryEquiv.toSpanUnitSingleton`; its normalization follows Mathlib's volume
preservation for linear isometries and for the `L²` product.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-- Moving the base point along the direction does not change the length of a line section. -/
theorem volume_lineSection_add_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (e : E) (s : Set E) (x : E) (c : ℝ) :
    volume {t : ℝ | x + c • e + t • e ∈ s} = volume {t : ℝ | x + t • e ∈ s} := by
  first
  | have h : {t : ℝ | x + c • e + t • e ∈ s} = (fun t ↦ t + c) ⁻¹' {t : ℝ | x + t • e ∈ s} := by
      ext t
      simp [add_smul, add_assoc, add_comm (t • e)]
    rw [h, measure_preimage_add_right]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal line coordinates preserve the product of transverse and longitudinal volumes. -/
theorem measurePreserving_orthogonalLineEquiv (e : E) (he : ‖e‖ = 1) :
    MeasurePreserving (orthogonalLineEquiv e he) (volume.prod volume) volume := by
  first
  | rw [orthogonalLineEquiv_def]
    exact (orthogonalLineIsometry e he).measurePreserving.comp
      (WithLp.volume_preserving_toLp (ℝ ∙ e)ᗮ ℝ)

private theorem aemeasurable_comp_orthogonalLineEquiv (e : E) (he : ‖e‖ = 1)
    {g : E → ℝ≥0∞} (hg : AEMeasurable g volume) :
    AEMeasurable (g ∘ orthogonalLineEquiv e he) (volume.prod volume) := by
  first
  | exact hg.comp_quasiMeasurePreserving
      (measurePreserving_orthogonalLineEquiv e he).quasiMeasurePreserving

/-- Integrating an a.e. measurable nonnegative function along parallel lines gives an
a.e. measurable function of the transverse coordinate. -/
theorem aemeasurable_lintegral_line (e : E) (he : ‖e‖ = 1)
    {g : E → ℝ≥0∞} (hg : AEMeasurable g volume) :
    AEMeasurable (fun y : (ℝ ∙ e)ᗮ ↦ ∫⁻ t : ℝ, g ((y : E) + t • e)) volume := by
  first
  | simpa only [Function.comp_apply, orthogonalLineEquiv_apply] using
      (aemeasurable_comp_orthogonalLineEquiv e he hg).lintegral_prod_right'

/-- Tonelli's theorem in orthogonal line coordinates. -/
theorem lintegral_eq_lintegral_lintegral_line (e : E) (he : ‖e‖ = 1)
    {g : E → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ x, g x = ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ t : ℝ, g ((y : E) + t • e) := by
  first
  | rw [← (measurePreserving_orthogonalLineEquiv e he).lintegral_comp' hg,
      lintegral_prod (fun p ↦ g (orthogonalLineEquiv e he p))
        (aemeasurable_comp_orthogonalLineEquiv e he hg)]
    simp only [orthogonalLineEquiv_apply]

open Filter Topology in
/-- If `∫⁻ g n → 0`, then along a subsequence the integrals of `g` along almost every line
parallel to `e` tend to `0`. Applied to `g n = ‖f n - u‖ₑ`, `L¹` convergence of `f n` to `u`
gives `L¹` convergence of their restrictions on almost every line, along a subsequence. -/
theorem exists_strictMono_ae_tendsto_lintegral_line (e : E) (he : ‖e‖ = 1)
    {g : ℕ → E → ℝ≥0∞} (hg : ∀ n, AEMeasurable (g n) volume)
    (h : Tendsto (fun n ↦ ∫⁻ x, g n x) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y : (ℝ ∙ e)ᗮ,
      Tendsto (fun j ↦ ∫⁻ t : ℝ, g (φ j) ((y : E) + t • e)) atTop (𝓝 0) :=
  exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral
    (fun n ↦ aemeasurable_lintegral_line e he (hg n))
    (by simpa only [lintegral_eq_lintegral_lintegral_line e he (hg _)] using h)

/-- Volume-a.e. equal sets have a.e. equal parallel sections for almost every transverse point.
The exceptional transverse null set is allowed to depend on the direction. -/
theorem ae_lineSection_eq (e : E) (he : ‖e‖ = 1) {s u : Set E} (h : s =ᵐ[volume] u) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      {t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume]
        {t : ℝ | (y : E) + t • e ∈ u} := by
  first
  | have hp := (measurePreserving_orthogonalLineEquiv e he).quasiMeasurePreserving.preimage_ae_eq h
    have hsections := Measure.ae_ae_of_ae_prod hp
    filter_upwards [hsections] with y hy
    filter_upwards [hy] with t ht
    simpa only [mem_preimage, orthogonalLineEquiv_apply, mem_ofPred_eq] using ht

/-- Having interval sections up to null sets is independent of the ambient a.e. representative,
for each fixed unit direction. The intervals may be empty or unbounded. -/
theorem ae_lineSection_ordConnected_iff (e : E) (he : ‖e‖ = 1) {s u : Set E}
    (h : s =ᵐ[volume] u) :
    (∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, ∃ I : Set ℝ, OrdConnected I ∧
      {t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I) ↔
    (∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, ∃ I : Set ℝ, OrdConnected I ∧
      {t : ℝ | (y : E) + t • e ∈ u} =ᵐ[volume] I) := by
  first
  | have transport {v w : Set E} (hvw : v =ᵐ[volume] w)
        (hv : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, ∃ I : Set ℝ, OrdConnected I ∧
          {t : ℝ | (y : E) + t • e ∈ v} =ᵐ[volume] I) :
        ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, ∃ I : Set ℝ, OrdConnected I ∧
          {t : ℝ | (y : E) + t • e ∈ w} =ᵐ[volume] I := by
      filter_upwards [ae_lineSection_eq e he hvw, hv] with y hy hI
      obtain ⟨I, hIc, hIe⟩ := hI
      exact ⟨I, hIc, hy.symm.trans hIe⟩
    exact ⟨transport h, transport h.symm⟩

/-- A Lebesgue-measurable set has Lebesgue-measurable sections on almost every parallel line. -/
theorem ae_nullMeasurableSet_lineSection (e : E) (he : ‖e‖ = 1) {s : Set E}
    (hs : NullMeasurableSet s volume) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, NullMeasurableSet {t : ℝ | (y : E) + t • e ∈ s} volume := by
  first
  | filter_upwards [ae_lineSection_eq e he hs.toMeasurable_ae_eq] with y hy
    have hm : MeasurableSet {t : ℝ | (y : E) + t • e ∈ toMeasurable volume s} :=
      (measurableSet_toMeasurable volume s).preimage
        (continuous_const.add (continuous_id.smul continuous_const)).measurable
    exact hm.nullMeasurableSet.congr hy

/-- The lengths of the parallel sections of a Lebesgue-measurable set form an a.e. measurable
extended nonnegative function on the orthogonal subspace. -/
theorem aemeasurable_volume_lineSection (e : E) (he : ‖e‖ = 1) {s : Set E}
    (hs : NullMeasurableSet s volume) :
    AEMeasurable (fun y : (ℝ ∙ e)ᗮ => volume {t : ℝ | (y : E) + t • e ∈ s}) volume := by
  first
  | have hm := measurable_measure_prodMk_left (ν := (volume : Measure ℝ))
      ((measurableSet_toMeasurable volume s).preimage
        (measurePreserving_orthogonalLineEquiv e he).measurable)
    refine hm.aemeasurable.congr ?_
    filter_upwards [ae_lineSection_eq e he hs.toMeasurable_ae_eq] with y hy
    refine (congrArg volume ?_).trans (measure_congr hy)
    ext t
    simp only [mem_preimage, mem_ofPred_eq, orthogonalLineEquiv_apply]

/-- Cavalieri's formula for Lebesgue-measurable sets in orthogonal line coordinates, with
extended nonnegative values and no finite-volume assumption. -/
theorem volume_eq_lintegral_volume_lineSection (e : E) (he : ‖e‖ = 1) {s : Set E}
    (hs : NullMeasurableSet s volume) :
    volume s = ∫⁻ y : (ℝ ∙ e)ᗮ, volume {t : ℝ | (y : E) + t • e ∈ s} := by
  first
  | have hp := hs.preimage (measurePreserving_orthogonalLineEquiv e he).quasiMeasurePreserving
    rw [← (measurePreserving_orthogonalLineEquiv e he).measure_preimage hs,
      Measure.prod_apply₀ hp]
    congr 1 with y
    congr 1
    ext t
    simp only [mem_preimage, mem_ofPred_eq, orthogonalLineEquiv_apply]

/-- Finite ambient volume implies finite length of almost every parallel section. -/
theorem ae_volume_lineSection_lt_top (e : E) (he : ‖e‖ = 1) {s : Set E}
    (hs : NullMeasurableSet s volume) (hfinite : volume s ≠ ∞) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, volume {t : ℝ | (y : E) + t • e ∈ s} < ∞ := by
  first
  | apply ae_lt_top' (aemeasurable_volume_lineSection e he hs)
    rwa [← volume_eq_lintegral_volume_lineSection e he hs]

/-- A Lebesgue-measurable set is null exactly when almost every parallel line section is null. -/
theorem volume_eq_zero_iff_ae_volume_lineSection_eq_zero (e : E) (he : ‖e‖ = 1) {s : Set E}
    (hs : NullMeasurableSet s volume) :
    volume s = 0 ↔
      ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, volume {t : ℝ | (y : E) + t • e ∈ s} = 0 := by
  first
  | rw [volume_eq_lintegral_volume_lineSection e he hs,
      lintegral_eq_zero_iff' (aemeasurable_volume_lineSection e he hs)]
    rfl

/-- The hyperplane sections of a Borel set along a unit vector have measurable volume as a
function of the height. -/
theorem measurable_volume_hyperplaneSection (e : E) (he : ‖e‖ = 1) {s : Set E}
    (hs : MeasurableSet s) :
    Measurable fun t : ℝ ↦ volume {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ s} := by
  first
  | convert measurable_measure_prodMk_right (μ := (volume : Measure (ℝ ∙ e)ᗮ))
      (hs.preimage (measurePreserving_orthogonalLineEquiv e he).measurable) using 3 with t
    ext y
    simp

/-- Cavalieri's formula along a unit vector: the volume of a Lebesgue-measurable set is the
integral over heights of the volumes of its orthogonal hyperplane sections. -/
theorem volume_eq_lintegral_volume_hyperplaneSection (e : E) (he : ‖e‖ = 1) {s : Set E}
    (hs : NullMeasurableSet s volume) :
    volume s = ∫⁻ t : ℝ, volume {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ s} := by
  first
  | have hBorel {u : Set E} (hu : MeasurableSet u) :
        volume u = ∫⁻ t : ℝ, volume {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ u} := by
      rw [← (measurePreserving_orthogonalLineEquiv e he).measure_preimage hu.nullMeasurableSet,
        Measure.prod_apply_symm (hu.preimage (measurePreserving_orthogonalLineEquiv e he).measurable)]
      congr 1 with t
      congr 1 with y
      simp
    -- The sections of `s` lie between those of a measurable subset and a measurable superset,
    -- both of the same volume as `s`.
    obtain ⟨u, hus, hu, hue⟩ := hs.exists_measurable_subset_ae_eq
    refine le_antisymm ?_ ?_
    · rw [← measure_congr hue, hBorel hu]
      exact lintegral_mono fun t ↦ measure_mono fun y hy ↦ hus hy
    · rw [← measure_toMeasurable s, hBorel (measurableSet_toMeasurable volume s)]
      exact lintegral_mono fun t ↦ measure_mono fun y hy ↦ subset_toMeasurable volume s hy

/-- The hyperplane sections of a bounded set have finite volume. -/
theorem _root_.Bornology.IsBounded.volume_hyperplaneSection_lt_top {s : Set E}
    (hs : Bornology.IsBounded s) (e : E) (t : ℝ) :
    volume {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ s} < ∞ :=
  ((Isometry.of_dist_eq fun y z : (ℝ ∙ e)ᗮ ↦ by
    simp [dist_add_right, Subtype.dist_eq]).antilipschitzWith.isBounded_preimage hs).measure_lt_top

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The heights along a unit vector of the interior points of a set form an open set. -/
theorem isOpen_image_inner_interior {e : E} (he : ‖e‖ = 1) (s : Set E) :
    IsOpen ((fun x ↦ ⟪e, x⟫) '' interior s) := by
  first
  | refine (innerₛₗ ℝ e).isOpenMap_of_finiteDimensional (fun t ↦ ⟨t • e, ?_⟩) _ isOpen_interior
    simp [he]

/-- The hyperplane section along a unit vector through an interior point of a set has positive
volume. -/
theorem volume_hyperplaneSection_pos (e : E) (he : ‖e‖ = 1) {s : Set E} {c : ℝ}
    (hc : c ∈ (fun x ↦ ⟪e, x⟫) '' interior s) :
    0 < volume {y : (ℝ ∙ e)ᗮ | (y : E) + c • e ∈ s} := by
  first
  | obtain ⟨x, hx, rfl⟩ := hc
    dsimp only
    -- The transverse coordinate of `x` lies in the open preimage of the interior of `s`.
    have hU : IsOpen {y : (ℝ ∙ e)ᗮ | (y : E) + ⟪e, x⟫ • e ∈ interior s} :=
      isOpen_interior.preimage (continuous_subtype_val.add continuous_const)
    refine (hU.measure_pos volume ⟨((orthogonalLineEquiv e he).symm x).1, ?_⟩).trans_le
      (measure_mono fun y (hy : (y : E) + ⟪e, x⟫ • e ∈ interior s) ↦
        (interior_subset hy : (y : E) + ⟪e, x⟫ • e ∈ s))
    simpa [orthogonalLineEquiv_symm_fst] using hx

/-- If an interior point of `s` lies at a height along `e` in the open set `I`, then `s` has
positive volume at heights in `I`. -/
theorem volume_sep_inner_mem_pos {e : E} {s : Set E} {I : Set ℝ} (hI : IsOpen I)
    (h : ∃ x ∈ interior s, ⟪e, x⟫ ∈ I) : 0 < volume {x ∈ s | ⟪e, x⟫ ∈ I} := by
  first
  | obtain ⟨x, hx, hxI⟩ := h
    have hU : IsOpen (interior s ∩ (fun x ↦ ⟪e, x⟫) ⁻¹' I) :=
      isOpen_interior.inter (hI.preimage (continuous_const.inner continuous_id))
    exact (hU.measure_pos volume ⟨x, hx, hxI⟩).trans_le
      (measure_mono fun y hy ↦ ⟨interior_subset hy.1, hy.2⟩)

/-- Cavalieri's formula for the part of a Lebesgue-measurable set at heights in a Borel set `I`
along a unit vector `e`. -/
theorem volume_sep_inner_mem_eq_setLIntegral (e : E) (he : ‖e‖ = 1) {s : Set E}
    (hs : NullMeasurableSet s volume) {I : Set ℝ} (hI : MeasurableSet I) :
    volume {x ∈ s | ⟪e, x⟫ ∈ I} =
      ∫⁻ t in I, volume {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ s} := by
  first
  | have hm : Measurable fun x : E ↦ ⟪e, x⟫ := (continuous_const.inner continuous_id).measurable
    rw [volume_eq_lintegral_volume_hyperplaneSection e he (s := {x ∈ s | ⟪e, x⟫ ∈ I})
      (hs.inter (hI.preimage hm).nullMeasurableSet), ← lintegral_indicator hI]
    congr 1 with t
    by_cases ht : t ∈ I <;> simp [ht, inner_add_smul e he]

end TauCeti

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Tonelli's theorem along an orthogonal decomposition `E = Kᗮ ⊕ K`. -/
theorem lintegral_eq_lintegral_lintegral_add (K : Submodule ℝ E)
    {g : E → ℝ≥0∞} (hg : AEMeasurable g) :
    ∫⁻ x, g x = ∫⁻ w : Kᗮ, ∫⁻ a : K, g (w + a) := by
  first
  | set e := K.measurableEquivProd (0 : E)
    have he : MeasurePreserving e := by
      simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
        K.measurePreserving_measurableEquivProd (0 : E)
    rw [MeasurePreserving.lintegral_map_equiv g e.symm he.symm, Measure.volume_eq_prod,
      lintegral_prod_symm (fun q ↦ g (e.symm q))
        (hg.comp_quasiMeasurePreserving he.symm.quasiMeasurePreserving)]
    simp [e, add_comm]

/-- In orthogonal coordinates along a subspace, a product of sets has the product volume. -/
theorem volume_preimage_measurableEquivProd_prod (V : Submodule ℝ E) (p : E) (S : Set V)
    (T : Set Vᗮ) : volume (V.measurableEquivProd p ⁻¹' S ×ˢ T) = volume S * volume T := by
  first
  | have hΦ : MeasurePreserving (V.measurableEquivProd p) volume volume := by
      simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
        V.measurePreserving_measurableEquivProd p
    rw [hΦ.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]

/-- A point is recovered from its orthogonal coordinates along a subspace based at `p`. -/
theorem measurableEquivProd_fst_add_add_snd (V : Submodule ℝ E) (p x : E) :
    ((V.measurableEquivProd p x).1 : E) + p + (V.measurableEquivProd p x).2 = x := by
  first
  | conv_rhs => rw [← (V.measurableEquivProd p).symm_apply_apply x]
    rw [measurableEquivProd_symm_apply, vadd_eq_add]
    abel

/-- If `k - p ∈ V`, both orthogonal coordinates of `x` along `V` based at `p` are at most as far
from those of `k` as `x` is from `k`. -/
theorem norm_measurableEquivProd_le (V : Submodule ℝ E) {p k : E} (hkp : k - p ∈ V) (x : E) :
    ‖((V.measurableEquivProd p x).1 : E) + p - k‖ ≤ ‖x - k‖ ∧
      ‖((V.measurableEquivProd p x).2 : E)‖ ≤ ‖x - k‖ := by
  first
    -- Both coordinates are orthogonal projections of `x - k`, since `k - p ∈ V`.
  | have hx : x -ᵥ p = (x - k) + (k - p) := by rw [vsub_eq_sub]; abel
    rw [measurableEquivProd_apply, hx]
    simp only [map_add, V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hkp⟩,
      V.orthogonalProjectionOnto_orthogonal_apply_eq_zero hkp, add_zero, coe_add]
    refine ⟨Eq.trans_le ?_ (V.norm_orthogonalProjectionOnto_apply_le _),
      Vᗮ.norm_orthogonalProjectionOnto_apply_le _⟩
    rw [← norm_coe]
    congr 1
    abel

end Submodule
end -- closes the original EOF section from source line 43
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/MeasureTheory/Measure/Lebesgue/OrthogonalSlices.lean -/
