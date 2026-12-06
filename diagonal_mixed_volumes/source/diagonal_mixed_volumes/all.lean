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


/- BEGIN SOURCE: volume_polynomials/definitions.lean -/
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
/- END SOURCE: volume_polynomials/definitions.lean -/

/- BEGIN SOURCE: volume_polynomials/body_operations.lean -/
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
/- END SOURCE: volume_polynomials/body_operations.lean -/

/- BEGIN SOURCE: volume_polynomials/realization_cone.lean -/
section

@[expose] public section

/-!
# Scaling and zero-volume realizations

The zero-coefficient conclusion below is derived from actual geometric
monotonicity, without assuming coefficient nonnegativity or Minkowski's
polynomial-existence theorem.
-/

noncomputable section
open Set MeasureTheory Finset
open scoped Pointwise BigOperators NNReal

namespace VolumePolynomials

theorem evaluate_smul {n d : ℕ} (r : ℝ) (c : Coefficients n d) (t : Fin n → ℝ) :
    evaluate (r • c) t = r * evaluate c t := by
  simp [evaluate, Finset.mul_sum, mul_assoc]

theorem weightedSum_smul {n d : ℕ} (r : ℝ) (K : Fin n → Body d) (t : Fin n → ℝ) :
    weightedSum (fun i => r • K i) t = r • weightedSum K t := by
  simp [weightedSum, Finset.smul_sum, smul_smul, mul_comm]

theorem Realizes.dilate {n d : ℕ} {K : Fin n → Body d} {c : Coefficients n d}
    (h : Realizes K c) {r : ℝ} (hr : 0 ≤ r) :
    Realizes (fun i => r • K i) (r ^ d • c) := by
  intro t ht
  rw [evaluate_smul, h t ht]
  simp only [volumeFunction, weightedSum_smul, bodyVolume_smul _ hr]

theorem smul_mem_volumeLocus {n d : ℕ} (hd : 0 < d) {c : Coefficients n d}
    (hc : c ∈ VolumeLocus n d) {a : ℝ} (ha : 0 ≤ a) : a • c ∈ VolumeLocus n d := by
  obtain ⟨K, hK⟩ := hc
  have h := hK.dilate (Real.rpow_nonneg ha ((d : ℝ)⁻¹))
  rw [Real.rpow_inv_natCast_pow ha hd.ne'] at h
  exact ⟨_, h⟩

theorem bodyVolume_mono {d : ℕ} {K L : Body d} (h : K ≤ L) :
    bodyVolume K ≤ bodyVolume L :=
  ENNReal.toReal_mono L.isCompact.measure_lt_top.ne (measure_mono h)

theorem weightedSum_le_smul_of_zero_mem {n d : ℕ} (K : Fin n → Body d)
    (h0 : ∀ i, (0 : Space d) ∈ K i) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    {r : ℝ} (hr : 0 ≤ r) (htr : ∀ i, t i ≤ r) : weightedSum K t ≤ r • ∑ i, K i := by
  rw [Finset.smul_sum]
  apply sum_body_mono
  intro i
  change (⟨t i, ht i⟩ : ℝ≥0) • K i ≤ (⟨r, hr⟩ : ℝ≥0) • K i
  exact (K i).smul_le_of_le (h0 i) (htr i)

theorem volumeFunction_le_of_zero_mem {n d : ℕ} (K : Fin n → Body d)
    (h0 : ∀ i, (0 : Space d) ∈ K i) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    {r : ℝ} (hr : 0 ≤ r) (htr : ∀ i, t i ≤ r) :
    volumeFunction K t ≤ r ^ d * bodyVolume (∑ i, K i) := by
  calc
    volumeFunction K t ≤ bodyVolume (r • ∑ i, K i) :=
      bodyVolume_mono (weightedSum_le_smul_of_zero_mem K h0 t ht hr htr)
    _ = r ^ d * bodyVolume (∑ i, K i) := bodyVolume_smul _ hr

theorem volumeFunction_le {n d : ℕ} (K : Fin n → Body d)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {r : ℝ} (hr : 0 ≤ r)
    (htr : ∀ i, t i ≤ r) :
    volumeFunction K t ≤ r ^ d * bodyVolume (∑ i, K i) := by
  choose p hp using fun i => (K i).nonempty
  let L : Fin n → Body d := fun i => translateBody (-p i) (K i)
  have h0 : ∀ i, (0 : Space d) ∈ L i := by
    intro i
    simpa [L, mem_translateBody] using hp i
  have h := volumeFunction_le_of_zero_mem L h0 t ht hr htr
  have hsum : bodyVolume (∑ i, L i) = bodyVolume (∑ i, K i) := by
    simpa only [volumeFunction, weightedSum_one] using
      volumeFunction_translate K (fun i => -p i) (fun _ => 1)
  rwa [hsum, volumeFunction_translate] at h

theorem Realizes.evaluate_le_sum {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (hc : Realizes K c) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    evaluate c t ≤ (1 + ∑ i, t i) ^ d * ∑ α, c α := by
  rw [hc t ht, hc.sum_coefficients]
  apply volumeFunction_le K t ht
  · exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => ht i)
  · intro i
    exact (Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- A realizing tuple of total volume zero realizes only the zero polynomial.
This includes all configurations whose total Minkowski sum is lower dimensional. -/
theorem Realizes.eq_zero_of_sum_eq_zero {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (hc : Realizes K c) (hzero : ∑ α, c α = 0) : c = 0 := by
  apply coefficients_eq_of_evaluate_nonneg
  intro t ht
  have hu := hc.evaluate_le_sum t ht
  rw [hzero, mul_zero] at hu
  have hl := hc.evaluate_nonneg ht
  simpa [evaluate] using le_antisymm hu hl

theorem zero_mem_volumeLocus {n d : ℕ} (hd : 0 < d) :
    (0 : Coefficients n d) ∈ VolumeLocus n d := by
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun _ => 0, fun t _ => ?_⟩
  simp [evaluate, volumeFunction, weightedSum, bodyVolume, Measure.real]
  change 0 = (volume {(0 : Space d)}).toReal
  simp

end VolumePolynomials
end -- closes the original EOF section from source line 15
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/realization_cone.lean -/

/- BEGIN SOURCE: tau_ceti/linear_algebra/affine_space/basis.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Affine equivalences between affine bases

Two affine bases indexed by the same type are related by an affine equivalence: there is an affine
equivalence sending the points of one basis to the corresponding points of the other
(`AffineBasis.exists_affineEquiv_apply_eq`), and every affine map that does so preserves
barycentric coordinates (`AffineBasis.coord_apply_of_forall_apply_eq`). This is how a statement
about barycentric coordinates relative to an arbitrary affine basis is reduced to one about a
fixed reference basis.

The file also computes the barycentric coordinates of a point after a homothety about the centroid
of an affine basis (`AffineBasis.coord_homothety_centroid`), which describes the homothetic images
of the simplex spanned by the basis.

## Main statements

* `AffineBasis.coord_apply_of_forall_apply_eq`: an affine map sending the affine basis `b` to the
  affine basis `b₂` carries barycentric coordinates relative to `b` to those relative to `b₂`;
* `AffineBasis.exists_affineEquiv_apply_eq`: there is an affine equivalence sending `b` to `b₂`;
* `AffineBasis.coord_homothety_centroid`: the barycentric coordinates of the image of a point under
  a homothety about the centroid of an affine basis.
-/

public section

namespace AffineBasis

variable {ι k V P V₂ P₂ : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂] (b : AffineBasis ι k P)
  (b₂ : AffineBasis ι k P₂)

/-- An affine map sending each point `b i` of an affine basis to the point `b₂ i` of another affine
basis preserves barycentric coordinates. -/
theorem coord_apply_of_forall_apply_eq {f : P →ᵃ[k] P₂} (hf : ∀ i, f (b i) = b₂ i) (i : ι)
    (x : P) : b₂.coord i (f x) = b.coord i x := by
  have h : (b₂.coord i).comp f = b.coord i := by
    refine AffineMap.ext_on b.tot ?_
    rintro - ⟨j, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    · simp [hf, coord_apply_eq]
    · simp [hf, coord_apply_ne _ hij]
  exact congr($h x)

/-- Two affine bases indexed by the same type are related by an affine equivalence sending each
point of the first basis to the corresponding point of the second. -/
theorem exists_affineEquiv_apply_eq : ∃ T : P ≃ᵃ[k] P₂, ∀ i, T (b i) = b₂ i := by
  obtain ⟨i₀⟩ := b.nonempty
  -- Translate `b i₀` to the origin, map the linear basis `b.basisOf i₀` to `b₂.basisOf i₀`, and
  -- translate the origin to `b₂ i₀`.
  let L : V ≃ₗ[k] V₂ := (b.basisOf i₀).equiv (b₂.basisOf i₀) (Equiv.refl _)
  refine ⟨((AffineEquiv.vaddConst k (b i₀)).symm.trans L.toAffineEquiv).trans
    (AffineEquiv.vaddConst k (b₂ i₀)), fun i => ?_⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · simp
  · have hL : L (b i -ᵥ b i₀) = b₂ i -ᵥ b₂ i₀ := by
      rw [← b.basisOf_apply i₀ ⟨i, hi⟩, Module.Basis.equiv_apply, Equiv.refl_apply,
        basisOf_apply]
    simp [hL]

end AffineBasis

namespace AffineBasis

variable {ι k V P : Type*} [Fintype ι] [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [AddTorsor V P] (b : AffineBasis ι k P)

/-- The barycentric coordinates relative to an affine basis `b` of the image of a point `z` under
the homothety of ratio `t` about the centroid of `b`: the homothety moves each coordinate
`b.coord i z` towards the centroid's coordinate `1 / card ι` by the factor `t`. -/
theorem coord_homothety_centroid (t : k) (z : P) (i : ι) :
    b.coord i (AffineMap.homothety (Finset.univ.centroid k b) t z) =
      (1 - t) / Fintype.card ι + t * b.coord i z := by
  rw [AffineMap.homothety_eq_lineMap, AffineMap.apply_lineMap,
    b.coord_apply_centroid (Finset.mem_univ i), Finset.card_univ, AffineMap.lineMap_apply_ring']
  ring

end AffineBasis
end -- closes the original EOF section from source line 33
end -- closes the synthetic per-file scope
/- END SOURCE: tau_ceti/linear_algebra/affine_space/basis.lean -/

/- BEGIN SOURCE: tau_ceti/linear_algebra/affine_space/matrix.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Determinants of matrices of barycentric coordinates

Fix an affine basis `b` of an affine space `P`. For a family `q` of points of `P`, the matrix
`b.toMatrix q` has the barycentric coordinates of `q i` with respect to `b` as its rows, and when
`q` is indexed like `b` its determinant is the signed (oriented) volume of the simplex with vertices
`q i`, measured relative to the simplex of `b`; the unsigned relative volume is its absolute value.

Replacing the vertex `q i` of an affine basis `q` by a point `x` scales this determinant by the
barycentric coordinate of `x` at `i` with respect to `q`
(`AffineBasis.det_toMatrix_update`). This is Cramer's rule for barycentric coordinates
(`AffineBasis.det_smul_coords_eq_cramer_coords`) read as a statement about volumes, and it is the
reason a simplex of maximal volume inside a set controls the barycentric coordinates of all points
of the set.

## Main statements

* `AffineBasis.toMatrix_update`: replacing a point of the family replaces the corresponding row by
  its barycentric coordinates;
* `AffineBasis.det_toMatrix_update`: replacing the vertex `q i` of an affine basis `q` by `x`
  multiplies the determinant by `q.coord i x`.
-/

public section

open Matrix

namespace AffineBasis

variable {ι ι' k V P : Type*} [AddCommGroup V] [AddTorsor V P]

section Ring

variable [Ring k] [Module k V] (b : AffineBasis ι k P)

/-- Replacing the point `q i` of a family by `x` replaces the `i`-th row of the matrix of
barycentric coordinates by the coordinates of `x`. -/
@[simp]
theorem toMatrix_update [DecidableEq ι'] (q : ι' → P) (i : ι') (x : P) :
    b.toMatrix (Function.update q i x) = (b.toMatrix q).updateRow i (b.coords x) := by
  ext j l
  rcases eq_or_ne j i with rfl | hj
  · simp [toMatrix_apply]
  · simp [toMatrix_apply, hj]

end Ring

section CommRing

variable [CommRing k] [Module k V] [Fintype ι] [DecidableEq ι] (b b₂ : AffineBasis ι k P)

/-- Replacing the vertex `b₂ i` of the affine basis `b₂` by a point `x` multiplies the determinant
of the matrix of barycentric coordinates relative to `b` by the barycentric coordinate of `x` at
`i` with respect to `b₂`. -/
theorem det_toMatrix_update (i : ι) (x : P) :
    (b.toMatrix (Function.update b₂ i x)).det = (b.toMatrix b₂).det * b₂.coord i x := by
  have h := congr_fun (b.det_smul_coords_eq_cramer_coords b₂ x) i
  rw [Pi.smul_apply, coords_apply, smul_eq_mul, cramer_apply, updateCol_transpose,
    det_transpose] at h
  rw [toMatrix_update, h]

end CommRing

end AffineBasis
end -- closes the original EOF section from source line 33
end -- closes the synthetic per-file scope
/- END SOURCE: tau_ceti/linear_algebra/affine_space/matrix.lean -/

/- BEGIN SOURCE: tau_ceti/analysis/convex/affine_normalization.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Affine normalization of convex bodies

A convex body in an `n`-dimensional real affine space can be moved by an affine equivalence to a
position between two balls whose radii depend only on the space. This is the normalization that
lets estimates for convex sets be proved for sets of unit size and transferred back; in the
regularity theory of the Monge–Ampère equation it is applied to the sections
`{y | u y < u x + ⟪p, y - x⟫ + h}` of a convex function `u`.

The normalization comes from a simplex of maximal volume. Let `K` be a compact set whose affine
span is the whole `n`-dimensional space, and choose `n + 1` points of `K` spanning a simplex of
maximal volume, where volume is measured by the absolute value of the determinant of the matrix of
barycentric coordinates relative to a fixed affine basis (the determinant itself is the signed
volume). Replacing the vertex `b i` by a point `x` multiplies this determinant by the barycentric
coordinate `b.coord i x` (`AffineBasis.det_toMatrix_update`), so maximality of its absolute value
forces `|b.coord i x| ≤ 1` for every `x ∈ K`
(`IsCompact.exists_affineBasis_abs_coord_le_one`).

In terms of the simplex `Δ = convexHull (range b)` with centroid `c`, the points whose barycentric
coordinates are all at most `1` form the image of `Δ` under the homothety of ratio `-n` about `c`
(`AffineBasis.mem_image_homothety_convexHull_iff`). Thus every compact spanning `K` contains the
vertices of a simplex `Δ` and lies inside its homothetic image of ratio `-n`
(`IsCompact.exists_affineBasis_subset_image_homothety_convexHull`); when `K` is convex it contains
`Δ` itself. Mapping `Δ` to a fixed reference simplex by an affine equivalence then gives the
normalization by balls (`TauCeti.exists_affineEquiv_ball_subset_image_subset_ball`).

John's theorem gives the sharper statement in which the simplex is replaced by the ellipsoid of
maximal volume and the ratio `-n` by `n`, or by `√n` for centrally symmetric bodies. For the
normalization, a ratio depending only on the dimension suffices.

## Main statements

* `IsCompact.exists_affineBasis_abs_coord_le_one`: a compact set spanning a finite-dimensional real
  affine space contains an affine basis relative to which all its points have barycentric
  coordinates in `[-1, 1]`;
* `AffineBasis.mem_image_homothety_convexHull_iff`: the image of the simplex of an affine basis
  under the homothety of ratio `-n` about its centroid is the set of points whose barycentric
  coordinates are at most `1`;
* `IsCompact.exists_affineBasis_subset_image_homothety_convexHull`: a compact spanning set contains
  the vertices of a simplex and lies in the image of that simplex under the homothety of ratio `-n`
  about its centroid;
* `TauCeti.exists_affineEquiv_ball_subset_image_subset_ball`: in a finite-dimensional real normed
  space there is `r > 0` such that every bounded convex set with nonempty interior is mapped by
  some affine equivalence to a set between the balls of radii `r` and `1` about `0`.

## References

* F. John, *Extremum problems with inequalities as subsidiary conditions*, Studies and Essays
  Presented to R. Courant on his 60th Birthday, Interscience, 1948, 187–204.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016, §1.8 (normalized convex sets).
* K. Ball, *An elementary introduction to modern convex geometry*, in *Flavors of Geometry*,
  MSRI Publications 31, Cambridge University Press, 1997, Lecture 3.
-/

public section

open Set Module Metric

/-! ### A simplex of maximal volume -/

section Compact

variable {ι V P : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P]

/-- **Affine bases with bounded barycentric coordinates.** A compact set `K` whose affine span is
the whole finite-dimensional real affine space contains an affine basis `b`, indexed by any type
with `finrank + 1` elements, such that every point of `K` has all its barycentric coordinates
relative to `b` in `[-1, 1]`. -/
theorem IsCompact.exists_affineBasis_abs_coord_le_one {K : Set P} (hK : IsCompact K)
    (hspan : affineSpan ℝ K = ⊤) (hι : Fintype.card ι = finrank ℝ V + 1) :
    ∃ b : AffineBasis ι ℝ P, (∀ i, b i ∈ K) ∧ ∀ x ∈ K, ∀ i, |b.coord i x| ≤ 1 := by
  classical
  -- A reference affine basis with vertices in `K`.
  obtain ⟨s, hsK, b₀, hb₀⟩ := AffineBasis.exists_affine_subbasis hspan
  lift s to Finset P using b₀.setFinite
  let b₁ : AffineBasis ι ℝ P :=
    b₀.reindex (Fintype.equivOfCardEq (by rw [hι, ← b₀.card_eq_finrank_add_one]))
  have hb₁ : ∀ i, b₁ i ∈ K := fun i => by
    simp only [b₁, AffineBasis.reindex_apply, hb₀]
    exact hsK (Subtype.prop _)
  -- Choose vertices in `K` maximizing the volume `|det|` relative to `b₁`.
  let f : (ι → P) → ℝ := fun q => |(b₁.toMatrix q).det|
  -- Continuity goes through the linear part: Mathlib's `continuous_barycentric_coord` assumes
  -- `MetricSpace P`, which this pseudometric setting does not provide.
  have hcoord : ∀ j, Continuous (b₁.coord j) := fun j =>
    AffineMap.continuous_linear_iff.1 (b₁.coord j).linear.continuous_of_finiteDimensional
  have hf : Continuous f :=
    ((continuous_matrix fun i j => (hcoord j).comp (continuous_apply i)).matrix_det).abs
  obtain ⟨q, hqK, hq⟩ := (isCompact_univ_pi fun _ => hK).exists_isMaxOn
    ⟨b₁, fun i _ => hb₁ i⟩ hf.continuousOn
  have hfq : 0 < f q := by
    have hb₁K : (b₁ : ι → P) ∈ univ.pi fun _ => K := fun i _ => hb₁ i
    have := hq hb₁K
    simp only [mem_ofPred_eq, b₁.toMatrix_self, Matrix.det_one, abs_one, f] at this
    linarith
  -- A family of points of nonzero volume is an affine basis.
  obtain ⟨hind, htot⟩ := (b₁.isUnit_toMatrix_iff q).1 <|
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (abs_pos.1 hfq))
  let b : AffineBasis ι ℝ P := ⟨q, hind, htot⟩
  have hbq : (b : ι → P) = q := rfl
  have hbK : ∀ j, b j ∈ K := fun j => hbq ▸ hqK j (mem_univ j)
  refine ⟨b, hbK, fun x hx i => ?_⟩
  -- Replacing the vertex `b i` by `x` multiplies the volume by `|b.coord i x|`.
  have hle : f (Function.update b i x) ≤ f b := by
    rw [hbq]
    refine hq fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simpa [hj, hbq] using hbK j
  have hupdate : f (Function.update b i x) = f b * |b.coord i x| := by
    simp only [f, b₁.det_toMatrix_update b, abs_mul]
  rw [hupdate] at hle
  exact (mul_le_iff_le_one_right (hbq ▸ hfq)).1 hle

end Compact

/-! ### The homothetic image of a simplex -/

section Homothety

variable {ι k E : Type*} [Fintype ι] [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [AddCommGroup E] [Module k E] (b : AffineBasis ι k E)

/-- The image of the simplex spanned by an affine basis of an `n`-dimensional space under the
homothety of ratio `-n` about its centroid is the set of points whose barycentric coordinates are
all at most `1`. -/
theorem AffineBasis.mem_image_homothety_convexHull_iff {x : E} :
    x ∈ AffineMap.homothety (Finset.univ.centroid k b) (-(finrank k E : k)) ''
        convexHull k (range b) ↔ ∀ i, b.coord i x ≤ 1 := by
  have hn : (0 : k) ≤ finrank k E := Nat.cast_nonneg _
  have hn1 : (finrank k E : k) + 1 ≠ 0 := by positivity
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    rw [b.convexHull_eq_nonneg_coord] at hz
    rw [b.coord_homothety_centroid, b.card_eq_finrank_add_one, Nat.cast_add_one,
      div_eq_one_iff_eq hn1 |>.2 (by ring)]
    nlinarith [hz i]
  · intro hx
    rcases hn.eq_or_lt with h0 | hpos
    · -- In dimension zero the homothety is constant and the space is a point.
      have : Subsingleton E := by
        have := b.finiteDimensional
        exact finrank_zero_iff.1 (by exact_mod_cast h0.symm)
      obtain ⟨i⟩ := b.nonempty
      exact ⟨b i, subset_convexHull k _ (mem_range_self i), Subsingleton.elim _ _⟩
    · refine ⟨AffineMap.homothety (Finset.univ.centroid k b) (-(finrank k E : k)⁻¹) x, ?_, ?_⟩
      · rw [b.convexHull_eq_nonneg_coord]
        intro i
        rw [b.coord_homothety_centroid, b.card_eq_finrank_add_one, Nat.cast_add_one]
        have := hx i
        field_simp
        nlinarith
      · rw [← AffineMap.homothety_mul_apply, neg_mul_neg, mul_inv_cancel₀ hpos.ne',
          AffineMap.homothety_one, AffineMap.id_apply]

end Homothety

section CompactHomothety

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Affine normalization of compact sets.** A compact set `K` whose affine span is the whole
`n`-dimensional real normed space contains the vertices of a simplex `Δ` and lies in the image of
`Δ` under the homothety of ratio `-n` about the centroid of `Δ`. When `K` is convex, it also
contains `Δ`, by `convexHull_min`. -/
theorem IsCompact.exists_affineBasis_subset_image_homothety_convexHull {K : Set E}
    (hK : IsCompact K) (hspan : affineSpan ℝ K = ⊤) (hι : Fintype.card ι = finrank ℝ E + 1) :
    ∃ b : AffineBasis ι ℝ E, (∀ i, b i ∈ K) ∧
      K ⊆ AffineMap.homothety (Finset.univ.centroid ℝ b) (-(finrank ℝ E : ℝ)) ''
        convexHull ℝ (range b) := by
  obtain ⟨b, hbK, hb⟩ := hK.exists_affineBasis_abs_coord_le_one hspan hι
  exact ⟨b, hbK, fun x hx => b.mem_image_homothety_convexHull_iff.2 fun i =>
    (le_abs_self _).trans (hb x hx i)⟩

end CompactHomothety

/-! ### Normalization by balls -/

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Normalization of convex bodies.** In a finite-dimensional real normed space `E` there is a
radius `r > 0`, depending only on `E`, such that every bounded convex set `s` with nonempty
interior is mapped by some affine equivalence `T` to a set between the balls of radii `r` and `1`
about `0`. -/
theorem exists_affineEquiv_ball_subset_image_subset_ball :
    ∃ r > 0, ∀ s : Set E, Convex ℝ s → Bornology.IsBounded s → (interior s).Nonempty →
      ∃ T : E ≃ᵃ[ℝ] E, ball 0 r ⊆ T '' s ∧ T '' s ⊆ ball 0 1 := by
  -- A reference simplex: its interior contains a ball about its centroid `c`, and the points with
  -- barycentric coordinates in `[-1, 1]` lie in the ball of radius `∑ i, ‖b₁ i‖` about `0`.
  let ι := Fin (finrank ℝ E + 1)
  have hι : Fintype.card ι = finrank ℝ E + 1 := Fintype.card_fin _
  obtain ⟨b₁⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := E) hι
  set c := Finset.univ.centroid ℝ b₁
  have hc : c ∈ interior (convexHull ℝ (range b₁)) := b₁.centroid_mem_interior_convexHull
  rw [b₁.interior_convexHull] at hc
  have hopen : IsOpen {y | ∀ i, 0 < b₁.coord i y} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (continuous_barycentric_coord b₁ i)
  obtain ⟨ρ, hρ, hball⟩ := isOpen_iff.1 hopen c hc
  have hbound : ∀ y, (∀ i, |b₁.coord i y| ≤ 1) → ‖y‖ ≤ ∑ i, ‖b₁ i‖ := fun y hy => by
    conv_lhs => rw [← b₁.linear_combination_coord_eq_self y]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hy i)
  set R := ∑ i, ‖b₁ i‖ + ‖c‖ + 1
  have hR : 0 < R := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (b₁ i)
    have := norm_nonneg c
    linarith
  refine ⟨ρ / R, div_pos hρ hR, fun s hs hsb hsi => ?_⟩
  -- An affine basis in the closure of `s` relative to which the barycentric coordinates of the
  -- points of the closure lie in `[-1, 1]`.
  have hspan : affineSpan ℝ (closure s) = ⊤ :=
    top_unique <| (isOpen_interior.affineSpan_eq_top hsi).symm.le.trans
      (affineSpan_mono ℝ (interior_subset.trans subset_closure))
  obtain ⟨b, hbs, hb⟩ := hsb.isCompact_closure.exists_affineBasis_abs_coord_le_one hspan hι
  -- Move it onto the reference simplex, then recentre at `0` and rescale by `R⁻¹`.
  obtain ⟨T₀, hT₀⟩ := b.exists_affineEquiv_apply_eq b₁
  have hcoord : ∀ x i, b₁.coord i (T₀ x) = b.coord i x := fun x i =>
    b.coord_apply_of_forall_apply_eq b₁ (f := T₀.toAffineMap) hT₀ i x
  let T : E ≃ᵃ[ℝ] E := (T₀.trans (AffineEquiv.constVAdd ℝ E (-c))).trans
    (AffineEquiv.homothetyUnitsMulHom (0 : E) (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')))
  have hT : ∀ x, T x = R⁻¹ • (T₀ x - c) := fun x => by
    simp [T, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
      neg_add_eq_sub]
  refine ⟨T, fun y hy => ?_, ?_⟩
  · -- The preimage of a small ball lies in the interior of the simplex of `b`, inside `s`.
    have hy' : T₀.symm (c + R • y) ∈ s := by
      have hpos : ∀ i, 0 < b.coord i (T₀.symm (c + R • y)) := fun i => by
        rw [← hcoord, AffineEquiv.apply_symm_apply]
        refine hball ?_ i
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
        rw [mem_ball_zero_iff, lt_div_iff₀ hR] at hy
        linarith
      have hhull : convexHull ℝ (range b) ⊆ closure s :=
        convexHull_min (range_subset_iff.2 hbs) hs.closure
      have hmem : T₀.symm (c + R • y) ∈ interior (convexHull ℝ (range b)) := by
        rw [b.interior_convexHull]
        exact hpos
      exact interior_subset (hs.interior_closure_eq_interior_of_nonempty_interior hsi ▸
        interior_mono hhull hmem)
    refine ⟨_, hy', ?_⟩
    rw [hT, AffineEquiv.apply_symm_apply, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hR.ne', one_smul]
  · -- The image of `s` lies within distance `R - 1` of `c` before rescaling.
    rintro - ⟨x, hx, rfl⟩
    have hle := hbound (T₀ x) fun i => by
      rw [hcoord]
      exact hb x (subset_closure hx) i
    rw [mem_ball_zero_iff, hT, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le),
      inv_mul_lt_iff₀ hR, mul_one]
    linarith [norm_sub_le (T₀ x) c]

end TauCeti
end -- closes the original EOF section from source line 70
end -- closes the synthetic per-file scope
/- END SOURCE: tau_ceti/analysis/convex/affine_normalization.lean -/

/- BEGIN SOURCE: tau_ceti/analysis/convex/measure.lean -/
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
/- END SOURCE: tau_ceti/analysis/convex/measure.lean -/

/- BEGIN SOURCE: volume_polynomials/body_normalization.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# Uniform normalization of actual realizing tuples

This is a geometric compactness normalization. Its radius depends only on the
ambient dimension. It is deliberately distinct from the explicit numerical
radius needed by the paper's computable grid construction.
-/

noncomputable section
open Set MeasureTheory Finset Metric
open scoped Pointwise BigOperators

namespace VolumePolynomials

theorem affine_image_eq_translate_linear_image {d : ℕ}
    (T : Space d ≃ᵃ[ℝ] Space d) (K : Body d) :
    T '' (K : Set (Space d)) =
      (translateBody (T 0) (mapBody T.linear.toContinuousLinearEquiv.toContinuousLinearMap K) :
        Set (Space d)) := by
  first
  | ext y
    simp only [coe_translateBody, coe_mapBody, Set.mem_vadd_set]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨T.linear x, ⟨x, hx, rfl⟩, ?_⟩
      simpa only [vadd_eq_add, add_zero, add_comm] using (T.map_vadd 0 x).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change T x = T 0 + T.linear x
      simpa only [vadd_eq_add, add_zero, add_comm] using T.map_vadd 0 x

theorem bodyVolume_affine_image {d : ℕ} (T : Space d ≃ᵃ[ℝ] Space d) (K : Body d) :
    volume.real (T '' (K : Set (Space d))) =
      |LinearMap.det T.linear.toLinearMap| * bodyVolume K := by
  first
  | rw [affine_image_eq_translate_linear_image]
    change bodyVolume (translateBody _ (mapBody _ K)) = _
    rw [bodyVolume_translate, bodyVolume_map]
    rfl

/-- Every total-volume-one realization admits independently translated bodies
and a common linear volume normalization inside a fixed ball. No coefficient
positivity or polynomial-existence assertion is used as an assumption. -/
theorem exists_uniform_normalization (d : ℕ) (hd : 0 < d) :
    ∃ R > 0, ∀ (n : ℕ) (K : Fin n → Body d) (c : Coefficients n d),
      Realizes K c → (∑ α, c α) = 1 →
      ∃ L : Fin n → Body d, Realizes L c ∧
        ∀ i, (0 : Space d) ∈ L i ∧ (L i : Set (Space d)) ⊆ closedBall 0 R := by
  first
  | classical
    obtain ⟨r, hr, hnormal⟩ :=
      TauCeti.exists_affineEquiv_ball_subset_image_subset_ball (Space d)
    let m : ℝ := volume.real (ball (0 : Space d) r)
    have hm : 0 < m := ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_ne_top
    let q : ℝ := m ^ (-((d : ℝ)⁻¹))
    have hq : 0 < q := Real.rpow_pos_of_pos hm _
    refine ⟨2 * q, mul_pos zero_lt_two hq, ?_⟩
    intro n K c hK hc
    let S : Body d := ∑ i, K i
    have hSvol : bodyVolume S = 1 := hK.sum_coefficients.symm.trans hc
    have hSpos : 0 < volume (S : Set (Space d)) := by
      first
      | have ht : 0 < (volume (S : Set (Space d))).toReal := by
          change 0 < bodyVolume S
          rw [hSvol]
          exact zero_lt_one
        exact (ENNReal.toReal_pos_iff.mp ht).1
    obtain ⟨T, hsmall, hlarge⟩ := hnormal (S : Set (Space d)) S.convex S.isBounded
      ((S.convex.addHaar_pos_iff_interior_nonempty (μ := volume)).mp hSpos)
    let f : Space d →L[ℝ] Space d := T.linear.toContinuousLinearEquiv.toContinuousLinearMap
    let D : ℝ := |LinearMap.det f.toLinearMap|
    have hTD : volume.real (T '' (S : Set (Space d))) = D := by
      first
      | rw [bodyVolume_affine_image, hSvol, mul_one]
        rfl
    have hmD : m ≤ D := by
      first
      | rw [← hTD]
        exact measureReal_mono hsmall (by
          rw [affine_image_eq_translate_linear_image]
          exact (translateBody (T 0) (mapBody f S)).isCompact.measure_lt_top.ne)
    have hD : 0 < D := hm.trans_le hmD
    let a : ℝ := D ^ (-((d : ℝ)⁻¹))
    have ha : 0 < a := Real.rpow_pos_of_pos hD _
    have haq : a ≤ q := Real.rpow_le_rpow_of_nonpos hm hmD
      (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg d)))
    have hapow : a ^ d = D⁻¹ := by
      first
      | dsimp [a]
        rw [Real.rpow_neg hD.le, inv_pow, Real.rpow_inv_natCast_pow hD.le hd.ne']
    choose p hp using fun i => (K i).nonempty
    let P : Fin n → Body d := fun i => translateBody (-p i) (K i)
    have hP0 : ∀ i, (0 : Space d) ∈ P i := by
      first
      | intro i
        simpa [P, mem_translateBody] using hp i
    have hpsum : (∑ i, p i) ∈ S := by
      first
      | exact (mem_sum_body K _).mpr ⟨p, hp, rfl⟩
    have hPsum : ∑ i, P i = translateBody (-(∑ i, p i)) S := by
      first
      | simpa only [weightedSum_one, one_smul, Finset.sum_neg_distrib, P, S] using
          weightedSum_translate K (fun i => -p i) (fun _ => 1)
    have hfnorm : ∀ u ∈ (∑ i, P i : Body d), ‖f u‖ < 2 := by
      first
      | intro u hu
        rw [hPsum, mem_translateBody, sub_neg_eq_add] at hu
        have h₁ := hlarge (Set.mem_image_of_mem T hu)
        have h₂ := hlarge (Set.mem_image_of_mem T hpsum)
        rw [mem_ball_zero_iff] at h₁ h₂
        have hfu : f u = T (u + ∑ i, p i) - T (∑ i, p i) := by
          apply eq_sub_iff_add_eq.mpr
          change T.linear u + T (∑ i, p i) = T (u + ∑ i, p i)
          simpa only [vadd_eq_add] using (T.map_vadd (∑ i, p i) u).symm
        rw [hfu]
        exact (norm_sub_le _ _).trans_lt (by linarith)
    let L : Fin n → Body d := fun i => a • mapBody f (P i)
    have hreal : Realizes L c := by
      first
      | have h := ((hK.translate (fun i => -p i)).map f).dilate ha.le
        have hscale : a ^ d • (D • c) = c := by
          rw [smul_smul, hapow, inv_mul_cancel₀ hD.ne', one_smul]
        change Realizes L (a ^ d • (D • c)) at h
        rwa [hscale] at h
    refine ⟨L, hreal, fun i => ⟨?_, ?_⟩⟩
    · change (0 : Space d) ∈ a • (mapBody f (P i) : Set (Space d))
      exact ⟨0, ⟨0, hP0 i, map_zero f⟩, smul_zero _⟩
    · rintro y ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha.le]
      have huS := body_le_sum_of_zero_mem P hP0 i hu
      have hbound := hfnorm u huS
      calc
        a * ‖f u‖ ≤ a * 2 := mul_le_mul_of_nonneg_left hbound.le ha.le
        _ ≤ q * 2 := mul_le_mul_of_nonneg_right haq zero_le_two
        _ = 2 * q := mul_comm _ _

end VolumePolynomials
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/body_normalization.lean -/

/- BEGIN SOURCE: volume_polynomials/body_topology.lean -/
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
/- END SOURCE: volume_polynomials/body_topology.lean -/

/- BEGIN SOURCE: volume_polynomials/body_continuity.lean -/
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
/- END SOURCE: volume_polynomials/body_continuity.lean -/

/- BEGIN SOURCE: volume_polynomials/realization_continuity.lean -/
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
/- END SOURCE: volume_polynomials/realization_continuity.lean -/

/- BEGIN SOURCE: volume_polynomials/closed_volume_locus.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# Closedness of the literal volume-polynomial realization locus

The argument includes zero-volume limits. Compactness is used for tuples with
normalized total volume, and geometric monotonicity controls the zero stratum.
No general mixed-volume or coefficient-positivity theorem is assumed.
-/

noncomputable section
open Set MeasureTheory Finset Metric Filter Topology
open scoped Pointwise BigOperators

namespace VolumePolynomials

theorem continuous_coefficientSum (n d : ℕ) :
    Continuous (fun c : Coefficients n d => ∑ α, c α) := by fun_prop

theorem normalized_mem_boundedLocus {d : ℕ} (hd : 0 < d) {R : ℝ}
    (hR : ∀ (n : ℕ) (K : Fin n → Body d) (c : Coefficients n d),
      Realizes K c → (∑ α, c α) = 1 →
      ∃ L : Fin n → Body d, Realizes L c ∧
        ∀ i, (0 : Space d) ∈ L i ∧ (L i : Set (Space d)) ⊆ closedBall 0 R)
    {n : ℕ} {c : Coefficients n d} (hc : c ∈ VolumeLocus n d)
    (hs : 0 < ∑ α, c α) :
    (∑ α, c α)⁻¹ • c ∈ boundedVolumeLocus n d (closedBall 0 R) := by
  first
  | have hmem := smul_mem_volumeLocus hd hc (inv_nonneg.mpr hs.le)
    obtain ⟨K, hK⟩ := hmem
    have hsum : ∑ α, ((∑ β, c β)⁻¹ • c) α = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    obtain ⟨L, hL, hbound⟩ := hR n K _ hK hsum
    exact ⟨L, hbound, hL⟩

/-- The realization locus for arbitrary compact convex bodies is closed in the
full finite-dimensional coefficient space, in every positive dimension. -/
theorem isClosed_volumeLocus (n d : ℕ) (hd : 0 < d) : IsClosed (VolumeLocus n d) := by
  first
  | obtain ⟨R, hRpos, hR⟩ := exists_uniform_normalization d hd
    have hcompact := isCompact_boundedVolumeLocus n d (isCompact_closedBall (0 : Space d) R)
    apply IsSeqClosed.isClosed
    intro u c hu huc
    have hsum : Tendsto (fun k => ∑ α, u k α) atTop (𝓝 (∑ α, c α)) :=
      (continuous_coefficientSum n d).continuousAt.tendsto.comp huc
    have hsum_nonneg : 0 ≤ ∑ α, c α := by
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds hsum
      intro k
      obtain ⟨K, hK⟩ := hu k
      exact hK.sum_coefficients_nonneg
    by_cases hs0 : (∑ α, c α) = 0
    · have hc0 : c = 0 := by
        apply coefficients_eq_of_evaluate_nonneg
        intro t ht
        have heval : Tendsto (fun k => evaluate (u k) t) atTop (𝓝 (evaluate c t)) :=
          (continuous_evaluate t).continuousAt.tendsto.comp huc
        have hlow : 0 ≤ evaluate c t := by
          apply le_of_tendsto_of_tendsto' tendsto_const_nhds heval
          intro k
          obtain ⟨K, hK⟩ := hu k
          exact hK.evaluate_nonneg ht
        have hupp : evaluate c t ≤ (1 + ∑ i, t i) ^ d * ∑ α, c α := by
          apply le_of_tendsto_of_tendsto' heval (tendsto_const_nhds.mul hsum)
          intro k
          obtain ⟨K, hK⟩ := hu k
          exact hK.evaluate_le_sum t ht
        rw [hs0, mul_zero] at hupp
        simpa [evaluate] using le_antisymm hupp hlow
      rw [hc0]
      exact zero_mem_volumeLocus hd
    · have hspos : 0 < ∑ α, c α := lt_of_le_of_ne hsum_nonneg (Ne.symm hs0)
      have hevent : ∀ᶠ k in atTop, 0 < ∑ α, u k α := hsum.eventually_const_lt hspos
      have hnorm : Tendsto (fun k => (∑ α, u k α)⁻¹ • u k) atTop
          (𝓝 ((∑ α, c α)⁻¹ • c)) := (hsum.inv₀ hs0).smul huc
      have hnormalized : (∑ α, c α)⁻¹ • c ∈ boundedVolumeLocus n d (closedBall 0 R) := by
        apply hcompact.isClosed.mem_of_tendsto hnorm
        filter_upwards [hevent] with k hk
        exact normalized_mem_boundedLocus hd hR (hu k) hk
      have hmem := smul_mem_volumeLocus hd
        (boundedVolumeLocus_subset n d _ hnormalized) hspos.le
      simpa only [smul_smul, mul_inv_cancel₀ hs0, one_smul] using hmem

end VolumePolynomials
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/closed_volume_locus.lean -/

/- BEGIN SOURCE: volume_polynomials/explicit_normalization.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# The explicit normalization box

The maximal-simplex coordinates bound the image by the unit cube. The coordinate
simplex contains the cube of side `1/d`; its elementary product volume suffices
to obtain the paper's final radius `d`, without needing a simplex-volume formula.
-/

noncomputable section
open Set MeasureTheory Finset Metric
open scoped Pointwise BigOperators ENNReal

namespace VolumePolynomials

def droppedCoordinateMap {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) :
    Space d →ᵃ[ℝ] Space d := AffineMap.pi (fun i => b.coord i.succ)

@[simp] theorem droppedCoordinateMap_apply {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) (x : Space d) (i : Fin d) :
    droppedCoordinateMap b x i = b.coord i.succ x := rfl

theorem droppedCoordinateMap_bijective {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) :
    Function.Bijective (droppedCoordinateMap b) := by
  first
  | constructor
    · intro x y hxy
      apply b.ext_elem
      intro i
      cases i using Fin.cases with
      | zero =>
          have hx := b.sum_coord_apply_eq_one x
          have hy := b.sum_coord_apply_eq_one y
          rw [Fin.sum_univ_succ] at hx hy
          have hh : (∑ j : Fin d, b.coord j.succ x) = ∑ j : Fin d, b.coord j.succ y := by
            first
            | apply Finset.sum_congr rfl
              intro j _
              exact congrFun hxy j
          linarith
      | succ j => exact congrFun hxy j
    · intro y
      let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i, y i) y
      have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
      refine ⟨Finset.univ.affineCombination ℝ b w, ?_⟩
      funext i
      exact (b.coord_apply_combination_of_mem (Finset.mem_univ i.succ) hw).trans
        (by simp [w])

def droppedCoordinateEquiv {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) :
    Space d ≃ᵃ[ℝ] Space d := AffineEquiv.ofBijective (droppedCoordinateMap_bijective b)

@[simp] theorem droppedCoordinateEquiv_apply {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) (x : Space d) (i : Fin d) :
    droppedCoordinateEquiv b x i = b.coord i.succ x := rfl

@[simp] theorem droppedCoordinateEquiv_zero_vertex {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) : droppedCoordinateEquiv b (b 0) = 0 := by
  first
  | funext i
    simp [b.coord_apply_ne i.succ_ne_zero]

theorem smallCube_subset_coordinate_image {d : ℕ} (hd : 0 < d) (K : Body d)
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) (hb : ∀ i, b i ∈ K) :
    Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹) ⊆ droppedCoordinateEquiv b '' (K : Set (Space d)) := by
  first
  | classical
    intro y hy
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hsum : ∑ i, y i ≤ 1 := by
      first
      | calc
          ∑ i, y i ≤ ∑ _i : Fin d, (d : ℝ)⁻¹ := Finset.sum_le_sum (fun i _ => hy.2 i)
          _ = 1 := by simp [hdpos.ne']
    let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i, y i) y
    have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w i := by
      first
      | intro i _
        cases i using Fin.cases with
        | zero => exact sub_nonneg.mpr hsum
        | succ i => exact hy.1 i
    let x := Finset.univ.affineCombination ℝ b w
    have hx : x ∈ K := (convexHull_min (Set.range_subset_iff.mpr hb) K.convex)
      (affineCombination_mem_convexHull hw0 hw)
    refine ⟨x, hx, ?_⟩
    funext i
    exact (b.coord_apply_combination_of_mem (Finset.mem_univ i.succ) hw).trans
      (by simp [w])

/-- Lemma 2.3's actual affine normalization, including its common determinant-one
linear map and the bound on the whole Minkowski sum. -/
theorem explicit_normalization {n d : ℕ} (hd : 0 < d) (K : Fin n → Body d)
    (hvol : bodyVolume (∑ i, K i) = 1) :
    ∃ (g : Space d →L[ℝ] Space d) (p : Fin n → Space d),
      |LinearMap.det g.toLinearMap| = 1 ∧ (∀ i, p i ∈ K i) ∧
      let L : Fin n → Body d := fun i => mapBody g (translateBody (-p i) (K i))
      (∀ i, (0 : Space d) ∈ L i) ∧
        ((∑ i, L i : Body d) : Set (Space d)) ⊆
          Icc (fun _ => -(d : ℝ)) (fun _ => (d : ℝ)) := by
  first
  | classical
    let S : Body d := ∑ i, K i
    have hSpos : 0 < volume (S : Set (Space d)) := by
      first
      | have ht : 0 < (volume (S : Set (Space d))).toReal := by
          first
          | change 0 < bodyVolume S
            rw [show bodyVolume S = 1 from hvol]
            exact zero_lt_one
        exact (ENNReal.toReal_pos_iff.mp ht).1
    have hspan : affineSpan ℝ (S : Set (Space d)) = ⊤ :=
      (S.convex.addHaar_pos_iff_affineSpan_eq_top (μ := volume)).mp hSpos
    obtain ⟨b, hb, hcoord⟩ := S.isCompact.exists_affineBasis_abs_coord_le_one
      (ι := Fin (d + 1)) hspan (by simp [Space])
    let T : Space d ≃ᵃ[ℝ] Space d := droppedCoordinateEquiv b
    let f : Space d →L[ℝ] Space d := T.linear.toContinuousLinearEquiv.toContinuousLinearMap
    let D : ℝ := |LinearMap.det f.toLinearMap|
    have hTD : volume.real (T '' (S : Set (Space d))) = D := by
      first
      | rw [bodyVolume_affine_image, show bodyVolume S = 1 from hvol, mul_one]
        rfl
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hlow : ((d : ℝ)⁻¹) ^ d ≤ D := by
      first
      | rw [← hTD]
        have h := measureReal_mono (smallCube_subset_coordinate_image hd S b hb)
          (show volume (T '' (S : Set (Space d))) ≠ ∞ from by
            rw [affine_image_eq_translate_linear_image]
            exact (translateBody (T 0) (mapBody f S)).isCompact.measure_lt_top.ne)
        have hcube : volume.real (Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹)) =
            ((d : ℝ)⁻¹) ^ d := by
          first
          | rw [measureReal_def, Real.volume_Icc_pi_toReal
              (show (0 : Space d) ≤ (fun _ => (d : ℝ)⁻¹) from
                fun _ => inv_nonneg.mpr hdpos.le)]
            simp
        rwa [hcube] at h
    have hD : 0 < D := (pow_pos (inv_pos.mpr hdpos) d).trans_le hlow
    let a : ℝ := D ^ (-((d : ℝ)⁻¹))
    have ha : 0 < a := Real.rpow_pos_of_pos hD _
    have hapow : a ^ d = D⁻¹ := by
      first
      | dsimp [a]
        rw [Real.rpow_neg hD.le, inv_pow, Real.rpow_inv_natCast_pow hD.le hd.ne']
    have had : a ≤ d := by
      first
      | apply (pow_le_pow_iff_left₀ ha.le hdpos.le hd.ne').mp
        rw [hapow]
        have hinv := (inv_le_inv₀ hD (pow_pos (inv_pos.mpr hdpos) d)).mpr hlow
        simpa only [inv_pow, inv_inv] using hinv
    let g : Space d →L[ℝ] Space d := a • f
    have hg : |LinearMap.det g.toLinearMap| = 1 := by
      first
      | change |LinearMap.det (a • f.toLinearMap)| = 1
        rw [LinearMap.det_smul, abs_mul, abs_pow, abs_of_pos ha]
        have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
        rw [hdim]
        change a ^ d * D = 1
        rw [hapow, inv_mul_cancel₀ hD.ne']
    obtain ⟨p, hp, hpsum⟩ := (mem_sum_body K (b 0)).mp (hb 0)
    let P : Fin n → Body d := fun i => translateBody (-p i) (K i)
    have hP0 : ∀ i, (0 : Space d) ∈ P i := by
      first
      | intro i
        simpa [P, mem_translateBody] using hp i
    have hPsum : ∑ i, P i = translateBody (-(b 0)) S := by
      first
      | simpa only [weightedSum_one, one_smul, Finset.sum_neg_distrib, hpsum, P, S] using
          weightedSum_translate K (fun i => -p i) (fun _ => 1)
    refine ⟨g, p, hg, hp, ?_⟩
    constructor
    · intro i
      exact ⟨0, hP0 i, map_zero g⟩
    · intro y hy
      have hmapsum : (∑ i, mapBody g (P i)) = mapBody g (∑ i, P i) :=
        (map_sum (mapBodyHom g) P Finset.univ).symm
      change y ∈ ∑ i, mapBody g (P i) at hy
      rw [hmapsum] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      rw [hPsum] at hu
      change u ∈ translateBody (-(b 0)) S at hu
      rw [mem_translateBody, sub_neg_eq_add] at hu
      have hfu : f u = T (u + b 0) := by
        first
        | change T.linear u = T (u + b 0)
          have h := T.map_vadd (b 0) u
          simpa only [vadd_eq_add, T, droppedCoordinateEquiv_zero_vertex, add_zero] using h.symm
      have hbound : ∀ j, |g u j| ≤ d := by
        first
        | intro j
          have hc : |f u j| ≤ 1 := by
            first
            | rw [hfu]
              exact hcoord (u + b 0) hu j.succ
          change |a * f u j| ≤ d
          rw [abs_mul, abs_of_pos ha]
          exact (mul_le_of_le_one_right ha.le hc).trans had
      exact ⟨fun j => (abs_le.mp (hbound j)).1, fun j => (abs_le.mp (hbound j)).2⟩

end VolumePolynomials
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/explicit_normalization.lean -/

/- BEGIN SOURCE: volume_polynomials/polynomial_coordinates.lean -/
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
/- END SOURCE: volume_polynomials/polynomial_coordinates.lean -/

/- BEGIN SOURCE: volume_polynomials/positive_volume_polynomial.lean -/
section

@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Algebra and continuity for the facet induction

The polynomial constructed from facet heights has its ordinary monomial
coefficients nonnegative. Its geometric inputs are actual lower-dimensional
volume polynomials and an exact pyramid-volume decomposition. This module
proves the algebraic induction step, including extension from positive to
nonnegative weights; it does not assume or assert that facet data exist.
-/

open Set MeasureTheory Module MvPolynomial
open scoped BigOperators Topology Pointwise

namespace VolumePolynomials

def PolynomialNonnegativeCoefficients {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  ∀ m, 0 ≤ p.coeff m

theorem PolynomialNonnegativeCoefficients.zero {σ : Type*} :
    PolynomialNonnegativeCoefficients (0 : MvPolynomial σ ℝ) := by
  first
  | intro m
    simp

theorem PolynomialNonnegativeCoefficients.C {σ : Type*} {c : ℝ} (hc : 0 ≤ c) :
    PolynomialNonnegativeCoefficients (MvPolynomial.C c : MvPolynomial σ ℝ) := by
  first
  | classical
    intro m
    rw [MvPolynomial.coeff_C]
    split_ifs <;> first | exact hc | exact le_rfl

theorem PolynomialNonnegativeCoefficients.X {σ : Type*} (i : σ) :
    PolynomialNonnegativeCoefficients (MvPolynomial.X i : MvPolynomial σ ℝ) := by
  first
  | classical
    intro m
    rw [MvPolynomial.coeff_X]
    split_ifs <;> first | exact zero_le_one | exact le_rfl

theorem PolynomialNonnegativeCoefficients.mul {σ : Type*}
    {p q : MvPolynomial σ ℝ} (hp : PolynomialNonnegativeCoefficients p)
    (hq : PolynomialNonnegativeCoefficients q) : PolynomialNonnegativeCoefficients (p * q) := by
  first
  | classical
    intro m
    rw [MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hp a.1) (hq a.2))

theorem PolynomialNonnegativeCoefficients.sum {σ ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial σ ℝ) (hp : ∀ i, PolynomialNonnegativeCoefficients (p i)) :
    PolynomialNonnegativeCoefficients (∑ i, p i) := by
  first
  | intro m
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_nonneg (fun i _ => hp i m)

def heightPolynomial {n : ℕ} (h : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.C (h i) * MvPolynomial.X i

theorem heightPolynomial_homogeneous {n : ℕ} (h : Fin n → ℝ) :
    (heightPolynomial h).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _
    (fun i _ => MvPolynomial.isHomogeneous_C_mul_X (h i) i)

theorem heightPolynomial_nonnegative {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) :
    PolynomialNonnegativeCoefficients (heightPolynomial h) :=
  PolynomialNonnegativeCoefficients.sum _ (fun i =>
    (PolynomialNonnegativeCoefficients.C (hh i)).mul
      (PolynomialNonnegativeCoefficients.X i))

@[simp] theorem eval_heightPolynomial {n : ℕ} (h t : Fin n → ℝ) :
    MvPolynomial.eval t (heightPolynomial h) = ∑ i, h i * t i := by
  first
  | simp only [heightPolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]

section Volume
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  {n : ℕ}

def HasPositiveVolumePolynomial (K : Fin n → ConvexBody E) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ,
    p.IsHomogeneous (finrank ℝ E) ∧ PolynomialNonnegativeCoefficients p ∧
    ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      MvPolynomial.eval t p = μ.real ((∑ i, t i • K i : ConvexBody E) : Set E)

theorem continuous_weight_volume (K : Fin n → ConvexBody E) :
    Continuous (fun t : Fin n → ℝ =>
      μ.real ((∑ i, t i • K i : ConvexBody E) : Set E)) :=
  (continuous_convexBody_realMeasure μ).comp (by fun_prop)

/-- Equality on strictly positive weights extends to every boundary face of the
closed positive orthant by continuity of actual convex-body volume. -/
theorem polynomial_volume_eq_of_positive (K : Fin n → ConvexBody E)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      MvPolynomial.eval t p = μ.real ((∑ i, t i • K i : ConvexBody E) : Set E)) :
    ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      MvPolynomial.eval t p = μ.real ((∑ i, t i • K i : ConvexBody E) : Set E) := by
  first
  | have hc := isClosed_eq p.continuous_eval (continuous_weight_volume μ K)
    have hsub : Set.pi Set.univ (fun _ : Fin n => Set.Ioi (0 : ℝ)) ⊆
        {t | MvPolynomial.eval t p = μ.real ((∑ i, t i • K i : ConvexBody E) : Set E)} := by
      intro t ht
      exact hp t (fun i => ht i (Set.mem_univ i))
    intro t ht
    apply closure_minimal hsub hc
    rw [closure_pi_set]
    intro i _
    rw [closure_Ioi]
    exact ht i

/-- A geometric facet decomposition produces the next homogeneous polynomial.
The lower-dimensional polynomials and the displayed volume identity are
explicit proof obligations; this lemma supplies only their algebraic assembly. -/
theorem hasPositiveVolumePolynomial_of_facets {ι : Type*} [Fintype ι]
    (K : Fin n → ConvexBody E) (d : ℕ) (hdim : finrank ℝ E = d + 1)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (h : ι → Fin n → ℝ)
    (hh : ∀ i j, 0 ≤ h i j) (q : ι → MvPolynomial (Fin n) ℝ)
    (hqdegree : ∀ i, (q i).IsHomogeneous d)
    (hqcoeff : ∀ i, PolynomialNonnegativeCoefficients (q i))
    (hvolume : ∀ t : Fin n → ℝ, (∀ j, 0 < t j) →
      μ.real ((∑ j, t j • K j : ConvexBody E) : Set E) =
        ∑ i, c i * (∑ j, h i j * t j) * MvPolynomial.eval t (q i)) :
    HasPositiveVolumePolynomial μ K := by
  first
  | let p : MvPolynomial (Fin n) ℝ :=
      ∑ i, MvPolynomial.C (c i) * (heightPolynomial (h i) * q i)
    refine ⟨p, ?_, ?_, polynomial_volume_eq_of_positive μ K p ?_⟩
    · rw [hdim]
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      simpa only [Nat.add_comm] using
        ((heightPolynomial_homogeneous (h i)).mul (hqdegree i)).C_mul (c i)
    · exact PolynomialNonnegativeCoefficients.sum _ (fun i =>
        (PolynomialNonnegativeCoefficients.C (hc i)).mul
          ((heightPolynomial_nonnegative (hh i)).mul (hqcoeff i)))
    · intro t ht
      rw [hvolume t ht]
      simp only [p, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
        MvPolynomial.eval_C, eval_heightPolynomial, mul_assoc]

/-- Independent body translations do not change the resulting polynomial. -/
theorem HasPositiveVolumePolynomial.translate {K : Fin n → ConvexBody E}
    (hK : HasPositiveVolumePolynomial μ K) (v : Fin n → E) :
    HasPositiveVolumePolynomial μ (fun i => translateBody (v i) (K i)) := by
  first
  | obtain ⟨p, hp, hn, hv⟩ := hK
    refine ⟨p, hp, hn, fun t ht => ?_⟩
    have hsum : (∑ i, t i • translateBody (v i) (K i)) =
        translateBody (∑ i, t i • v i) (∑ i, t i • K i) := by
      simp only [translateBody, smul_add, ← pointBody_smul, Finset.sum_add_distrib]
      congr 1
      exact (map_sum (pointBodyHom (E := E)) _ _).symm
    rw [hsum, coe_translateBody, Measure.real, measure_vadd]
    exact hv t ht

end Volume

/-- The generic Haar formulation gives the exact ordinary coefficient convention
used by the paper's realization locus. -/
theorem HasPositiveVolumePolynomial.exists_realizes {n d : ℕ}
    {K : Fin n → Body d} (hK : HasPositiveVolumePolynomial volume K) :
    ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c := by
  first
  | obtain ⟨p, hp, hn, hv⟩ := hK
    have hd : p.IsHomogeneous d := by simpa [Space] using hp
    refine ⟨coefficientsOfPolynomial (d := d) p,
      (fun α => hn (exponent α)), realizes_of_homogeneous_polynomial K p hd ?_⟩
    exact hv

end VolumePolynomials
end -- closes the original EOF section from source line 12
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/positive_volume_polynomial.lean -/

/- BEGIN SOURCE: volume_polynomials/polytope_faces.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Exposed faces and the fixed direction spaces of positive Minkowski sums

These lemmas concern the literal exposed set of a continuous linear functional.
They are valid for arbitrary nonempty compact sets where indicated; no abstract
face lattice, polytope representation, or mixed-volume assertion is assumed.

The final equality is the algebraic step needed to use the facet directions of
the single sum at weights one for every strictly positive assignment of weights.
-/

noncomputable section
open Set
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolytopeFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A maximizer of a sum is exactly a sum of maximizers. No attainment assumption
is needed: membership on either side already supplies the relevant points. -/
theorem exposed_add (l : E →L[ℝ] ℝ) (A B : Set E) :
    l.toExposed (A + B) = l.toExposed A + l.toExposed B := by
  first
  | ext x
    constructor
    · rintro ⟨⟨a, ha, b, hb, rfl⟩, hmax⟩
      refine ⟨a, ⟨ha, ?_⟩, b, ⟨hb, ?_⟩, rfl⟩
      · intro y hy
        have h := hmax (y + b) ⟨y, hy, b, hb, rfl⟩
        simpa only [map_add, add_le_add_iff_right] using h
      · intro y hy
        have h := hmax (a + y) ⟨a, ha, y, hy, rfl⟩
        simpa only [map_add, add_le_add_iff_left] using h
    · rintro ⟨a, ⟨ha, hma⟩, b, ⟨hb, hmb⟩, rfl⟩
      refine ⟨⟨a, ha, b, hb, rfl⟩, ?_⟩
      rintro y ⟨u, hu, v, hv, rfl⟩
      simpa only [map_add] using add_le_add (hma u hu) (hmb v hv)

theorem exposed_smul (l : E →L[ℝ] ℝ) (A : Set E) {c : ℝ} (hc : 0 < c) :
    l.toExposed (c • A) = c • l.toExposed A := by
  first
  | ext x
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hmax⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      intro y hy
      have h := hmax (c • y) ⟨y, hy, rfl⟩
      simp only [map_smul, smul_eq_mul] at h
      exact (mul_le_mul_iff_right₀ hc).mp h
    · rintro ⟨a, ⟨ha, hmax⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rintro y ⟨b, hb, rfl⟩
      simpa only [map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmax b hb) hc.le

@[simp] theorem exposed_singleton (l : E →L[ℝ] ℝ) (x : E) :
    l.toExposed ({x} : Set E) = {x} := by
  first
  | ext y
    simp only [ContinuousLinearMap.toExposed, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · intro h
      subst y
      exact ⟨rfl, fun z hz => by subst z; exact le_rfl⟩

theorem exposed_nonempty (l : E →L[ℝ] ℝ) {A : Set E}
    (hA : IsCompact A) (hne : A.Nonempty) : (l.toExposed A).Nonempty := by
  first
  | obtain ⟨x, hx, hmax⟩ := hA.exists_isMaxOn hne l.continuous.continuousOn
    exact ⟨x, hx, hmax⟩

/-- Direction spaces add by taking their supremum, with nonemptiness ensuring
that each original direction can be recovered while the other point is fixed. -/
theorem vectorSpan_add {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) :
    vectorSpan ℝ (A + B) = vectorSpan ℝ A ⊔ vectorSpan ℝ B := by
  first
  | let L : (E × E) →ₗ[ℝ] E := (LinearMap.id : E →ₗ[ℝ] E).coprod LinearMap.id
    have hset : L.toAffineMap '' (A ×ˢ B) = A + B := by
      ext x
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    rw [← hset, ← AffineMap.map_vectorSpan, vectorSpan_prod_eq hA hB]
    simpa only [L, LinearMap.toAffineMap_linear, LinearMap.coprod_map_prod,
      Submodule.map_id]

theorem vectorSpan_smul (A : Set E) {c : ℝ} (hc : c ≠ 0) :
    vectorSpan ℝ (c • A) = vectorSpan ℝ A := by
  first
  | let L : E →ₗ[ℝ] E := c • LinearMap.id
    change vectorSpan ℝ (L.toAffineMap '' A) = _
    rw [← AffineMap.map_vectorSpan]
    exact (Submodule.map_smul LinearMap.id (vectorSpan ℝ A) c hc).trans
      (Submodule.map_id _)

variable {ι : Type*}

theorem exposed_sum (l : E →L[ℝ] ℝ) (s : Finset ι) (A : ι → Set E) :
    l.toExposed (∑ i ∈ s, A i) = ∑ i ∈ s, l.toExposed (A i) := by
  first
  | classical
    induction s using Finset.induction_on with
    | empty => simp [← Set.singleton_zero]
    | @insert i s hi ih => simp only [Finset.sum_insert hi, exposed_add, ih]

theorem nonempty_sum (s : Finset ι) (A : ι → Set E)
    (hA : ∀ i ∈ s, (A i).Nonempty) : (∑ i ∈ s, A i).Nonempty := by
  first
  | classical
    exact Finset.sum_induction A Set.Nonempty (fun _ _ ha hb => ha.add hb)
      (singleton_nonempty 0) hA

theorem vectorSpan_sum (s : Finset ι) (A : ι → Set E) :
    (∀ i ∈ s, (A i).Nonempty) →
      vectorSpan ℝ (∑ i ∈ s, A i) = s.sup (fun i => vectorSpan ℝ (A i)) := by
  first
  | classical
    induction s using Finset.induction_on with
    | empty => intro _; simp [← Set.singleton_zero]
    | @insert i s hi ih =>
        intro hA
        have hs : ∀ j ∈ s, (A j).Nonempty := fun j hj => hA j (Finset.mem_insert_of_mem hj)
        rw [Finset.sum_insert hi,
          vectorSpan_add (hA i (Finset.mem_insert_self i s)) (nonempty_sum s A hs),
          Finset.sup_insert, ih hs]

/-- Strictly positive rescaling preserves the direction space of a finite
Minkowski sum, without requiring the individual sets to be full dimensional. -/
theorem vectorSpan_weighted_sum (s : Finset ι) (A : ι → Set E) (t : ι → ℝ)
    (hA : ∀ i ∈ s, (A i).Nonempty) (ht : ∀ i ∈ s, 0 < t i) :
    vectorSpan ℝ (∑ i ∈ s, t i • A i) = vectorSpan ℝ (∑ i ∈ s, A i) := by
  first
  | have hne : ∀ i ∈ s, (t i • A i).Nonempty := by
      intro i hi
      exact (hA i hi).image (fun x => t i • x)
    rw [vectorSpan_sum s _ hne, vectorSpan_sum s A hA]
    apply Finset.sup_congr rfl
    intro i hi
    exact vectorSpan_smul (A i) (ht i hi).ne'

theorem exposed_weighted_sum (l : E →L[ℝ] ℝ) (s : Finset ι)
    (A : ι → Set E) (t : ι → ℝ) (ht : ∀ i ∈ s, 0 < t i) :
    l.toExposed (∑ i ∈ s, t i • A i) = ∑ i ∈ s, t i • l.toExposed (A i) := by
  first
  | rw [exposed_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact exposed_smul l (A i) (ht i hi)

/-- The direction space of every exposed face is independent of the strictly
positive weights. In particular, its codimension-one property is unchanged. -/
theorem vectorSpan_exposed_weighted_sum (l : E →L[ℝ] ℝ) (s : Finset ι)
    (A : ι → Set E) (t : ι → ℝ)
    (hA : ∀ i ∈ s, IsCompact (A i)) (hne : ∀ i ∈ s, (A i).Nonempty)
    (ht : ∀ i ∈ s, 0 < t i) :
    vectorSpan ℝ (l.toExposed (∑ i ∈ s, t i • A i)) =
      vectorSpan ℝ (l.toExposed (∑ i ∈ s, A i)) := by
  first
  | rw [exposed_weighted_sum l s A t ht, exposed_sum]
    exact vectorSpan_weighted_sum s (fun i => l.toExposed (A i)) t
      (fun i hi => exposed_nonempty l (hA i hi) (hne i hi)) ht

end VolumePolynomials.PolytopeFaces
end -- closes the original EOF section from source line 24
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polytope_faces.lean -/

/- BEGIN SOURCE: volume_polynomials/finite_polytope.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Finite convex hulls and their exposed faces

All operations below preserve the existence of an actual finite generating set.
Exposed faces remain finite convex hulls by Krein--Milman and the fact that an
extreme point of an exposed face is an extreme point of the original hull.
No general-position or full-dimensional hypothesis is needed.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolytopeGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsFiniteHull (C : Set E) : Prop := ∃ S : Set E, S.Finite ∧ C = convexHull ℝ S

theorem IsFiniteHull.isCompact {C : Set E} (hC : IsFiniteHull C) : IsCompact C := by
  first
  | obtain ⟨S, hS, rfl⟩ := hC
    exact hS.isCompact_convexHull ℝ

theorem IsFiniteHull.convex {C : Set E} (hC : IsFiniteHull C) : Convex ℝ C := by
  first
  | obtain ⟨S, hS, rfl⟩ := hC
    exact convex_convexHull ℝ S

theorem IsFiniteHull.finite_extremePoints {C : Set E} (hC : IsFiniteHull C) :
    (C.extremePoints ℝ).Finite := by
  first
  | obtain ⟨S, hS, rfl⟩ := hC
    exact hS.subset extremePoints_convexHull_subset

theorem IsFiniteHull.singleton (x : E) : IsFiniteHull ({x} : Set E) := by
  first
  | exact ⟨{x}, finite_singleton x, (convexHull_singleton (𝕜 := ℝ) x).symm⟩

theorem IsFiniteHull.zero : IsFiniteHull (0 : Set E) := IsFiniteHull.singleton 0

theorem IsFiniteHull.affine_image {C : Set E} (hC : IsFiniteHull C)
    (f : E →ᵃ[ℝ] F) : IsFiniteHull (f '' C) := by
  first
  | obtain ⟨S, hS, rfl⟩ := hC
    exact ⟨f '' S, hS.image f, f.image_convexHull S⟩

theorem IsFiniteHull.linear_image {C : Set E} (hC : IsFiniteHull C)
    (f : E →ₗ[ℝ] F) : IsFiniteHull (f '' C) :=
  hC.affine_image f.toAffineMap

theorem IsFiniteHull.add {A B : Set E} (hA : IsFiniteHull A) (hB : IsFiniteHull B) :
    IsFiniteHull (A + B) := by
  first
  | obtain ⟨S, hS, rfl⟩ := hA
    obtain ⟨T, hT, rfl⟩ := hB
    exact ⟨S + T, hS.add hT, (convexHull_add S T).symm⟩

theorem IsFiniteHull.smul {C : Set E} (hC : IsFiniteHull C) (r : ℝ) :
    IsFiniteHull (r • C) := by
  first
  | obtain ⟨S, hS, rfl⟩ := hC
    exact ⟨r • S, hS.image (fun x => r • x), (convexHull_smul r S).symm⟩

theorem IsFiniteHull.sum {ι : Type*} (s : Finset ι) (C : ι → Set E)
    (hC : ∀ i ∈ s, IsFiniteHull (C i)) : IsFiniteHull (∑ i ∈ s, C i) := by
  first
  | exact Finset.sum_induction C IsFiniteHull (fun _ _ ha hb => ha.add hb)
      IsFiniteHull.zero hC

theorem IsFiniteHull.weighted_sum {ι : Type*} (s : Finset ι) (C : ι → Set E)
    (hC : ∀ i ∈ s, IsFiniteHull (C i)) (t : ι → ℝ) :
    IsFiniteHull (∑ i ∈ s, t i • C i) :=
  IsFiniteHull.sum s _ (fun i hi => (hC i hi).smul (t i))

/-- A face may be empty or lower dimensional; both cases are included. -/
theorem IsFiniteHull.exposed {C : Set E} (hC : IsFiniteHull C) (l : E →L[ℝ] ℝ) :
    IsFiniteHull (l.toExposed C) := by
  first
  | have he : IsExposed ℝ C (l.toExposed C) := ContinuousLinearMap.toExposed.isExposed
    have hf : ((l.toExposed C).extremePoints ℝ).Finite :=
      hC.finite_extremePoints.subset he.isExtreme.extremePoints_subset_extremePoints
    have hclosed : IsClosed (convexHull ℝ ((l.toExposed C).extremePoints ℝ)) :=
      hf.isClosed_convexHull ℝ
    refine ⟨(l.toExposed C).extremePoints ℝ, hf, ?_⟩
    have h := closure_convexHull_extremePoints (he.isCompact hC.isCompact) (he.convex hC.convex)
    rw [hclosed.closure_eq] at h
    exact h.symm

theorem IsFiniteHull.exists_finset {C : Set E} (hC : IsFiniteHull C) :
    ∃ S : Finset E, C = convexHull ℝ (S : Set E) := by
  first
  | classical
    obtain ⟨S, hS, hC⟩ := hC
    exact ⟨hS.toFinset, by simpa using hC⟩

section Volume

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

/-- A convex body with empty interior has zero ambient volume. -/
theorem volume_eq_zero_of_empty_interior {C : Set E} (hc : Convex ℝ C)
    (hC : interior C = ∅) : volume C = 0 := by
  first
  | have hspan : affineSpan ℝ C ≠ ⊤ := by
      intro h
      have hn := hc.interior_nonempty_iff_affineSpan_eq_top.mpr h
      rw [hC] at hn
      exact Set.not_nonempty_empty hn
    exact measure_mono_null (subset_affineSpan ℝ C)
      (Measure.addHaar_affineSubspace volume _ hspan)

end Volume
end VolumePolynomials.PolytopeGeometry
end -- closes the original EOF section from source line 21
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/finite_polytope.lean -/

/- BEGIN SOURCE: volume_polynomials/body_centering.lean -/
section

@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Centering the tuple for the facet induction

An interior point of a Minkowski sum is the sum of points in its summands.
Translating by these points puts zero in every summand and in the interior of
the total sum. If the total sum has empty interior, all weighted sums have zero
ambient volume after centering. Thus no full-dimensional hypothesis is needed
in the eventual polynomiality theorem.
-/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials
open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]

theorem sum_translateBody (K : ι → ConvexBody E) (v : ι → E) :
    (∑ i, translateBody (v i) (K i)) = translateBody (∑ i, v i) (∑ i, K i) := by
  first
  | simp only [translateBody, Finset.sum_add_distrib]
    congr 1
    exact (map_sum (pointBodyHom (E := E)) _ _).symm

theorem zero_mem_sum_body (K : ι → ConvexBody E) (hK : ∀ i, (0 : E) ∈ K i) :
    (0 : E) ∈ ∑ i, K i := by
  first
  | rw [mem_sum_body]
    exact ⟨fun _ => 0, hK, Finset.sum_const_zero⟩

/-- The translation vectors are actual points of the original summands. -/
theorem exists_centered_translates (K : ι → ConvexBody E)
    (hfull : (interior ((∑ i, K i : ConvexBody E) : Set E)).Nonempty) :
    ∃ p : ι → E, (∀ i, p i ∈ K i) ∧
      (∀ i, (0 : E) ∈ translateBody (-p i) (K i)) ∧
      (0 : E) ∈ interior ((∑ i, translateBody (-p i) (K i) : ConvexBody E) : Set E) := by
  first
  | obtain ⟨x, hx⟩ := hfull
    obtain ⟨p, hp, hsum⟩ := (mem_sum_body K x).mp (interior_subset hx)
    refine ⟨p, hp, (fun i => zero_mem_translateBody_neg (hp i)), ?_⟩
    rw [sum_translateBody, Finset.sum_neg_distrib, hsum, coe_translateBody, interior_vadd]
    exact ⟨x, hx, neg_add_cancel x⟩

theorem isFiniteHull_translateBody {K : ConvexBody E}
    (hK : IsFiniteHull (K : Set E)) (v : E) :
    IsFiniteHull (translateBody v K : Set E) := by
  first
  | change IsFiniteHull (({v} : Set E) + (K : Set E))
    exact (IsFiniteHull.singleton v).add hK

section Measure
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem weighted_sum_measure_zero_of_empty_interior (K : ι → ConvexBody E)
    (hK : ∀ i, (0 : E) ∈ K i)
    (hempty : interior ((∑ i, K i : ConvexBody E) : Set E) = ∅) (t : ι → ℝ) :
    μ ((∑ i, t i • K i : ConvexBody E) : Set E) = 0 := by
  first
  | let S : Set E := ((∑ i, K i : ConvexBody E) : Set E)
    let U : Submodule ℝ E := Submodule.span ℝ S
    have hspan : affineSpan ℝ S ≠ ⊤ := by
      intro h
      have hn := (∑ i, K i : ConvexBody E).convex.interior_nonempty_iff_affineSpan_eq_top.mpr h
      rw [hempty] at hn
      exact Set.not_nonempty_empty hn
    have hU : U ≠ ⊤ := by
      intro h
      apply hspan
      rw [affineSpan_eq_span_of_zero_mem
        (mem_affineSpan ℝ (zero_mem_sum_body K hK))]
      change U.toAffineSubspace = ⊤
      rw [h]
      rfl
    apply measure_mono_null _ (Measure.addHaar_submodule μ U hU)
    intro x hx
    obtain ⟨p, hp, rfl⟩ := (mem_sum_body (fun i => t i • K i) x).mp hx
    apply Submodule.sum_mem
    intro i _
    obtain ⟨y, hy, heq⟩ := hp i
    rw [← heq]
    exact U.smul_mem (t i) (Submodule.subset_span (body_le_sum_of_zero_mem K hK i hy))

theorem hasPositiveVolumePolynomial_of_empty_interior {n : ℕ}
    (K : Fin n → ConvexBody E) (hK : ∀ i, (0 : E) ∈ K i)
    (hempty : interior ((∑ i, K i : ConvexBody E) : Set E) = ∅) :
    HasPositiveVolumePolynomial μ K := by
  first
  | refine ⟨0, MvPolynomial.isHomogeneous_zero (σ := Fin n) (R := ℝ) _,
      PolynomialNonnegativeCoefficients.zero, fun t _ => ?_⟩
    rw [map_zero, Measure.real,
      weighted_sum_measure_zero_of_empty_interior μ K hK hempty t, ENNReal.toReal_zero]

/-- Removing the centering and full-dimensional restrictions from the finite
polytope induction. Its premise is precisely the centered geometric case. -/
theorem hasPositiveVolumePolynomial_of_centered_case {n : ℕ}
    (hcenter : ∀ L : Fin n → ConvexBody E,
      (∀ i, IsFiniteHull (L i : Set E)) → (∀ i, (0 : E) ∈ L i) →
      (0 : E) ∈ interior ((∑ i, L i : ConvexBody E) : Set E) →
      HasPositiveVolumePolynomial μ L)
    (K : Fin n → ConvexBody E) (hpoly : ∀ i, IsFiniteHull (K i : Set E)) :
    HasPositiveVolumePolynomial μ K := by
  first
  | classical
    choose p hp using fun i => (K i).nonempty
    let L : Fin n → ConvexBody E := fun i => translateBody (-p i) (K i)
    have hzero : ∀ i, (0 : E) ∈ L i := fun i => zero_mem_translateBody_neg (hp i)
    have hfinite : ∀ i, IsFiniteHull (L i : Set E) :=
      fun i => isFiniteHull_translateBody (hpoly i) (-p i)
    have hL : HasPositiveVolumePolynomial μ L := by
      by_cases hfull : (interior ((∑ i, L i : ConvexBody E) : Set E)).Nonempty
      · obtain ⟨q, _, hqzero, hqfull⟩ := exists_centered_translates L hfull
        have hQ := hcenter (fun i => translateBody (-q i) (L i))
          (fun i => isFiniteHull_translateBody (hfinite i) (-q i)) hqzero hqfull
        have hback := HasPositiveVolumePolynomial.translate μ hQ (fun i => q i)
        simpa only [translateBody_translate, add_neg_cancel, translateBody_zero] using hback
      · exact hasPositiveVolumePolynomial_of_empty_interior μ L hzero
          (Set.not_nonempty_iff_eq_empty.mp hfull)
    have hback := HasPositiveVolumePolynomial.translate μ hL p
    simpa only [L, translateBody_translate, add_neg_cancel, translateBody_zero] using hback

end Measure
end VolumePolynomials
end -- closes the original EOF section from source line 8
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/body_centering.lean -/

/- BEGIN SOURCE: volume_polynomials/finite_body_approximation.lean -/
section

@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Approximation by actual finite convex hulls

Finite nets inside a compact convex body give inscribed polytopes at arbitrarily
small Hausdorff distance. The closed finite-dimensional evaluation range then
transfers polynomiality, including nonnegativity of every coefficient, from
all polytopes to all convex bodies. The polytope theorem remains an explicit
premise of the transfer lemma and must be proved separately.
-/

open Set Metric Topology
open scoped Topology BigOperators

namespace VolumePolynomials
open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def finiteHullBody (S : Set E) (hS : S.Finite) (hne : S.Nonempty) : ConvexBody E where
  carrier := convexHull ℝ S
  convex' := convex_convexHull ℝ S
  isCompact' := hS.isCompact_convexHull ℝ
  nonempty' := hne.mono (subset_convexHull ℝ S)

theorem finiteHullBody_isFiniteHull (S : Set E) (hS : S.Finite) (hne : S.Nonempty) :
    IsFiniteHull (finiteHullBody S hS hne : Set E) := ⟨S, hS, rfl⟩

/-- The approximating vertices lie in the original body. -/
theorem exists_inscribed_finiteHullBody (K : ConvexBody E) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ConvexBody E, IsFiniteHull (P : Set E) ∧ P ≤ K ∧ dist P K < ε := by
  first
  | obtain ⟨S, hSK, hS, hcover⟩ :=
      Metric.finite_approx_of_totallyBounded K.isCompact.totallyBounded (ε / 2) (half_pos hε)
    have hne : S.Nonempty := by
      obtain ⟨x, hx⟩ := K.nonempty
      obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hcover hx)
      exact ⟨y, hy⟩
    let P := finiteHullBody S hS hne
    have hPK : P ≤ K := convexHull_min hSK K.convex
    refine ⟨P, finiteHullBody_isFiniteHull S hS hne, hPK, ?_⟩
    have hdist : dist P K ≤ ε / 2 := by
      change hausdorffDist (P : Set E) (K : Set E) ≤ ε / 2
      apply hausdorffDist_le_of_mem_dist (half_pos hε).le
      · intro x hx
        exact ⟨x, hPK hx, by simpa using (half_pos hε).le⟩
      · intro x hx
        obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
        exact ⟨y, subset_convexHull ℝ S hy, (Metric.mem_ball.mp hxy).le⟩
    exact hdist.trans_lt (half_lt_self hε)

theorem dense_finiteHullBodies :
    Dense {K : ConvexBody E | IsFiniteHull (K : Set E)} := by
  first
  | rw [Metric.dense_iff]
    intro K ε hε
    obtain ⟨P, hp, _, hdist⟩ := exists_inscribed_finiteHullBody K hε
    exact ⟨P, hdist, hp⟩

theorem dense_finiteHullBodyTuples (n : ℕ) :
    Dense {K : Fin n → ConvexBody E | ∀ i, IsFiniteHull (K i : Set E)} := by
  first
  | simpa [Set.pi] using
      (dense_pi Set.univ (fun (_ : Fin n) _ => dense_finiteHullBodies (E := E)))

def NonnegativeCoefficients (n d : ℕ) : Set (Coefficients n d) :=
  {c | ∀ α, 0 ≤ c α}

theorem isClosed_nonnegativeCoefficients (n d : ℕ) :
    IsClosed (NonnegativeCoefficients n d) := by
  first
  | change IsClosed {c : Coefficients n d | ∀ α, c α ∈ Set.Ici (0 : ℝ)}
    simp only [ofPred_forall]
    exact isClosed_iInter fun α => isClosed_Ici.preimage (continuous_apply α)

theorem isClosed_tuples_with_nonnegative_volume_polynomial (n d : ℕ) :
    IsClosed {K : Fin n → Body d |
      ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c} := by
  first
  | have hclosed := (isClosedEmbedding_evaluation n d).isClosedMap
      (NonnegativeCoefficients n d) (isClosed_nonnegativeCoefficients n d)
    have heq : {K : Fin n → Body d |
        ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c} =
        volumeEvaluation ⁻¹' (evaluationEmbedding n d '' NonnegativeCoefficients n d) := by
      ext K
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image,
        NonnegativeCoefficients, realizes_iff_evaluation_eq]
    rw [heq]
    exact hclosed.preimage (continuous_volumeEvaluation n d)

/-- The only premise is the full polytope theorem, with no vertex bound or
general-position restriction. The conclusion covers every compact convex body. -/
theorem exists_nonnegative_realizes_of_all_finiteHulls (n d : ℕ)
    (hpoly : ∀ K : Fin n → Body d, (∀ i, IsFiniteHull (K i : Set (Space d))) →
      ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c)
    (K : Fin n → Body d) :
    ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c := by
  first
  | have hsub : {L : Fin n → Body d | ∀ i, IsFiniteHull (L i : Set (Space d))} ⊆
        {L | ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes L c} := hpoly
    exact closure_minimal hsub (isClosed_tuples_with_nonnegative_volume_polynomial n d)
      (dense_finiteHullBodyTuples (E := Space d) n K)

end VolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/finite_body_approximation.lean -/

/- BEGIN SOURCE: volume_polynomials/polytope_foundation.lean -/
section
/-
Adapted from openai/math, commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Released under the Apache License 2.0; see vendor/openai-math/LICENSE.
Unused surface-measure definitions are omitted; two support proofs use direct compact maximizers.
All adaptations and exact unchanged source lines are recorded in audit/polytope-foundation-lines.json.
Original sources and hashes: audit/openai-polytope-provenance.json.
Regenerate with scripts/bundle-polytope-foundation.py. No checked status is implied.
-/

@[expose] public section

/- UPSTREAM SOURCE: vendor/openai-math/ProjectionVolume/Model.lean -/
noncomputable section

namespace OAI

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace Paper092

noncomputable def simplexConstant (d : ℕ) : ℝ :=
  (d + 1) * (d : ℝ) ^ d / d.factorial

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

def normalHyperplane {n : ℕ} (u : Euclidean n) : Submodule ℝ (Euclidean n) :=
  (Submodule.span ℝ ({u} : Set (Euclidean n)))ᗮ

def projectionVolume {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n) : ENNReal :=
  (volume : Measure (normalHyperplane u))
    ((normalHyperplane u).orthogonalProjectionOnto '' K)

def brightness {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n) : ℝ :=
  ‖u‖ * (projectionVolume K u).toReal

def projectionBody {n : ℕ} (K : Set (Euclidean n)) : Set (Euclidean n) :=
  {y | ∀ u, ⟪u, y⟫ ≤ brightness K u}

def normalizedProjectionVolume {n : ℕ} (K : Set (Euclidean n)) : ℝ :=
  (volume (projectionBody K)).toReal / (volume K).toReal ^ (n - 1)

def standardSimplex (n : ℕ) : Set (Euclidean n) :=
  convexHull ℝ (insert 0 (Set.range fun i : Fin n => EuclideanSpace.single i (1 : ℝ)))

def firstBlock (x : Euclidean 20) : Euclidean 10 :=
  WithLp.toLp 2 (fun i : Fin 10 => x (Fin.castAdd 10 i))

def secondBlock (x : Euclidean 20) : Euclidean 10 :=
  WithLp.toLp 2 (fun i : Fin 10 => x (Fin.natAdd 10 i))

def productWitness : Set (Euclidean 20) :=
  {x | firstBlock x ∈ standardSimplex 10 ∧ secondBlock x ∈ standardSimplex 10}

end Paper092

end

end OAI
end

/- UPSTREAM SOURCE: vendor/openai-math/ProjectionVolume/Basic.lean -/
noncomputable section

namespace OAI

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Paper092

theorem normalHyperplane_volume_is_canonical {n : ℕ} (u : Euclidean n) :
    (volume : Measure (normalHyperplane u)) =
      (stdOrthonormalBasis ℝ (normalHyperplane u)).toBasis.addHaar := rfl

theorem normalHyperplane_finrank {n : ℕ} (u : Euclidean n) (hu : u ≠ 0) :
    Module.finrank ℝ (normalHyperplane u) = n - 1 := by
  have h := (Submodule.span ℝ ({u} : Set (Euclidean n))).finrank_add_finrank_orthogonal
  simp only [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h
  change Module.finrank ℝ ((Submodule.span ℝ ({u} : Set (Euclidean n)))ᗮ) = n - 1
  omega

end Paper092

end

end OAI
end

/- UPSTREAM SOURCE: vendor/openai-math/ProjectionVolume/PolytopeDefinitions.lean -/
noncomputable section

namespace OAI

universe uι

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

noncomputable section

namespace Paper092

structure HPolytope (d : ℕ) (ι : Type uι) [Fintype ι] where
  normal : ι → Euclidean d
  offset : ι → ℝ
  normal_unit : ∀ i, ‖normal i‖ = 1
  compact : IsCompact {x : Euclidean d | ∀ i, ⟪normal i, x⟫ ≤ offset i}
  strict_feasible : ∃ x : Euclidean d, ∀ i, ⟪normal i, x⟫ < offset i
  distinct : Function.Injective (fun i => (normal i, offset i))

namespace HPolytope

def body {d : ℕ} {ι : Type uι} [Fintype ι] (P : HPolytope d ι) : Set (Euclidean d) :=
  {x | ∀ i, ⟪P.normal i, x⟫ ≤ P.offset i}

def face {d : ℕ} {ι : Type uι} [Fintype ι] (P : HPolytope d ι) (i : ι) :
    Set (Euclidean d) :=
  {x | x ∈ P.body ∧ ⟪P.normal i, x⟫ = P.offset i}

end HPolytope
end Paper092

end

end OAI
end

/- UPSTREAM SOURCE: vendor/openai-math/ProjectionVolume/PolytopeOperations.lean -/
noncomputable section

namespace OAI

universe uι uκ

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

noncomputable section
namespace Paper092.HPolytope

variable {d : ℕ} {ι : Type uι} {κ : Type uκ} [Fintype ι] [Fintype κ]

def reindex (P : HPolytope d ι) (e : κ ≃ ι) : HPolytope d κ where
  normal i := P.normal (e i)
  offset i := P.offset (e i)
  normal_unit i := P.normal_unit (e i)
  compact := by
    convert P.compact using 1
    ext x
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := e.surjective i
      exact h j
    · intro h j
      exact h (e j)
  strict_feasible := by
    obtain ⟨x, hx⟩ := P.strict_feasible
    exact ⟨x, fun i => hx (e i)⟩
  distinct := fun i j h => e.injective (P.distinct h)

theorem reindex_body (P : HPolytope d ι) (e : κ ≃ ι) :
    (P.reindex e).body = P.body := by
  ext x
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact h j
  · intro h j
    exact h (e j)

def translate (P : HPolytope d ι) (v : Euclidean d) : HPolytope d ι where
  normal := P.normal
  offset i := P.offset i + ⟪P.normal i, v⟫
  normal_unit := P.normal_unit
  compact := by
    have heq : {x : Euclidean d | ∀ i, ⟪P.normal i, x⟫ ≤ P.offset i + ⟪P.normal i, v⟫} =
        (fun x => v + x) '' P.body := by
      ext x
      constructor
      · intro hx
        refine ⟨x - v, ?_, by abel_nf⟩
        intro i
        have := hx i
        simpa only [inner_sub_right, sub_le_iff_le_add] using this
      · rintro ⟨x, hx, rfl⟩ i
        simpa only [inner_add_right, add_comm] using add_le_add_right (hx i) ⟪P.normal i, v⟫
    rw [heq]
    exact P.compact.image (continuous_const.add continuous_id)
  strict_feasible := by
    obtain ⟨x, hx⟩ := P.strict_feasible
    refine ⟨v + x, fun i => ?_⟩
    simpa only [inner_add_right, add_comm] using add_lt_add_right (hx i) ⟪P.normal i, v⟫
  distinct := by
    intro i j h
    apply P.distinct
    have hn := congrArg Prod.fst h
    have ho := congrArg Prod.snd h
    dsimp at hn ho
    exact Prod.ext hn (by simpa only [hn, add_left_inj] using ho)

theorem translate_body (P : HPolytope d ι) (v : Euclidean d) :
    (P.translate v).body = v +ᵥ P.body := by
  ext x
  constructor
  · intro hx
    refine ⟨x - v, ?_, by dsimp; abel_nf⟩
    intro i
    have h := hx i
    change ⟪P.normal i, x⟫ ≤ P.offset i + ⟪P.normal i, v⟫ at h
    simpa only [inner_sub_right, sub_le_iff_le_add] using h
  · rintro ⟨x, hx, rfl⟩ i
    change ⟪P.normal i, v + x⟫ ≤ P.offset i + ⟪P.normal i, v⟫
    simpa only [inner_add_right, add_comm] using add_le_add_right (hx i) ⟪P.normal i, v⟫

end Paper092.HPolytope

end

end OAI
end

/- UPSTREAM SOURCE: vendor/openai-math/ProjectionVolume/FiniteVertices.lean -/
noncomputable section

namespace OAI

universe uι

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Paper092
namespace HPolytope

variable {d : ℕ} {ι : Type uι} [Fintype ι] (P : HPolytope d ι)

theorem extreme_active_unique {x y : Euclidean d}
    (hx : x ∈ P.body.extremePoints ℝ)
    (ha : ∀ i, ⟪P.normal i, x⟫ = P.offset i → ⟪P.normal i, y⟫ = P.offset i) :
    y = x := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
      ⟪P.normal i, x⟫ < P.offset i →
        ⟪P.normal i, x + t • (y - x)⟫ < P.offset i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : ⟪P.normal i, x⟫ < P.offset i
    · have h : ∀ᶠ t : ℝ in 𝓝 0,
          ⟪P.normal i, x + t • (y - x)⟫ < P.offset i :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hi)
      filter_upwards [h] with t ht
      exact fun _ => ht
    · exact Filter.Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  have hpert (t : ℝ) (ht : dist t 0 < ε) : x + t • (y - x) ∈ P.body := by
    intro i
    rcases (hx.1 i).lt_or_eq with hi | hi
    · exact (hsmall ht i hi).le
    · simp [inner_add_right, inner_smul_right, inner_sub_right, hi, ha i hi]
  have hp : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hm : dist (-(ε / 2)) 0 < ε := by simpa using hp
  have hxplus := hx.2 (hpert (ε / 2) hp)
    (show x - (ε / 2) • (y - x) ∈ P.body by simpa only [neg_smul, ← sub_eq_add_neg] using hpert (-(ε / 2)) hm)
    (mem_openSegment_add_sub (𝕜 := ℝ) x ((ε / 2) • (y - x)))
  have hz : (ε / 2) • (y - x) = 0 := add_left_cancel (hxplus.trans (add_zero x).symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (ne_of_gt (half_pos hε)))

theorem finite_extremePoints : (P.body.extremePoints ℝ).Finite := by
  classical
  let active (x : Euclidean d) : Finset ι :=
    Finset.univ.filter (fun i => ⟪P.normal i, x⟫ = P.offset i)
  have hi : Set.InjOn active (P.body.extremePoints ℝ) := by
    intro x hx y _ hxy
    apply (P.extreme_active_unique hx ?_).symm
    intro i hix
    have hm : i ∈ active x := by simp [active, hix]
    rw [hxy] at hm
    exact (Finset.mem_filter.mp hm).2
  exact (Set.toFinite (Set.univ : Set (Finset ι))).of_injOn
    (fun _ _ => Set.mem_univ _) hi

theorem eq_convexHull_extremePoints : P.body = convexHull ℝ (P.body.extremePoints ℝ) := by
  have hc : Convex ℝ P.body := by
    change Convex ℝ {x : Euclidean d | ∀ i, ⟪P.normal i, x⟫ ≤ P.offset i}
    simp only [Set.ofPred_forall]
    exact convex_iInter fun i => (convex_Iic (P.offset i)).linear_preimage
      (innerSL ℝ (P.normal i)).toLinearMap
  have h := closure_convexHull_extremePoints P.compact hc
  change closure (convexHull ℝ (P.body.extremePoints ℝ)) = P.body at h
  rw [P.finite_extremePoints.isClosed_convexHull ℝ |>.closure_eq] at h
  exact h.symm

end HPolytope

theorem halfspaces_are_finite_convex_hull {d : ℕ} {ι : Type uι} [Fintype ι]
    (P : HPolytope d ι) :
    ∃ S : Finset (Euclidean d), P.body = convexHull ℝ (S : Set (Euclidean d)) := by
  classical
  exact ⟨P.finite_extremePoints.toFinset, by simpa using P.eq_convexHull_extremePoints⟩
end Paper092

end OAI
end

/- UPSTREAM SOURCE: vendor/openai-math/ProjectionVolume/SupportGeometry.lean -/
noncomputable section

namespace OAI

universe uE uF uι uH

open Set
open scoped Pointwise

namespace Paper092.SupportGeometry

variable {E : Type uE} {F : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def support (K : Set E) (f : E →L[ℝ] ℝ) : ℝ := sSup (f '' K)

theorem le_support {K : Set E} (hK : IsCompact K) (f : E →L[ℝ] ℝ)
    {x : E} (hx : x ∈ K) : f x ≤ support K f :=
  le_csSup (hK.image f.continuous).bddAbove (mem_image_of_mem f hx)

theorem support_le {K : Set E} (hK : K.Nonempty) (f : E →L[ℝ] ℝ)
    {a : ℝ} (ha : ∀ x ∈ K, f x ≤ a) : support K f ≤ a :=
  csSup_le (hK.image f) (by rintro _ ⟨x, hx, rfl⟩; exact ha x hx)

theorem exists_support {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (f : E →L[ℝ] ℝ) : ∃ x ∈ K, f x = support K f :=
  (hK.image f.continuous).sSup_mem (hne.image f)

theorem support_add {A B : Set E} (hA : IsCompact A) (hneA : A.Nonempty)
    (hB : IsCompact B) (hneB : B.Nonempty) (f : E →L[ℝ] ℝ) :
    support (A + B) f = support A f + support B f := by
  first
  | obtain ⟨a, ha, hea⟩ := exists_support hA hneA f
    obtain ⟨b, hb, heb⟩ := exists_support hB hneB f
    apply le_antisymm
    · apply support_le (hneA.add hneB) f
      rintro x ⟨u, hu, v, hv, rfl⟩
      simpa only [map_add] using add_le_add (le_support hA f hu) (le_support hB f hv)
    · have h := le_support (hA.add hB) f (show a + b ∈ A + B from ⟨a, ha, b, hb, rfl⟩)
      simpa only [map_add, hea, heb] using h

theorem support_smul (K : Set E) (f : E →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) :
    support (c • K) f = c * support K f := by
  unfold support
  rw [image_smul_comm f c K (fun x => f.map_smul c x), Real.sSup_smul_of_nonneg hc]
  rfl

theorem support_prod {A : Set E} {B : Set F} (hA : IsCompact A) (hneA : A.Nonempty)
    (hB : IsCompact B) (hneB : B.Nonempty) (f : E →L[ℝ] ℝ) (g : F →L[ℝ] ℝ) :
    support (A ×ˢ B) (f.coprod g) = support A f + support B g := by
  first
  | obtain ⟨a, ha, hea⟩ := exists_support hA hneA f
    obtain ⟨b, hb, heb⟩ := exists_support hB hneB g
    apply le_antisymm
    · apply support_le (hneA.prod hneB) (f.coprod g)
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      change f u + g v ≤ support A f + support B g
      exact add_le_add (le_support hA f hu) (le_support hB g hv)
    · have h := le_support (hA.prod hB) (f.coprod g)
        (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩)
      change f a + g b ≤ support (A ×ˢ B) (f.coprod g) at h
      simpa only [hea, heb] using h

theorem support_sum {ι : Type uι} (s : Finset ι) (K : ι → Set E)
    (hK : ∀ i ∈ s, IsCompact (K i)) (hne : ∀ i ∈ s, (K i).Nonempty)
    (f : E →L[ℝ] ℝ) : support (∑ i ∈ s, K i) f = ∑ i ∈ s, support (K i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [support]
  | @insert i s hi ih =>
    have hKs : ∀ j ∈ s, IsCompact (K j) := fun j hj => hK j (Finset.mem_insert_of_mem hj)
    have hnes : ∀ j ∈ s, (K j).Nonempty := fun j hj => hne j (Finset.mem_insert_of_mem hj)
    have hcompact : IsCompact (∑ j ∈ s, K j) :=
      Finset.sum_induction K IsCompact (fun _ _ ha hb => ha.add hb)
        isCompact_singleton hKs
    have hnonempty : (∑ j ∈ s, K j).Nonempty :=
      Finset.sum_induction K Set.Nonempty (fun _ _ ha hb => ha.add hb)
        (singleton_nonempty 0) hnes
    rw [Finset.sum_insert hi,
      support_add (hK i (Finset.mem_insert_self i s)) (hne i (Finset.mem_insert_self i s))
        hcompact hnonempty, ih hKs hnes, Finset.sum_insert hi]

theorem mem_iff_le_support {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) {x : E} :
    x ∈ K ↔ ∀ f : E →L[ℝ] ℝ, f x ≤ support K f := by
  refine ⟨fun hx f => le_support hK f hx, fun h => ?_⟩
  by_contra hx
  obtain ⟨f, u, hu, hux⟩ := geometric_hahn_banach_closed_point hconv hK.isClosed hx
  exact (hux.trans_le ((h f).trans (support_le hne f fun y hy => (hu y hy).le))).false

theorem eq_of_support_eq {A B : Set E} (hA : IsCompact A) (hneA : A.Nonempty)
    (hconvA : Convex ℝ A) (hB : IsCompact B) (hneB : B.Nonempty)
    (hconvB : Convex ℝ B) (h : ∀ f : E →L[ℝ] ℝ, support A f = support B f) : A = B := by
  ext x
  simp only [mem_iff_le_support hA hneA hconvA, mem_iff_le_support hB hneB hconvB, h]

theorem isCompact_segment (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem support_segment (x y : E) (f : E →L[ℝ] ℝ) :
    support (segment ℝ x y) f = max (f x) (f y) := by
  unfold support
  rw [show f '' segment ℝ x y = segment ℝ (f x) (f y) from
    image_segment ℝ f.toLinearMap.toAffineMap x y]
  rw [segment_eq_Icc', csSup_Icc (min_le_max)]

theorem support_centered_segment (v : E) (f : E →L[ℝ] ℝ) :
    support (segment ℝ (-(1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • v)) f = |f v| / 2 := by
  simp only [support_segment, map_smul, smul_eq_mul, neg_mul]
  rw [max_comm, ← abs_eq_max_neg, abs_mul]
  norm_num
  ring

theorem support_sum_centered_segments {ι : Type uι} (s : Finset ι) (v : ι → E)
    (f : E →L[ℝ] ℝ) :
    support (∑ i ∈ s, segment ℝ (-(1 / 2 : ℝ) • v i) ((1 / 2 : ℝ) • v i)) f =
      (1 / 2 : ℝ) * ∑ i ∈ s, |f (v i)| := by
  rw [support_sum s _ (fun _ _ => isCompact_segment _ _)
    (fun _ _ => ⟨_, left_mem_segment ℝ _ _⟩)]
  simp_rw [support_centered_segment, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

theorem eq_sum_centered_segments_iff {ι : Type uι} {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) (hconv : Convex ℝ K) (s : Finset ι) (v : ι → E) :
    K = ∑ i ∈ s, segment ℝ (-(1 / 2 : ℝ) • v i) ((1 / 2 : ℝ) • v i) ↔
      ∀ f : E →L[ℝ] ℝ, support K f = (1 / 2 : ℝ) * ∑ i ∈ s, |f (v i)| := by
  constructor
  · intro h f
    rw [h, support_sum_centered_segments]
  · intro h
    apply eq_of_support_eq hK hne hconv
    · exact Finset.sum_induction _ IsCompact (fun _ _ ha hb => ha.add hb)
        isCompact_singleton (fun _ _ => isCompact_segment _ _)
    · exact Finset.sum_induction _ Set.Nonempty (fun _ _ ha hb => ha.add hb)
        (singleton_nonempty 0) (fun _ _ => ⟨_, left_mem_segment ℝ _ _⟩)
    · exact Finset.sum_induction _ (Convex ℝ) (fun _ _ ha hb => ha.add hb)
        (convex_singleton 0) (fun _ _ => convex_segment _ _)
    · intro f
      rw [h f, support_sum_centered_segments]

section InnerProduct

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem mem_iff_inner_le_support {K : Set H} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) {x : H} :
    x ∈ K ↔ ∀ u : H, inner ℝ u x ≤ support K (innerSL ℝ u) := by
  rw [mem_iff_le_support hK hne hconv]
  constructor
  · intro h u
    exact h (innerSL ℝ u)
  · intro h f
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
    exact h u

theorem halfSpaces_eq_of_eq_support {K : Set H} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) (p : H → ℝ) (hp : ∀ u, p u = support K (innerSL ℝ u)) :
    {x | ∀ u : H, inner ℝ u x ≤ p u} = K := by
  ext x
  simp_rw [mem_ofPred_eq, hp]
  exact (mem_iff_inner_le_support hK hne hconv).symm

theorem eq_of_inner_support_eq {A B : Set H} (hA : IsCompact A) (hneA : A.Nonempty)
    (hconvA : Convex ℝ A) (hB : IsCompact B) (hneB : B.Nonempty)
    (hconvB : Convex ℝ B)
    (h : ∀ u : H, support A (innerSL ℝ u) = support B (innerSL ℝ u)) : A = B := by
  ext x
  simp only [mem_iff_inner_le_support hA hneA hconvA,
    mem_iff_inner_le_support hB hneB hconvB, h]

end InnerProduct

end Paper092.SupportGeometry

end OAI
end

/- UPSTREAM SOURCE: vendor/openai-math/ProjectionVolume/PolarRepresentation.lean -/
noncomputable section

namespace OAI

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

noncomputable section
namespace Paper092

def halfspacePolar {d : ℕ} (K : Set (Euclidean d)) : Set (Euclidean d) :=
  {u | ∀ x ∈ K, ⟪u, x⟫ ≤ 1}

theorem halfspacePolar_convexHull {d : ℕ} (S : Set (Euclidean d)) :
    halfspacePolar (convexHull ℝ S) = halfspacePolar S := by
  ext u
  constructor
  · intro h x hx
    exact h x (subset_convexHull ℝ S hx)
  · intro h x hx
    have hc : Convex ℝ {y : Euclidean d | ⟪u, y⟫ ≤ 1} :=
      (convex_Iic (1 : ℝ)).linear_preimage (innerSL ℝ u).toLinearMap
    exact convexHull_min h hc hx

theorem halfspacePolar_isClosed {d : ℕ} (K : Set (Euclidean d)) :
    IsClosed (halfspacePolar K) := by
  unfold halfspacePolar
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem halfspacePolar_bipolar {d : ℕ} {K : Set (Euclidean d)}
    (hK : IsClosed K) (hc : Convex ℝ K) (h0 : (0 : Euclidean d) ∈ K) :
    halfspacePolar (halfspacePolar K) = K := by
  ext x
  constructor
  · intro hx
    by_contra hnot
    obtain ⟨f, r, hr, hxgt⟩ := geometric_hahn_banach_closed_point hc hK hnot
    have hr0 : 0 < r := by simpa using hr 0 h0
    obtain ⟨u, hu⟩ := (InnerProductSpace.toDual ℝ (Euclidean d)).surjective f
    have hf (z : Euclidean d) : ⟪u, z⟫ = f z := by
      exact congrArg (fun g : StrongDual ℝ (Euclidean d) => g z) hu
    have hp : r⁻¹ • u ∈ halfspacePolar K := by
      intro z hz
      rw [real_inner_smul_left, hf]
      have := mul_le_mul_of_nonneg_left (hr z hz).le (inv_nonneg.mpr hr0.le)
      simpa [hr0.ne'] using this
    have h := hx (r⁻¹ • u) hp
    rw [real_inner_smul_right, real_inner_comm u x, hf] at h
    have hh := mul_le_mul_of_nonneg_left h hr0.le
    have hle : f x ≤ r := by simpa [← mul_assoc, hr0.ne'] using hh
    exact (not_le_of_gt hxgt) hle
  · intro hx u hu
    simpa only [real_inner_comm] using hu x hx

theorem halfspacePolar_isCompact {d : ℕ} {K : Set (Euclidean d)}
    (h0 : (0 : Euclidean d) ∈ interior K) : IsCompact (halfspacePolar K) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨halfspacePolar_isClosed K, isBounded_iff_forall_norm_le.mpr ⟨2 / r, ?_⟩⟩
  intro y hy
  by_cases hz : y = 0
  · subst y
    simp only [norm_zero]
    positivity
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hz
  have hx : ((r / 2) / ‖y‖) • y ∈ K := by
    apply hball
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos (half_pos hr) hn), div_mul_cancel₀ _ hn.ne']
    linarith
  have h := hy _ hx
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have heq : (r / 2 / ‖y‖) * ‖y‖ ^ 2 = (r / 2) * ‖y‖ := by field_simp
  rw [heq] at h
  apply (le_div_iff₀ hr).mpr
  nlinarith

theorem finite_polar_has_halfspaces {d : ℕ} (S : Finset (Euclidean d))
    (hc : IsCompact (halfspacePolar (S : Set (Euclidean d)))) :
    ∃ (m : ℕ) (P : HPolytope d (Fin m)), P.body = halfspacePolar (S : Set (Euclidean d)) := by
  classical
  let T := S.filter (fun x => x ≠ 0)
  let J := {x // x ∈ T}
  have hn (i : J) : 0 < ‖(i : Euclidean d)‖ :=
    norm_pos_iff.mpr (Finset.mem_filter.mp i.property).2
  have heq : {x : Euclidean d | ∀ i : J,
      ⟪‖(i : Euclidean d)‖⁻¹ • (i : Euclidean d), x⟫ ≤ ‖(i : Euclidean d)‖⁻¹} =
      halfspacePolar (S : Set (Euclidean d)) := by
    ext x
    constructor
    · intro hx y hy
      by_cases hy0 : y = 0
      · simp [hy0]
      let i : J := ⟨y, Finset.mem_filter.mpr ⟨hy, hy0⟩⟩
      have h := mul_le_mul_of_nonneg_left (hx i) (hn i).le
      rw [real_inner_smul_left] at h
      dsimp only [i] at h
      simpa only [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0), one_mul, real_inner_comm] using h
    · intro hx i
      have h := mul_le_mul_of_nonneg_left (hx i (Finset.mem_filter.mp i.property).1)
        (inv_nonneg.mpr (hn i).le)
      rw [real_inner_smul_left]
      simpa only [mul_one, real_inner_comm] using h
  let P : HPolytope d J := {
    normal := fun i => ‖(i : Euclidean d)‖⁻¹ • (i : Euclidean d)
    offset := fun i => ‖(i : Euclidean d)‖⁻¹
    normal_unit := fun i => by simp [norm_smul, (hn i).ne']
    compact := by rw [heq]; exact hc
    strict_feasible := ⟨0, fun i => by simpa using inv_pos.mpr (hn i)⟩
    distinct := by
      intro i j h
      have hnorm : ‖(i : Euclidean d)‖ = ‖(j : Euclidean d)‖ :=
        inv_inj.mp (congrArg Prod.snd h)
      have hv := congrArg Prod.fst h
      apply Subtype.ext
      have hs := congrArg (fun v : Euclidean d => ‖(i : Euclidean d)‖ • v) hv
      simpa only [smul_smul, ← hnorm, mul_inv_cancel₀ (hn i).ne', one_smul] using hs }
  refine ⟨Fintype.card J, P.reindex (Fintype.equivFin J).symm, ?_⟩
  rw [HPolytope.reindex_body]
  exact heq

theorem finite_convex_hull_has_halfspaces_centered {d : ℕ} (S : Finset (Euclidean d))
    (h0 : (0 : Euclidean d) ∈ interior (convexHull ℝ (S : Set (Euclidean d)))) :
    ∃ (m : ℕ) (P : HPolytope d (Fin m)), P.body = convexHull ℝ (S : Set (Euclidean d)) := by
  have hc : IsCompact (halfspacePolar (S : Set (Euclidean d))) := by
    rw [← halfspacePolar_convexHull]
    exact halfspacePolar_isCompact h0
  obtain ⟨m, P, hP⟩ := finite_polar_has_halfspaces S hc
  obtain ⟨T, hT⟩ := halfspaces_are_finite_convex_hull P
  have heq : halfspacePolar (T : Set (Euclidean d)) = convexHull ℝ (S : Set (Euclidean d)) := by
    calc
      halfspacePolar (T : Set (Euclidean d)) =
          halfspacePolar (convexHull ℝ (T : Set (Euclidean d))) := (halfspacePolar_convexHull _).symm
      _ = halfspacePolar P.body := by rw [hT]
      _ = halfspacePolar (halfspacePolar (S : Set (Euclidean d))) := by rw [hP]
      _ = halfspacePolar (halfspacePolar (convexHull ℝ (S : Set (Euclidean d)))) := by
        rw [halfspacePolar_convexHull]
      _ = convexHull ℝ (S : Set (Euclidean d)) := halfspacePolar_bipolar
        (S.finite_toSet.isClosed_convexHull ℝ) (convex_convexHull ℝ _) (interior_subset h0)
  obtain ⟨n, Q, hQ⟩ := finite_polar_has_halfspaces T
    (by rw [heq]; exact S.finite_toSet.isCompact_convexHull ℝ)
  exact ⟨n, Q, hQ.trans heq⟩

theorem finite_convex_hull_has_halfspaces {d : ℕ} (S : Finset (Euclidean d))
    (hint : (interior (convexHull ℝ (S : Set (Euclidean d)))).Nonempty) :
    ∃ (m : ℕ) (P : HPolytope d (Fin m)), P.body = convexHull ℝ (S : Set (Euclidean d)) := by
  classical
  obtain ⟨v, hv⟩ := hint
  let S₀ : Finset (Euclidean d) := S.image (fun x => x - v)
  have hS₀ : convexHull ℝ (S₀ : Set (Euclidean d)) =
      (-v) +ᵥ convexHull ℝ (S : Set (Euclidean d)) := by
    dsimp [S₀]
    rw [Finset.coe_image]
    have himage : (fun x : Euclidean d => x - v) '' (S : Set (Euclidean d)) =
        (-v) +ᵥ (S : Set (Euclidean d)) := by
      change (fun x : Euclidean d => x - v) '' (S : Set (Euclidean d)) =
        (fun x => -v + x) '' (S : Set (Euclidean d))
      congr 1
      funext x
      abel
    rw [himage, convexHull_vadd]
  have h0 : (0 : Euclidean d) ∈ interior (convexHull ℝ (S₀ : Set (Euclidean d))) := by
    rw [hS₀, interior_vadd]
    exact ⟨v, hv, by simp⟩
  obtain ⟨m, P, hP⟩ := finite_convex_hull_has_halfspaces_centered S₀ h0
  refine ⟨m, P.translate v, ?_⟩
  rw [HPolytope.translate_body, hP, hS₀]
  simp

end Paper092

end

end OAI
end
end -- closes the original EOF section from source line 24
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polytope_foundation.lean -/

/- BEGIN SOURCE: volume_polynomials/polytope_facet_geometry.lean -/
section
/-
The exposed-face span and intrinsic-interior arguments below are adapted from
openai/math, commit adc7f1241b42e322a6451854ab7e4b4c146bf78a, Apache-2.0.
Original source files and hashes are retained under vendor/openai-math and
in audit/openai-polytope-provenance.json. Selected original theorem bodies are
preserved verbatim. The active-constraint proof and unit-normal comparison are
new proofs here, avoiding the upstream projection-front and surface-area theory.
-/


@[expose] public section
set_option autoImplicit false

noncomputable section
open Set
open scoped RealInnerProductSpace Pointwise

namespace OAI.Paper092

def exposedFace {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n) : Set (Euclidean n) :=
  (innerSL ℝ u).toExposed K

@[simp] theorem exposedFace_zero {n : ℕ} (K : Set (Euclidean n)) : exposedFace K 0 = K := by
  first
  | ext x
    simp [exposedFace, ContinuousLinearMap.toExposed]

theorem exposedFace_nonempty {n : ℕ} (K : Set (Euclidean n)) (hK : IsCompact K)
    (hne : K.Nonempty) (u : Euclidean n) : (exposedFace K u).Nonempty := by
  first
  | obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (innerSL ℝ u).continuous.continuousOn
    exact ⟨x, hx, hmax⟩

theorem exposedFace_vectorSpan_le_normalHyperplane {n : ℕ}
    (K : Set (Euclidean n)) (u : Euclidean n) :
    vectorSpan ℝ (exposedFace K u) ≤ normalHyperplane u := by
  first
  | rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪u, x - y⟫ = 0
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (le_antisymm (hy.2 x hx.1) (hx.2 y hy.1))

theorem exposedFace_finrank_le {n : ℕ} (K : Set (Euclidean n))
    {u : Euclidean n} (hu : u ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ (exposedFace K u)) ≤ n - 1 := by
  first
  | have h := Submodule.finrank_mono (exposedFace_vectorSpan_le_normalHyperplane K u)
    rwa [normalHyperplane_finrank u hu] at h

theorem inner_eq_of_mem_intrinsicInterior {d : ℕ} {S : Set (Euclidean d)}
    {x : Euclidean d} (hx : x ∈ intrinsicInterior ℝ S) (v : Euclidean d)
    (hmax : ∀ z ∈ S, ⟪v, z⟫ ≤ ⟪v, x⟫) :
    ∀ z ∈ S, ⟪v, z⟫ = ⟪v, x⟫ := by
  first
  | obtain ⟨xQ, hxQ, rfl⟩ := mem_intrinsicInterior.mp hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxQ)
    intro z hz
    by_cases hzx : z = xQ.val
    · simp only [hzx]
    let t : ℝ := ε / (2 * ‖xQ.val - z‖)
    have hnorm : 0 < ‖xQ.val - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzx))
    have ht : 0 < t := div_pos hε (mul_pos (by norm_num) hnorm)
    let y : affineSpan ℝ S := ⟨xQ.val + t • (xQ.val - z), by
      simpa only [vsub_eq_sub, vadd_eq_add, add_comm] using
        (affineSpan ℝ S).smul_vsub_vadd_mem t xQ.property
          (subset_affineSpan ℝ S hz) xQ.property⟩
    have hyball : y ∈ Metric.ball xQ ε := by
      change dist (xQ.val + t • (xQ.val - z)) xQ.val < ε
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have heq : t * ‖xQ.val - z‖ = ε / 2 := by
        dsimp [t]
        field_simp
      rw [heq]
      linarith
    have hy : y.val ∈ S := hball hyball
    have hle := hmax y.val hy
    change ⟪v, xQ.val + t • (xQ.val - z)⟫ ≤ ⟪v, xQ.val⟫ at hle
    rw [inner_add_right, real_inner_smul_right, inner_sub_right] at hle
    exact le_antisymm (hmax z hz) (by nlinarith)

namespace HPolytope

variable {d : ℕ} {ι : Type*} [Fintype ι] (P : HPolytope d ι)

theorem body_convex : Convex ℝ P.body := by
  first
  | intro x hx y hy a b ha hb hab i
    simp only [inner_add_right, real_inner_smul_right]
    calc
      a * ⟪P.normal i, x⟫ + b * ⟪P.normal i, y⟫ ≤
          a * P.offset i + b * P.offset i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
          (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = P.offset i := by rw [← add_mul, hab, one_mul]

theorem body_nonempty : P.body.Nonempty := by
  first
  | obtain ⟨x, hx⟩ := P.strict_feasible
    exact ⟨x, fun i => (hx i).le⟩

theorem exists_active_of_mem_exposedFace {u x : Euclidean d} (hu : u ≠ 0)
    (hx : x ∈ exposedFace P.body u) : ∃ i, x ∈ P.face i := by
  first
  | classical
    by_contra hnone
    have hstrict : ∀ i, ⟪P.normal i, x⟫ < P.offset i := by
      intro i
      exact lt_of_le_of_ne (hx.1 i) (fun h => hnone ⟨i, hx.1, h⟩)
    let S : Set (Euclidean d) := ⋂ i, {y | ⟪P.normal i, y⟫ < P.offset i}
    have hS : IsOpen S := isOpen_iInter_of_finite fun i =>
      isOpen_lt (innerSL ℝ (P.normal i)).continuous continuous_const
    have hxS : x ∈ S := mem_iInter.mpr hstrict
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS x hxS
    have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let t : ℝ := ε / (2 * ‖u‖)
    have ht : 0 < t := div_pos hε (mul_pos (by norm_num) hnorm)
    have hyball : x + t • u ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      have heq : t * ‖u‖ = ε / 2 := by dsimp [t]; field_simp
      rw [heq]
      linarith
    have hy : x + t • u ∈ P.body :=
      fun i => (mem_iInter.mp (hball hyball) i).le
    have hmax := hx.2 (x + t • u) hy
    change ⟪u, x + t • u⟫ ≤ ⟪u, x⟫ at hmax
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hmax
    have hpos := mul_pos ht (sq_pos_of_pos hnorm)
    linarith

theorem exposedFace_eq_face {u : Euclidean d} (hu : u ≠ 0)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (exposedFace P.body u)) = d - 1) :
    ∃ i, exposedFace P.body u = P.face i := by
  first
  | have hconv : Convex ℝ (exposedFace P.body u) :=
      (show IsExposed ℝ P.body (exposedFace P.body u) from
        ContinuousLinearMap.toExposed.isExposed).convex P.body_convex
    have hne := exposedFace_nonempty P.body P.compact P.body_nonempty u
    obtain ⟨x, hx⟩ := (intrinsicInterior_nonempty hconv).mpr hne
    have hxF : x ∈ exposedFace P.body u := intrinsicInterior_subset hx
    obtain ⟨i, hxi⟩ := P.exists_active_of_mem_exposedFace hu hxF
    have hinner : ∀ z ∈ exposedFace P.body u, ⟪P.normal i, z⟫ = P.offset i := by
      intro z hz
      apply Eq.trans (inner_eq_of_mem_intrinsicInterior hx (P.normal i) ?_ z hz) hxi.2
      intro y hy
      rw [hxi.2]
      exact hy.1 i
    have hle : vectorSpan ℝ (exposedFace P.body u) ≤ normalHyperplane (P.normal i) := by
      rw [vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, b, hb, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      change ⟪P.normal i, a - b⟫ = 0
      rw [inner_sub_right, hinner a ha, hinner b hb, sub_self]
    have hn : P.normal i ≠ 0 := by
      intro h
      have hnorm := P.normal_unit i
      rw [h, norm_zero] at hnorm
      norm_num at hnorm
    have hspan_i : vectorSpan ℝ (exposedFace P.body u) = normalHyperplane (P.normal i) :=
      Submodule.eq_of_le_of_finrank_eq hle (hdim.trans (normalHyperplane_finrank _ hn).symm)
    have hspan_u : vectorSpan ℝ (exposedFace P.body u) = normalHyperplane u :=
      Submodule.eq_of_le_of_finrank_eq (exposedFace_vectorSpan_le_normalHyperplane P.body u)
        (hdim.trans (normalHyperplane_finrank u hu).symm)
    refine ⟨i, Subset.antisymm (fun z hz => ⟨hz.1, hinner z hz⟩) ?_⟩
    intro y hy
    have hyi : y - x ∈ normalHyperplane (P.normal i) := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [inner_sub_right, hy.2, hxi.2, sub_self]
    have hyu : y - x ∈ normalHyperplane u := by
      rwa [← hspan_u, hspan_i]
    have heq : ⟪u, y⟫ = ⟪u, x⟫ := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hyu
      simpa only [inner_sub_right, sub_eq_zero] using h
    refine ⟨hy.1, ?_⟩
    intro z hz
    change ⟪u, z⟫ ≤ ⟪u, y⟫
    rw [heq]
    exact hxF.2 z hz

theorem exists_strict_face_point_of_essential (i : ι)
    (hessential : ¬ ∀ x : Euclidean d,
      (∀ j, j ≠ i → ⟪P.normal j, x⟫ ≤ P.offset j) → ⟪P.normal i, x⟫ ≤ P.offset i) :
    ∃ x ∈ P.face i, ∀ j, j ≠ i → ⟪P.normal j, x⟫ < P.offset j := by
  first
  | classical
    push Not at hessential
    obtain ⟨y, hy, hyi⟩ := hessential
    obtain ⟨z, hz⟩ := P.strict_feasible
    have hden : 0 < ⟪P.normal i, y⟫ - ⟪P.normal i, z⟫ := by linarith [hz i]
    let t : ℝ := (P.offset i - ⟪P.normal i, z⟫) /
      (⟪P.normal i, y⟫ - ⟪P.normal i, z⟫)
    have ht0 : 0 < t := div_pos (sub_pos.mpr (hz i)) hden
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    have htmul : t * (⟪P.normal i, y⟫ - ⟪P.normal i, z⟫) =
        P.offset i - ⟪P.normal i, z⟫ := div_mul_cancel₀ _ hden.ne'
    let x := (1 - t) • z + t • y
    have hxi : ⟪P.normal i, x⟫ = P.offset i := by
      dsimp [x]
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith
    have hxj : ∀ j, j ≠ i → ⟪P.normal j, x⟫ < P.offset j := by
      intro j hji
      have hleft := mul_lt_mul_of_pos_left (hz j) (sub_pos.mpr ht1)
      have hright := mul_le_mul_of_nonneg_left (hy j hji) ht0.le
      dsimp [x]
      simp only [inner_add_right, real_inner_smul_right]
      nlinarith
    refine ⟨x, ⟨?_, hxi⟩, hxj⟩
    intro j
    by_cases hji : j = i
    · simpa only [hji, hxi] using le_refl (P.offset i)
    · exact (hxj j hji).le

theorem affineSpan_face_of_essential (i : ι)
    (hessential : ¬ ∀ x : Euclidean d,
      (∀ j, j ≠ i → ⟪P.normal j, x⟫ ≤ P.offset j) → ⟪P.normal i, x⟫ ≤ P.offset i) :
    (affineSpan ℝ (P.face i) : Set (Euclidean d)) =
      {y | ⟪P.normal i, y⟫ = P.offset i} := by
  first
  | classical
    let Q : AffineSubspace ℝ (Euclidean d) :=
      (affineSpan ℝ ({P.offset i} : Set ℝ)).comap (innerₛₗ ℝ (P.normal i)).toAffineMap
    have hQ (y : Euclidean d) : y ∈ Q ↔ ⟪P.normal i, y⟫ = P.offset i := by
      simp [Q]
    have hle : affineSpan ℝ (P.face i) ≤ Q := by
      apply affineSpan_le.mpr
      intro y hy
      exact (hQ y).mpr hy.2
    ext y
    constructor
    · exact fun hy => (hQ y).mp (hle hy)
    · intro hy
      change ⟪P.normal i, y⟫ = P.offset i at hy
      change y ∈ affineSpan ℝ (P.face i)
      obtain ⟨x, hx, hxstrict⟩ := P.exists_strict_face_point_of_essential i hessential
      have hxspan : x ∈ affineSpan ℝ (P.face i) := subset_affineSpan ℝ _ hx
      by_cases hxy : y = x
      · simpa only [hxy] using hxspan
      let S : Set (Euclidean d) := ⋂ j : {j : ι // j ≠ i},
        {z | ⟪P.normal j.val, z⟫ < P.offset j.val}
      have hopen : IsOpen S := isOpen_iInter_of_finite fun j =>
        isOpen_lt (innerSL ℝ (P.normal j.val)).continuous continuous_const
      have hxS : x ∈ S := mem_iInter.mpr (fun j => hxstrict j.val j.property)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxS
      have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      let t : ℝ := ε / (2 * ‖y - x‖)
      have ht : 0 < t := div_pos hε (mul_pos (by norm_num) hnorm)
      let z := x + t • (y - x)
      have hzball : z ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖x + t • (y - x) - x‖ < ε
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        dsimp [t]
        have heq : ε / (2 * ‖y - x‖) * ‖y - x‖ = ε / 2 := by field_simp
        rw [heq]
        linarith
      have hzS := hball hzball
      have hzi : ⟪P.normal i, z⟫ = P.offset i := by
        dsimp [z]
        simp only [inner_add_right, real_inner_smul_right, inner_sub_right, hy, hx.2,
          sub_self, mul_zero, add_zero]
      have hzface : z ∈ P.face i := by
        refine ⟨?_, hzi⟩
        intro j
        by_cases hji : j = i
        · simpa only [hji, hzi] using le_refl (P.offset i)
        · exact (mem_iInter.mp hzS ⟨j, hji⟩).le
      have hzspan := subset_affineSpan ℝ (P.face i) hzface
      have hmem := (affineSpan ℝ (P.face i)).smul_vsub_vadd_mem t⁻¹ hzspan hxspan hxspan
      have heq : t⁻¹ • (z - x) + x = y := by
        dsimp [z]
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_add_cancel]
      simpa only [vsub_eq_sub, vadd_eq_add, heq] using hmem

/-- The outward unit normal of a genuine exposed facet is one of the finite
halfspace normals. Strict feasibility fixes its orientation. -/
theorem unit_normal_mem_of_exposed_finrank {u : Euclidean d}
    (hu : ‖u‖ = 1)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (exposedFace P.body u)) = d - 1) :
    ∃ i, u = P.normal i := by
  first
  | have hu0 : u ≠ 0 := by intro h; simpa [h] using hu
    obtain ⟨i, hi⟩ := P.exposedFace_eq_face hu0 hdim
    have hn0 : P.normal i ≠ 0 := by
      intro h
      simpa [h] using P.normal_unit i
    have hFi : vectorSpan ℝ (exposedFace P.body u) ≤ normalHyperplane (P.normal i) := by
      rw [vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, b, hb, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      change ⟪P.normal i, a - b⟫ = 0
      have ha' : a ∈ P.face i := hi ▸ ha
      have hb' : b ∈ P.face i := hi ▸ hb
      rw [inner_sub_right, ha'.2, hb'.2, sub_self]
    have hspan_i : vectorSpan ℝ (exposedFace P.body u) = normalHyperplane (P.normal i) :=
      Submodule.eq_of_le_of_finrank_eq hFi
        (hdim.trans (normalHyperplane_finrank _ hn0).symm)
    have hspan_u : vectorSpan ℝ (exposedFace P.body u) = normalHyperplane u :=
      Submodule.eq_of_le_of_finrank_eq (exposedFace_vectorSpan_le_normalHyperplane _ u)
        (hdim.trans (normalHyperplane_finrank u hu0).symm)
    have hH : normalHyperplane (P.normal i) = normalHyperplane u :=
      hspan_i.symm.trans hspan_u
    have hspan : Submodule.span ℝ {P.normal i} = Submodule.span ℝ {u} := by
      have h := congrArg Submodule.orthogonal hH
      simpa only [normalHyperplane, Submodule.orthogonal_orthogonal] using h
    have humem : u ∈ Submodule.span ℝ {P.normal i} := by
      rw [hspan]
      exact Submodule.subset_span (mem_singleton u)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp humem
    have habs : |c| = 1 := by
      have h := congrArg norm hc
      simpa only [norm_smul, Real.norm_eq_abs, P.normal_unit, hu, mul_one] using h
    obtain ⟨x, hx⟩ := exposedFace_nonempty P.body P.compact P.body_nonempty u
    have hxi : x ∈ P.face i := hi ▸ hx
    obtain ⟨p, hp⟩ := P.strict_feasible
    have hpbody : p ∈ P.body := fun j => (hp j).le
    have hm := hx.2 p hpbody
    change ⟪u, p⟫ ≤ ⟪u, x⟫ at hm
    rw [← hc, real_inner_smul_left, real_inner_smul_left, hxi.2] at hm
    have hdiff : 0 < P.offset i - ⟪P.normal i, p⟫ := sub_pos.mpr (hp i)
    have hc0 : 0 ≤ c := by nlinarith
    have hc1 : c = 1 := by simpa only [abs_of_nonneg hc0] using habs
    refine ⟨i, ?_⟩
    simpa only [hc1, one_smul] using hc.symm

end HPolytope
end OAI.Paper092

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092

/-- Every positive weighted sum uses only the finite facet-normal directions of
its unweighted total. The constituent sets may be lower dimensional. -/
theorem positive_sum_facet_normals {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Set (Euclidean d)) (hA : ∀ i, IsCompact (A i))
    (hne : ∀ i, (A i).Nonempty) (P : HPolytope d κ)
    (hP : P.body = ∑ i, A i) (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    {u : Euclidean d} (hu : ‖u‖ = 1)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (exposedFace (∑ i, t i • A i) u)) = d - 1) :
    ∃ i, u = P.normal i := by
  first
  | apply P.unit_normal_mem_of_exposed_finrank hu
    rw [hP]
    change Module.finrank ℝ (vectorSpan ℝ ((innerSL ℝ u).toExposed (∑ i, A i))) = _
    have heq := PolytopeFaces.vectorSpan_exposed_weighted_sum (innerSL ℝ u)
      Finset.univ A t (fun i _ => hA i) (fun i _ => hne i) (fun i _ => ht i)
    rw [← heq]
    exact hdim

end VolumePolynomials.PolytopeGeometry
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 16
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polytope_facet_geometry.lean -/

/- BEGIN SOURCE: volume_polynomials/irredundant_halfspaces.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Removing redundant inequalities from a finite halfspace representation

The finite family of inequalities is reduced by a minimum-cardinality argument.
Its body is preserved exactly. No assumption about the original presentation
being irredundant, or about every listed supporting face being a facet, is made.
-/

noncomputable section
open Set
open scoped RealInnerProductSpace

namespace OAI.Paper092.HPolytope

variable {d : ℕ} {ι : Type*} [Fintype ι] (P : HPolytope d ι)

def IsEssential (i : ι) : Prop :=
  ¬ ∀ x : Euclidean d,
    (∀ j, j ≠ i → ⟪P.normal j, x⟫ ≤ P.offset j) → ⟪P.normal i, x⟫ ≤ P.offset i

theorem vectorSpan_face_of_essential (i : ι) (hi : P.IsEssential i) :
    vectorSpan ℝ (P.face i) = normalHyperplane (P.normal i) := by
  first
  | apply le_antisymm
    · rw [vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      change ⟪P.normal i, x - y⟫ = 0
      rw [inner_sub_right, hx.2, hy.2, sub_self]
    · intro v hv
      obtain ⟨x, hx, _⟩ := P.exists_strict_face_point_of_essential i hi
      have hxspan := subset_affineSpan ℝ (P.face i) hx
      have hvinner := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
      have hyspan : x + v ∈ affineSpan ℝ (P.face i) := by
        change x + v ∈ (affineSpan ℝ (P.face i) : Set (Euclidean d))
        rw [P.affineSpan_face_of_essential i hi]
        change ⟪P.normal i, x + v⟫ = P.offset i
        rw [inner_add_right, hx.2, hvinner, add_zero]
      have hvdir := (affineSpan ℝ (P.face i)).vsub_mem_direction hyspan hxspan
      simpa only [direction_affineSpan, vsub_eq_sub, add_sub_cancel_left] using hvdir

theorem finrank_face_of_essential (i : ι) (hi : P.IsEssential i) :
    Module.finrank ℝ (vectorSpan ℝ (P.face i)) = d - 1 := by
  first
  | rw [P.vectorSpan_face_of_essential i hi]
    apply normalHyperplane_finrank
    intro h
    simpa [h] using P.normal_unit i

theorem face_eq_exposedFace (i : ι) (hne : (P.face i).Nonempty) :
    P.face i = exposedFace P.body (P.normal i) := by
  first
  | ext x
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro y hy
      change ⟪P.normal i, y⟫ ≤ ⟪P.normal i, x⟫
      rw [hx.2]
      exact hy i
    · intro hx
      obtain ⟨y, hy⟩ := hne
      refine ⟨hx.1, le_antisymm (hx.1 i) ?_⟩
      have h := hx.2 y hy.1
      change ⟪P.normal i, y⟫ ≤ ⟪P.normal i, x⟫ at h
      rwa [hy.2] at h

theorem offset_eq_support (i : ι) (hne : (P.face i).Nonempty) :
    P.offset i = SupportGeometry.support P.body (innerSL ℝ (P.normal i)) := by
  first
  | obtain ⟨x, hx⟩ := hne
    apply le_antisymm
    · have h := SupportGeometry.le_support P.compact (innerSL ℝ (P.normal i)) hx.1
      change ⟪P.normal i, x⟫ ≤ SupportGeometry.support P.body (innerSL ℝ (P.normal i)) at h
      rwa [hx.2] at h
    · exact SupportGeometry.support_le P.body_nonempty _ (fun y hy => hy i)

/-- A subset of the original inequalities with exactly the original body. -/
def RepresentsBody (s : Finset ι) : Prop :=
  ∀ x : Euclidean d, (∀ i ∈ s, ⟪P.normal i, x⟫ ≤ P.offset i) ↔ x ∈ P.body

theorem representsBody_univ : P.RepresentsBody Finset.univ := by
  first
  | intro x
    simp [body]

def restrict (s : Finset ι) (hs : P.RepresentsBody s) : HPolytope d s where
  normal i := P.normal i.val
  offset i := P.offset i.val
  normal_unit i := P.normal_unit i.val
  compact := by
    first
    | convert P.compact using 1
      ext x
      constructor
      · intro hx
        exact (hs x).mp (fun i hi => hx ⟨i, hi⟩)
      · intro hx i
        exact (hs x).mpr hx i.val i.property
  strict_feasible := by
    first
    | obtain ⟨x, hx⟩ := P.strict_feasible
      exact ⟨x, fun i => hx i.val⟩
  distinct := by
    first
    | intro i j h
      apply Subtype.ext
      exact P.distinct h

@[simp] theorem restrict_body (s : Finset ι) (hs : P.RepresentsBody s) :
    (P.restrict s hs).body = P.body := by
  first
  | ext x
    constructor
    · intro hx
      exact (hs x).mp (fun i hi => hx ⟨i, hi⟩)
    · intro hx i
      exact (hs x).mpr hx i.val i.property

/-- A finite halfspace presentation always contains an irredundant subfamily. -/
theorem exists_irredundant_restriction :
    ∃ s : Finset ι, ∃ hs : P.RepresentsBody s,
      ∀ i : s, (P.restrict s hs).IsEssential i := by
  first
  | classical
    have hex : ∃ k : ℕ, ∃ s : Finset ι, P.RepresentsBody s ∧ s.card = k :=
      ⟨Finset.univ.card, Finset.univ, P.representsBody_univ, rfl⟩
    obtain ⟨s, hs, hcard⟩ := Nat.find_spec hex
    have hminimal : ∀ r : Finset ι, P.RepresentsBody r → s.card ≤ r.card := by
      intro r hr
      rw [hcard]
      exact Nat.find_min' hex ⟨r, hr, rfl⟩
    refine ⟨s, hs, ?_⟩
    intro i hi
    change ∀ x : Euclidean d,
      (∀ j : s, j ≠ i → ⟪P.normal j.val, x⟫ ≤ P.offset j.val) →
        ⟪P.normal i.val, x⟫ ≤ P.offset i.val at hi
    have herase : P.RepresentsBody (s.erase i.val) := by
      intro x
      constructor
      · intro hx
        apply (hs x).mp
        intro j hj
        by_cases hji : j = i.val
        · subst j
          apply hi x
          intro k hki
          exact hx k.val (Finset.mem_erase.mpr
            ⟨fun h => hki (Subtype.ext h), k.property⟩)
        · exact hx j (Finset.mem_erase.mpr ⟨hji, hj⟩)
      · intro hx j hj
        exact (hs x).mpr hx j (Finset.mem_of_mem_erase hj)
    exact (not_lt_of_ge (hminimal _ herase)) (Finset.card_erase_lt_of_mem i.property)

theorem exists_irredundant :
    ∃ k : ℕ, ∃ Q : HPolytope d (Fin k),
      Q.body = P.body ∧ ∀ i, Q.IsEssential i := by
  first
  | classical
    obtain ⟨s, hs, he⟩ := P.exists_irredundant_restriction
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    refine ⟨Fintype.card s, (P.restrict s hs).reindex e, ?_, ?_⟩
    · rw [reindex_body, restrict_body]
    · intro i hred
      apply he (e i)
      intro x hx
      apply hred x
      intro j hji
      apply hx (e j)
      exact fun h => hji (e.injective h)

end OAI.Paper092.HPolytope
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/irredundant_halfspaces.lean -/

/- BEGIN SOURCE: volume_polynomials/fixed_facet_normals.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# One finite family of normals for every positive Minkowski sum

The proof uses finite V/H representation, removal of redundant inequalities,
and the invariant direction spaces of exposed faces. The resulting halfspace
formula is an exact equality of the original sets for every positive real
assignment of weights. Summands may have arbitrary affine dimension.
-/

noncomputable section
open Set
open scoped Pointwise RealInnerProductSpace BigOperators

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092

theorem IsFiniteHull.has_halfspaces {d : ℕ} {C : Set (Euclidean d)}
    (hC : IsFiniteHull C) (hint : (interior C).Nonempty) :
    ∃ k : ℕ, ∃ P : HPolytope d (Fin k), P.body = C := by
  first
  | obtain ⟨S, rfl⟩ := hC.exists_finset
    exact finite_convex_hull_has_halfspaces S hint

theorem IsFiniteHull.has_irredundant_halfspaces {d : ℕ} {C : Set (Euclidean d)}
    (hC : IsFiniteHull C) (hint : (interior C).Nonempty) :
    ∃ k : ℕ, ∃ P : HPolytope d (Fin k),
      P.body = C ∧ ∀ i, P.IsEssential i := by
  first
  | obtain ⟨k, P, hP⟩ := hC.has_halfspaces hint
    obtain ⟨m, Q, hQ, he⟩ := P.exists_irredundant
    exact ⟨m, Q, hQ.trans hP, he⟩

theorem positive_sum_interior_nonempty_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (A : ι → Set E)
    (hc : ∀ i, Convex ℝ (A i)) (hne : ∀ i, (A i).Nonempty)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    (interior (∑ i, t i • A i)).Nonempty ↔ (interior (∑ i, A i)).Nonempty := by
  first
  | have hneA : (∑ i, A i).Nonempty :=
      PolytopeFaces.nonempty_sum Finset.univ A (fun i _ => hne i)
    have hnet : (∑ i, t i • A i).Nonempty :=
      PolytopeFaces.nonempty_sum Finset.univ _ (fun i _ => (hne i).image _)
    have hconvA : Convex ℝ (∑ i, A i) := convex_sum A (fun i _ => hc i)
    have hconvt : Convex ℝ (∑ i, t i • A i) :=
      convex_sum _ (fun i _ => (hc i).smul (t i))
    rw [hconvt.interior_nonempty_iff_affineSpan_eq_top,
      hconvA.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E hnet,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E hneA,
      PolytopeFaces.vectorSpan_weighted_sum Finset.univ A t
        (fun i _ => hne i) (fun i _ => ht i)]

theorem support_positive_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (A : ι → Set E)
    (hA : ∀ i, IsCompact (A i)) (hne : ∀ i, (A i).Nonempty)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) (l : E →L[ℝ] ℝ) :
    SupportGeometry.support (∑ i, t i • A i) l =
      ∑ i, t i * SupportGeometry.support (A i) l := by
  first
  | have hcompact : ∀ i, IsCompact (t i • A i) := fun i =>
      (hA i).image (continuous_const.smul continuous_id)
    have hnonempty : ∀ i, (t i • A i).Nonempty := fun i =>
      (hne i).image (fun x => t i • x)
    rw [SupportGeometry.support_sum Finset.univ (fun i => t i • A i)
      (fun i _ => hcompact i) (fun i _ => hnonempty i)]
    apply Finset.sum_congr rfl
    intro i hi
    exact SupportGeometry.support_smul (A i) l (ht i).le

/-- Every positive sum has precisely the halfspaces determined by the normals
of any fixed H-representation of the unweighted total and its own supports. -/
theorem positive_sum_eq_support_halfspaces
    {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Set (Euclidean d)) (hA : ∀ i, IsFiniteHull (A i))
    (hne : ∀ i, (A i).Nonempty) (hint : (interior (∑ i, A i)).Nonempty)
    (P : HPolytope d κ) (hP : P.body = ∑ i, A i)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    (∑ i, t i • A i) =
      {x | ∀ i, ⟪P.normal i, x⟫ ≤
        SupportGeometry.support (∑ j, t j • A j) (innerSL ℝ (P.normal i))} := by
  first
  | have hCt := IsFiniteHull.weighted_sum Finset.univ A (fun i _ => hA i) t
    have hnt : (interior (∑ i, t i • A i)).Nonempty :=
      (positive_sum_interior_nonempty_iff A (fun i => (hA i).convex) hne t ht).mpr hint
    obtain ⟨m, Q, hQ, he⟩ := hCt.has_irredundant_halfspaces hnt
    ext x
    constructor
    · intro hx i
      exact SupportGeometry.le_support hCt.isCompact (innerSL ℝ (P.normal i)) hx
    · intro hx
      rw [← hQ]
      intro j
      have hneF : (Q.face j).Nonempty := by
        obtain ⟨y, hy, _⟩ := Q.exists_strict_face_point_of_essential j (he j)
        exact ⟨y, hy⟩
      have hface : Q.face j = exposedFace (∑ i, t i • A i) (Q.normal j) := by
        rw [Q.face_eq_exposedFace j hneF, hQ]
      have hdim : Module.finrank ℝ
          (vectorSpan ℝ (exposedFace (∑ i, t i • A i) (Q.normal j))) = d - 1 := by
        rw [← hface]
        exact Q.finrank_face_of_essential j (he j)
      obtain ⟨i, hi⟩ := positive_sum_facet_normals A (fun i => (hA i).isCompact)
        hne P hP t ht (Q.normal_unit j) hdim
      rw [Q.offset_eq_support j hneF, hQ, hi]
      exact hx i

/-- The fixed halfspace offsets are linear functions of the positive weights. -/
theorem positive_sum_eq_fixed_halfspaces
    {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Set (Euclidean d)) (hA : ∀ i, IsFiniteHull (A i))
    (hne : ∀ i, (A i).Nonempty) (hint : (interior (∑ i, A i)).Nonempty)
    (P : HPolytope d κ) (hP : P.body = ∑ i, A i)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    (∑ i, t i • A i) =
      {x | ∀ i, ⟪P.normal i, x⟫ ≤
        ∑ j, t j * SupportGeometry.support (A j) (innerSL ℝ (P.normal i))} := by
  first
  | rw [positive_sum_eq_support_halfspaces A hA hne hint P hP t ht]
    congr 1
    funext x
    apply propext
    simp_rw [support_positive_sum A (fun i => (hA i).isCompact) hne t ht]

end VolumePolynomials.PolytopeGeometry

namespace OAI.Paper092.HPolytope

open VolumePolynomials.PolytopeGeometry

theorem normal_injective_of_essential {d : ℕ} {ι : Type*} [Fintype ι]
    (P : HPolytope d ι) (he : ∀ i, P.IsEssential i) : Function.Injective P.normal := by
  first
  | intro i j hij
    have hnei : (P.face i).Nonempty := by
      obtain ⟨x, hx, _⟩ := P.exists_strict_face_point_of_essential i (he i)
      exact ⟨x, hx⟩
    have hnej : (P.face j).Nonempty := by
      obtain ⟨x, hx, _⟩ := P.exists_strict_face_point_of_essential j (he j)
      exact ⟨x, hx⟩
    apply P.distinct
    refine Prod.ext hij ?_
    change P.offset i = P.offset j
    rw [P.offset_eq_support i hnei, P.offset_eq_support j hnej, hij]

end OAI.Paper092.HPolytope
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/fixed_facet_normals.lean -/

/- BEGIN SOURCE: volume_polynomials/linear_frame.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Linear frames adapted to a nonzero functional

The kernel coordinate is literal subtraction of a chosen right inverse.
The volume factor is the positive scalar furnished by uniqueness of actual
additive Haar measures. No determinant or orthonormal-basis normalization is
needed, and no change of measure is left as an unproved hypothesis.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Module

namespace VolumePolynomials.LinearFrame

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def kernelPart (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    E →ₗ[ℝ] LinearMap.ker l.toLinearMap where
  toFun x := ⟨x - l x • v, by simp [map_sub, map_smul, hv]⟩
  map_add' x y := by
    first
    | apply Subtype.ext
      change x + y - l (x + y) • v = (x - l x • v) + (y - l y • v)
      simp only [map_add, add_smul]
      abel
  map_smul' r x := by
    first
    | apply Subtype.ext
      change r • x - l (r • x) • v = r • (x - l x • v)
      simp only [map_smul, smul_eq_mul, smul_sub, smul_smul]

@[simp] theorem kernelPart_coe (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (x : E) :
    ((kernelPart l v hv x : LinearMap.ker l.toLinearMap) : E) = x - l x • v := rfl

def equiv (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    E ≃ₗ[ℝ] ℝ × LinearMap.ker l.toLinearMap where
  toFun x := (l x, kernelPart l v hv x)
  invFun p := p.1 • v + p.2.val
  left_inv x := by
    first
    | change l x • v + (x - l x • v) = x
      abel
  right_inv p := by
    first
    | apply Prod.ext
      · change l (p.1 • v + p.2.val) = p.1
        simp [map_add, map_smul, hv, p.2.property]
      · apply Subtype.ext
        change p.1 • v + p.2.val - l (p.1 • v + p.2.val) • v = p.2.val
        simp [map_add, map_smul, hv, p.2.property]
  map_add' x y := Prod.ext (map_add l x y) (map_add (kernelPart l v hv) x y)
  map_smul' r x := Prod.ext (map_smul l r x) (map_smul (kernelPart l v hv) r x)

def continuousEquiv [FiniteDimensional ℝ E]
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    E ≃L[ℝ] ℝ × LinearMap.ker l.toLinearMap :=
  (equiv l v hv).toContinuousLinearEquiv

@[simp] theorem continuousEquiv_fst [FiniteDimensional ℝ E]
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (x : E) :
    (continuousEquiv l v hv x).1 = l x := rfl

@[simp] theorem continuousEquiv_snd [FiniteDimensional ℝ E]
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (x : E) :
    (continuousEquiv l v hv x).2 = kernelPart l v hv x := rfl

theorem exists_unit_value (l : E →L[ℝ] ℝ) (hl : l ≠ 0) : ∃ v, l v = 1 := by
  first
  | have hn : ∃ x, l x ≠ 0 := by
      by_contra! h
      apply hl
      ext x
      exact h x
    obtain ⟨x, hx⟩ := hn
    exact ⟨(l x)⁻¹ • x, by simp [map_smul, hx]⟩

theorem finrank_kernel_add_one [FiniteDimensional ℝ E]
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    finrank ℝ (LinearMap.ker l.toLinearMap) + 1 = finrank ℝ E := by
  first
  | have h := (equiv l v hv).finrank_eq
    simpa only [Module.finrank_prod, Module.finrank_self, add_comm] using h.symm

section Measure

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasureSpace E] [BorelSpace E] [MeasureSpace F] [BorelSpace F]
  [IsAddHaarMeasure (volume : Measure E)] [IsAddHaarMeasure (volume : Measure F)]

/-- Expose the product-volume identity before instance search. This wrapper is
useful with Lean's public module interfaces, which otherwise may leave the
`volume` projection opaque during synthesis. -/
instance volume_product_isAddHaarMeasure :
    IsAddHaarMeasure (volume : Measure (E × F)) := by
  first
  | rw [Measure.volume_eq_prod]
    infer_instance

/-- The scalar multiplying target volume to recover source volume. -/
def volumeFactor (T : E ≃L[ℝ] F) : NNReal :=
  addHaarScalarFactor ((volume : Measure E).map T) (volume : Measure F)

theorem volumeFactor_pos (T : E ≃L[ℝ] F) : 0 < volumeFactor T :=
  addHaarScalarFactor_pos_of_isAddHaarMeasure ((volume : Measure E).map T) (volume : Measure F)

theorem realVolume_eq_factor_mul_image (T : E ≃L[ℝ] F) (S : Set E) :
    volume.real S = (volumeFactor T : ℝ) * volume.real (T '' S) := by
  first
  | have hm : ((volume : Measure E).map T) (T '' S) = volume S := by
      change ((volume : Measure E).map T.toHomeomorph) (T.toHomeomorph '' S) = volume S
      rw [T.toHomeomorph.measurableEmbedding.map_apply,
        Set.preimage_image_eq S T.toHomeomorph.injective]
    have heq : (volume : Measure E).map T = volumeFactor T • (volume : Measure F) :=
      isAddLeftInvariant_eq_smul _ _
    have h := congrArg ENNReal.toReal hm.symm
    rw [heq, Measure.coe_nnreal_smul_apply, ENNReal.toReal_mul] at h
    simpa only [ENNReal.coe_toReal, measureReal_def] using h

end Measure
end VolumePolynomials.LinearFrame
end -- closes the original EOF section from source line 22
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/linear_frame.lean -/

/- BEGIN SOURCE: volume_polynomials/finite_facet_family.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Fixed finite facet functionals in an arbitrary finite-dimensional space

The Euclidean halfspace representation is transported through an actual linear
equivalence. The retained data include nonzero functionals, their distinct
positive rays, the exact halfspace formula, and a relative interior witness on
each facet of the unweighted sum.
-/

noncomputable section
open Set Module
open scoped Pointwise RealInnerProductSpace BigOperators

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem image_weighted_sum {ι : Type*} [Fintype ι]
    (L : E →ₗ[ℝ] F) (A : ι → Set E) (t : ι → ℝ) :
    L '' (∑ i, t i • A i) = ∑ i, t i • (L '' A i) := by
  first
  | rw [Set.image_finsetSum]
    apply Finset.sum_congr rfl
    intro i hi
    exact Set.image_smul_comm L (t i) (A i) (fun x => L.map_smul (t i) x)

theorem support_image (L : E →L[ℝ] F) (A : Set E) (l : F →L[ℝ] ℝ) :
    SupportGeometry.support (L '' A) l = SupportGeometry.support A (l.comp L) := by
  first
  | unfold SupportGeometry.support
    rw [Set.image_image]
    rfl

structure FixedFacets {ι : Type*} [Fintype ι] (A : ι → Set E) where
  count : ℕ
  normal : Fin count → E →L[ℝ] ℝ
  normal_ne_zero : ∀ i, normal i ≠ 0
  positive_ray_injective : ∀ i j {c : ℝ}, 0 < c → normal i = c • normal j → i = j
  body_eq : ∀ t : ι → ℝ, (∀ j, 0 < t j) →
    (∑ j, t j • A j) =
      {x | ∀ i, normal i x ≤ ∑ j, t j * SupportGeometry.support (A j) (normal i)}
  strict_face_point : ∀ i, ∃ x : E,
    normal i x = ∑ j, SupportGeometry.support (A j) (normal i) ∧
    ∀ k, k ≠ i → normal k x < ∑ j, SupportGeometry.support (A j) (normal k)

/-- This proof-data object is constructed from the actual finite hulls. Its
halfspace identity is a conclusion, not an assumed geometric interface. -/
theorem exists_fixedFacets [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (A : ι → Set E)
    (hA : ∀ i, IsFiniteHull (A i)) (hne : ∀ i, (A i).Nonempty)
    (hint : (interior (∑ i, A i)).Nonempty) : Nonempty (FixedFacets A) := by
  first
  | classical
    let e : E ≃L[ℝ] Euclidean (finrank ℝ E) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    let B : ι → Set (Euclidean (finrank ℝ E)) := fun i => e '' A i
    have hB : ∀ i, IsFiniteHull (B i) := fun i => (hA i).linear_image e.toLinearMap
    have hneB : ∀ i, (B i).Nonempty := fun i => (hne i).image e
    have hsum : (∑ i, B i) = e '' (∑ i, A i) := by
      rw [Set.image_finsetSum]
    have hintB : (interior (∑ i, B i)).Nonempty := by
      rw [hsum]
      change (interior (e.toHomeomorph '' (∑ i, A i))).Nonempty
      rw [← e.toHomeomorph.image_interior]
      exact hint.image e
    have hsumFinite : IsFiniteHull (∑ i, B i) :=
      IsFiniteHull.sum Finset.univ B (fun i _ => hB i)
    obtain ⟨k, P, hP, he⟩ := hsumFinite.has_irredundant_halfspaces hintB
    let l : Fin k → E →L[ℝ] ℝ := fun i => (innerSL ℝ (P.normal i)).comp e.toContinuousLinearMap
    have hsupport (i : Fin k) (j : ι) :
        SupportGeometry.support (B j) (innerSL ℝ (P.normal i)) =
          SupportGeometry.support (A j) (l i) :=
      support_image e.toContinuousLinearMap (A j) (innerSL ℝ (P.normal i))
    have hheight (i : Fin k) : P.offset i =
        ∑ j, SupportGeometry.support (A j) (l i) := by
      obtain ⟨x, hx, _⟩ := P.exists_strict_face_point_of_essential i (he i)
      have hs : SupportGeometry.support P.body (innerSL ℝ (P.normal i)) = P.offset i :=
        (P.offset_eq_support i ⟨x, hx⟩).symm
      rw [← hs, hP, SupportGeometry.support_sum Finset.univ B
        (fun j _ => (hB j).isCompact) (fun j _ => hneB j)]
      exact Finset.sum_congr rfl (fun j _ => hsupport i j)
    refine ⟨⟨k, l, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi
      have h := congrArg (fun f : E →L[ℝ] ℝ => f (e.symm (P.normal i))) hi
      simpa only [l, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, P.normal_unit,
        one_pow, ContinuousLinearMap.zero_apply, one_ne_zero] using h
    · intro i j c hc hij
      have hn : P.normal i = c • P.normal j := by
        apply ext_inner_right ℝ
        intro y
        have h := congrArg (fun f : E →L[ℝ] ℝ => f (e.symm y)) hij
        simpa only [l, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, innerSL_apply_apply, real_inner_smul_left] using h
      have hc1 : c = 1 := by
        have h := congrArg norm hn
        simpa only [P.normal_unit, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_one]
          using h.symm
      apply P.normal_injective_of_essential he
      simpa only [hc1, one_smul] using hn
    · intro t ht
      have hBt := positive_sum_eq_fixed_halfspaces B hB hneB hintB P hP t ht
      have himage : e '' (∑ i, t i • A i) = ∑ i, t i • B i := by
        have hecoe : (e.toLinearMap : E → Euclidean (finrank ℝ E)) = e := rfl
        simpa only [B, hecoe]
          using image_weighted_sum e.toLinearMap A t
      ext x
      constructor
      · intro hx i
        have hxB : e x ∈ ∑ j, t j • B j := by
          rw [← himage]
          exact mem_image_of_mem e hx
        rw [hBt] at hxB
        simpa only [hsupport, l, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
          using hxB i
      · intro hx
        have hxB : e x ∈ ∑ j, t j • B j := by
          rw [hBt]
          intro i
          simpa only [hsupport, l, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
            using hx i
        rw [← himage] at hxB
        obtain ⟨y, hy, hyx⟩ := hxB
        exact e.injective hyx ▸ hy
    · intro i
      obtain ⟨x, hx, hstrict⟩ := P.exists_strict_face_point_of_essential i (he i)
      refine ⟨e.symm x, ?_, fun j hji => ?_⟩
      · simpa only [l, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, innerSL_apply_apply, hheight] using hx.2
      · simpa only [l, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, innerSL_apply_apply, hheight] using hstrict j hji

end VolumePolynomials.PolytopeGeometry
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/finite_facet_family.lean -/

/- BEGIN SOURCE: volume_polynomials/planar_extrusion.lean -/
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
/- END SOURCE: volume_polynomials/planar_extrusion.lean -/

/- BEGIN SOURCE: volume_polynomials/extrusion_transport.lean -/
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
/- END SOURCE: volume_polynomials/extrusion_transport.lean -/

/- BEGIN SOURCE: volume_polynomials/pyramid_volume.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Pyramid volume from scaled product fibers

The pyramid is the actual image of a compact base and a closed parameter
interval. Tonelli's theorem and Haar scaling give its volume, including bases
of lower dimension. There is no simplex decomposition or polytope volume axiom.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Module
open scoped Pointwise ENNReal

namespace VolumePolynomials.PyramidVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial segments from the origin to a set. -/
def radialHull (A : Set E) : Set E :=
  (fun p : ℝ × E => p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ A)

theorem radialHull_compact {A : Set E} (hA : IsCompact A) : IsCompact (radialHull A) :=
  (isCompact_Icc.prod hA).image (by fun_prop)

theorem image_radialHull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) (A : Set E) :
    L '' radialHull A = radialHull (L '' A) := by
  first
  | ext y
    constructor
    · rintro ⟨z, ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩, rfl⟩
      exact ⟨(r, L x), ⟨hr, ⟨x, hx, rfl⟩⟩, (map_smul L r x).symm⟩
    · rintro ⟨⟨r, z⟩, ⟨hr, ⟨x, hx, rfl⟩⟩, rfl⟩
      exact ⟨r • x, ⟨(r, x), ⟨hr, hx⟩, rfl⟩, map_smul L r x⟩

/-- Unit-height pyramid with its base in the first-coordinate-one hyperplane. -/
def unitPyramid (A : Set E) : Set (ℝ × E) :=
  (fun p : ℝ × E => (p.1, p.1 • p.2)) '' (Icc (0 : ℝ) 1 ×ˢ A)

theorem unitPyramid_compact {A : Set E} (hA : IsCompact A) :
    IsCompact (unitPyramid A) :=
  (isCompact_Icc.prod hA).image (by fun_prop)

theorem unitPyramid_fiber (A : Set E) (s : ℝ) :
    Prod.mk s ⁻¹' unitPyramid A = if s ∈ Icc (0 : ℝ) 1 then s • A else ∅ := by
  first
  | classical
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [if_pos hs]
      ext y
      constructor
      · rintro ⟨⟨r, x⟩, ⟨hr, hx⟩, heq⟩
        have hrs : r = s := congrArg Prod.fst heq
        subst r
        exact ⟨x, hx, congrArg Prod.snd heq⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(s, x), ⟨hs, hx⟩, rfl⟩
    · rw [if_neg hs]
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨⟨r, x⟩, ⟨hr, hx⟩, heq⟩
      have hrs : r = s := congrArg Prod.fst heq
      exact hs (hrs ▸ hr)

/-- The sole scalar integral in the pyramid formula. -/
theorem lintegral_unit_pow (d : ℕ) :
    (∫⁻ s : ℝ in Icc 0 1, ENNReal.ofReal (s ^ d)) =
      ENNReal.ofReal (((d + 1 : ℕ) : ℝ)⁻¹) := by
  first
  | have hi : IntegrableOn (fun s : ℝ => s ^ d) (Icc (0 : ℝ) 1) :=
      (continuous_id.pow d).integrableOn_Icc
    have hn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun s : ℝ => s ^ d) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact pow_nonneg hs.1 d
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp

section Measure

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

theorem unitPyramid_fiber_measure (A : Set E) (s : ℝ) :
    volume (Prod.mk s ⁻¹' unitPyramid A) =
      (Icc (0 : ℝ) 1).indicator
        (fun r => ENNReal.ofReal (r ^ finrank ℝ E) * volume A) s := by
  first
  | classical
    rw [unitPyramid_fiber]
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [if_pos hs, Set.indicator_of_mem hs,
        Measure.addHaar_smul_of_nonneg volume hs.1]
    · simp only [if_neg hs, measure_empty, Set.indicator_of_notMem hs]

/-- Actual product volume of a unit-height pyramid over any compact base. -/
theorem volume_unitPyramid {A : Set E} (hA : IsCompact A) :
    volume (unitPyramid A) =
      ENNReal.ofReal (((finrank ℝ E + 1 : ℕ) : ℝ)⁻¹) * volume A := by
  first
  | calc
      volume (unitPyramid A) = ∫⁻ s : ℝ, volume (Prod.mk s ⁻¹' unitPyramid A) :=
        Measure.prod_apply (unitPyramid_compact hA).measurableSet
      _ = ∫⁻ s : ℝ, (Icc (0 : ℝ) 1).indicator
          (fun r => ENNReal.ofReal (r ^ finrank ℝ E) * volume A) s :=
        lintegral_congr (unitPyramid_fiber_measure A)
      _ = ∫⁻ s : ℝ in Icc 0 1, ENNReal.ofReal (s ^ finrank ℝ E) * volume A :=
        lintegral_indicator measurableSet_Icc _
      _ = (∫⁻ s : ℝ in Icc 0 1, ENNReal.ofReal (s ^ finrank ℝ E)) * volume A :=
        lintegral_mul_const _ (by fun_prop)
      _ = ENNReal.ofReal (((finrank ℝ E + 1 : ℕ) : ℝ)⁻¹) * volume A := by
        rw [lintegral_unit_pow]

theorem realVolume_unitPyramid {A : Set E} (hA : IsCompact A) :
    volume.real (unitPyramid A) =
      (((finrank ℝ E + 1 : ℕ) : ℝ)⁻¹) * volume.real A := by
  first
  | simp only [measureReal_def, volume_unitPyramid hA, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- Scaling only the first coordinate, with no change to the base coordinates. -/
def axisMap (h : ℝ) : (ℝ × E) →ₗ[ℝ] ℝ × E :=
  (h • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap (LinearMap.id : E →ₗ[ℝ] E)

@[simp] theorem axisMap_apply (h : ℝ) (p : ℝ × E) :
    axisMap h p = (h * p.1, p.2) := rfl

theorem axisMap_det (h : ℝ) : LinearMap.det (axisMap (E := E) h) = h := by
  first
  | simp [axisMap, LinearMap.det_prodMap]

def pyramid (h : ℝ) (A : Set E) : Set (ℝ × E) := axisMap h '' unitPyramid A

theorem pyramid_eq_parametric (h : ℝ) (A : Set E) :
    pyramid h A =
      (fun p : ℝ × E => (h * p.1, p.1 • p.2)) '' (Icc (0 : ℝ) 1 ×ˢ A) := by
  first
  | rw [pyramid, unitPyramid, Set.image_image]
    rfl

theorem radialHull_singleton_prod (h : ℝ) (A : Set E) :
    radialHull ({h} ×ˢ A) = pyramid h A := by
  first
  | rw [pyramid_eq_parametric]
    ext y
    constructor
    · rintro ⟨⟨r, ⟨s, x⟩⟩, ⟨hr, hs, hx⟩, rfl⟩
      change s = h at hs
      subst s
      exact ⟨(r, x), ⟨hr, hx⟩, Prod.ext (mul_comm h r) rfl⟩
    · rintro ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
      exact ⟨(r, (h, x)), ⟨hr, rfl, hx⟩, Prod.ext (mul_comm r h) rfl⟩

theorem pyramid_compact {A : Set E} (hA : IsCompact A) (h : ℝ) :
    IsCompact (pyramid h A) :=
  (unitPyramid_compact hA).image (axisMap (E := E) h).continuous_of_finiteDimensional

/-- The height may be positive, negative, or zero. -/
theorem realVolume_pyramid {A : Set E} (hA : IsCompact A) (h : ℝ) :
    volume.real (pyramid h A) =
      (|h| / ((finrank ℝ E + 1 : ℕ) : ℝ)) * volume.real A := by
  first
  | change (volume (axisMap (E := E) h '' unitPyramid A)).toReal = _
    rw [Measure.addHaar_image_linearMap volume (axisMap (E := E) h), axisMap_det,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg h)]
    change |h| * volume.real (unitPyramid A) = _
    rw [realVolume_unitPyramid hA]
    ring

theorem realVolume_pyramid_nonneg {A : Set E} (hA : IsCompact A) {h : ℝ} (hh : 0 ≤ h) :
    volume.real (pyramid h A) =
      (h / ((finrank ℝ E + 1 : ℕ) : ℝ)) * volume.real A := by
  first
  | simpa only [abs_of_nonneg hh] using realVolume_pyramid hA h

/-- A pyramid over an arbitrary compact subset of a coordinate hyperplane,
transported through an actual volume-preserving linear frame. -/
theorem realVolume_radialHull_of_frame
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasureSpace F] [BorelSpace F]
    (T : F ≃L[ℝ] ℝ × E) (hT : MeasurePreserving T volume volume)
    {C : Set F} (hC : IsCompact C) {h : ℝ}
    (hplane : ∀ x ∈ C, (T x).1 = h) :
    volume.real (radialHull C) =
      (|h| / ((finrank ℝ E + 1 : ℕ) : ℝ)) * volume.real (Prod.snd '' (T '' C)) := by
  first
  | have himage : T '' C = {h} ×ˢ (Prod.snd '' (T '' C)) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hplane x hx, ⟨T x, ⟨x, hx, rfl⟩, rfl⟩⟩
      · rintro ⟨hp, ⟨q, ⟨x, hx, rfl⟩, hq⟩⟩
        change p.1 = h at hp
        refine ⟨x, hx, Prod.ext ?_ hq⟩
        exact (hplane x hx).trans hp.symm
    calc
      volume.real (radialHull C) = volume.real (T '' radialHull C) :=
        (ProductExtrusion.realVolume_image_of_measurePreserving T hT _).symm
      _ = volume.real (radialHull (T '' C)) := by
        exact congrArg volume.real (image_radialHull T.toLinearMap C)
      _ = volume.real (pyramid h (Prod.snd '' (T '' C))) := by
        exact congrArg volume.real ((congrArg radialHull himage).trans
          (radialHull_singleton_prod h (Prod.snd '' (T '' C))))
      _ = _ := realVolume_pyramid ((hC.image T.continuous).image continuous_snd) h

/-- The same formula for an arbitrary continuous linear frame. Its fixed
positive Haar scalar is explicit, so no measure-preservation hypothesis is
needed. -/
theorem realVolume_radialHull_of_equiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [IsAddHaarMeasure (volume : Measure F)]
    (T : F ≃L[ℝ] ℝ × E) {C : Set F} (hC : IsCompact C) {h : ℝ}
    (hplane : ∀ x ∈ C, (T x).1 = h) :
    volume.real (radialHull C) =
      ((LinearFrame.volumeFactor T : ℝ) * |h| / ((finrank ℝ E + 1 : ℕ) : ℝ)) *
        volume.real (Prod.snd '' (T '' C)) := by
  first
  | have himage : T '' C = {h} ×ˢ (Prod.snd '' (T '' C)) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hplane x hx, ⟨T x, ⟨x, hx, rfl⟩, rfl⟩⟩
      · rintro ⟨hp, ⟨q, ⟨x, hx, rfl⟩, hq⟩⟩
        change p.1 = h at hp
        refine ⟨x, hx, Prod.ext ?_ hq⟩
        exact (hplane x hx).trans hp.symm
    rw [LinearFrame.realVolume_eq_factor_mul_image T]
    have himageRadial : T '' radialHull C = radialHull (T '' C) :=
      image_radialHull T.toLinearMap C
    rw [himageRadial]
    have hrad := (congrArg radialHull himage).trans
      (radialHull_singleton_prod h (Prod.snd '' (T '' C)))
    rw [hrad, realVolume_pyramid ((hC.image T.continuous).image continuous_snd) h]
    ring

theorem frame_pyramid_constant_pos
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [IsAddHaarMeasure (volume : Measure F)] (T : F ≃L[ℝ] ℝ × E) :
    0 < (LinearFrame.volumeFactor T : ℝ) / ((finrank ℝ E + 1 : ℕ) : ℝ) := by
  first
  | apply div_pos
    · exact_mod_cast LinearFrame.volumeFactor_pos T
    · positivity

end Measure
end VolumePolynomials.PyramidVolume
end -- closes the original EOF section from source line 24
end -- closes the original EOF section from source line 13
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/pyramid_volume.lean -/

/- BEGIN SOURCE: volume_polynomials/halfspace_pyramids.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Volume decomposition of a bounded finite halfspace intersection

Inequalities are normalized to `lᵢ x ≤ 1`, so the origin is strictly feasible.
Every nonzero point lies on a radial segment to an active face. Distinct radial
pyramids overlap only in the kernel of a nonzero linear functional, hence in a
Lebesgue-null set. This proves the full facet-pyramid volume identity from set
geometry and measure additivity; no triangulation or divergence theorem is used.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped Pointwise BigOperators

namespace VolumePolynomials.HalfspacePyramids

open PyramidVolume

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def body (l : ι → E →L[ℝ] ℝ) : Set E := {x | ∀ i, l i x ≤ 1}

def face (l : ι → E →L[ℝ] ℝ) (i : ι) : Set E :=
  {x | x ∈ body l ∧ l i x = 1}

theorem zero_mem_body (l : ι → E →L[ℝ] ℝ) : (0 : E) ∈ body l := by
  first
  | intro i
    simp

theorem face_compact (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l)) (i : ι) :
    IsCompact (face l i) :=
  hC.inter_right (isClosed_eq (l i).continuous continuous_const)

theorem radialHull_face_subset (l : ι → E →L[ℝ] ℝ) (i : ι) :
    radialHull (face l i) ⊆ body l := by
  first
  | rintro x ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ j
    change l j (r • y) ≤ 1
    rw [map_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hy.1 j) hr.1).trans (by simpa using hr.2)

/-- Boundedness excludes a nonzero direction on which all defining functionals
are nonpositive, since its entire positive ray would remain in the body. -/
theorem exists_positive_normal (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l))
    {x : E} (hx : x ≠ 0) : ∃ i, 0 < l i x := by
  first
  | by_contra! h
    obtain ⟨R, hR, hbound⟩ := hC.isBounded.exists_pos_norm_le
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let c : ℝ := (R + 1) / ‖x‖
    have hc : 0 < c := div_pos (by linarith) hn
    have hcx : c • x ∈ body l := by
      intro i
      rw [map_smul, smul_eq_mul]
      exact (mul_nonpos_of_nonneg_of_nonpos hc.le (h i)).trans zero_le_one
    have hb := hbound (c • x) hcx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hb
    dsimp only [c] at hb
    rw [div_mul_cancel₀ _ hn.ne'] at hb
    linarith

/-- The maximum active value provides an exact radial representation. -/
theorem mem_radialHull_face_of_ne_zero
    (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l))
    {x : E} (hx : x ∈ body l) (hx0 : x ≠ 0) :
    ∃ i, x ∈ radialHull (face l i) := by
  first
  | classical
    obtain ⟨j, hj⟩ := exists_positive_normal l hC hx0
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => l i x)
      ⟨j, Finset.mem_univ j⟩
    have hm : 0 < l i x := hj.trans_le (hmax j (Finset.mem_univ j))
    let y : E := (l i x)⁻¹ • x
    have hy : y ∈ face l i := by
      constructor
      · intro k
        change l k ((l i x)⁻¹ • x) ≤ 1
        rw [map_smul, smul_eq_mul]
        have h := mul_le_mul_of_nonneg_left (hmax k (Finset.mem_univ k))
          (inv_nonneg.mpr hm.le)
        simpa only [inv_mul_cancel₀ hm.ne'] using h
      · change l i ((l i x)⁻¹ • x) = 1
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hm.ne']
    refine ⟨i, (l i x, y), ⟨⟨hm.le, hx i⟩, hy⟩, ?_⟩
    simp only [y, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]

theorem body_subset_radialHull_union_zero
    (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l)) :
    body l ⊆ (⋃ i, radialHull (face l i)) ∪ {0} := by
  first
  | intro x hx
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · obtain ⟨i, hi⟩ := mem_radialHull_face_of_ne_zero l hC hx hx0
      exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)

/-- On the intersection of two radial pyramids the normalized facet functionals
agree. This statement also includes the common apex. -/
theorem radialHull_inter_subset_ker (l : ι → E →L[ℝ] ℝ) (i j : ι) :
    radialHull (face l i) ∩ radialHull (face l j) ⊆
      LinearMap.ker ((l i - l j).toLinearMap) := by
  first
  | rintro x ⟨⟨⟨r, a⟩, ⟨hr, ha⟩, hax⟩, ⟨⟨s, b⟩, ⟨hs, hb⟩, hbx⟩⟩
    have hi : l i x = r := by
      rw [← hax, map_smul, smul_eq_mul, ha.2, mul_one]
    have hj : l j x = s := by
      rw [← hbx, map_smul, smul_eq_mul, hb.2, mul_one]
    have hij : l i x ≤ s := by
      rw [← hbx, map_smul, smul_eq_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb.1 i) hs.1
    have hji : l j x ≤ r := by
      rw [← hax, map_smul, smul_eq_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha.1 j) hr.1
    change l i x - l j x = 0
    linarith

section Measure

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

theorem radialHull_faces_aedisjoint
    (l : ι → E →L[ℝ] ℝ) (hl : Function.Injective l) :
    Pairwise (fun i j => AEDisjoint volume (radialHull (face l i)) (radialHull (face l j))) := by
  first
  | intro i j hij
    change volume (radialHull (face l i) ∩ radialHull (face l j)) = 0
    have hk : LinearMap.ker ((l i - l j).toLinearMap) ≠ ⊤ := by
      intro htop
      apply hij
      apply hl
      ext x
      have hx : x ∈ LinearMap.ker ((l i - l j).toLinearMap) := by
        rw [htop]
        exact Submodule.mem_top
      change l i x - l j x = 0 at hx
      exact sub_eq_zero.mp hx
    exact measure_mono_null (radialHull_inter_subset_ker l i j)
      (Measure.addHaar_submodule volume _ hk)

theorem volume_body_eq_radialHull_union
    (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l)) :
    volume (body l) = volume (⋃ i, radialHull (face l i)) := by
  first
  | apply le_antisymm
    · calc
        volume (body l) ≤ volume ((⋃ i, radialHull (face l i)) ∪ {0}) :=
          measure_mono (body_subset_radialHull_union_zero l hC)
        _ ≤ volume (⋃ i, radialHull (face l i)) + volume ({0} : Set E) := measure_union_le _ _
        _ = volume (⋃ i, radialHull (face l i)) := by simp
    · apply measure_mono
      exact iUnion_subset (radialHull_face_subset l)

/-- The full finite pyramid decomposition of actual Lebesgue volume. Redundant
inequalities are allowed; their pyramids automatically have zero volume when
their faces have smaller dimension. -/
theorem realVolume_body_eq_sum_radialHull
    (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l)) (hl : Function.Injective l) :
    volume.real (body l) = ∑ i, volume.real (radialHull (face l i)) := by
  first
  | have hmeasure : volume.real (body l) = volume.real (⋃ i, radialHull (face l i)) :=
      congrArg ENNReal.toReal (volume_body_eq_radialHull_union l hC)
    rw [hmeasure]
    classical
    simpa using measureReal_biUnion_finset₀ (μ := volume) (s := Finset.univ)
      (f := fun i => radialHull (face l i))
      (fun i _ j _ hij => radialHull_faces_aedisjoint l hl hij)
      (fun i _ => (radialHull_compact (face_compact l hC i)).measurableSet.nullMeasurableSet)
      (fun i _ => (radialHull_compact (face_compact l hC i)).measure_ne_top)

end Measure
end VolumePolynomials.HalfspacePyramids
end -- closes the original EOF section from source line 20
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/halfspace_pyramids.lean -/

/- BEGIN SOURCE: volume_polynomials/centered_facet_family.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Centered finite facet families and their genuine lower-dimensional bodies

The height coefficients are supports of the original summands. Containing the
origin makes each one nonnegative; interior of the total makes every positive
weighted height positive. The lower-dimensional bodies are actual projected
exposed faces in the kernels of the facet functionals.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem support_nonneg_of_zero_mem {A : Set E} (hA : IsCompact A)
    (h0 : (0 : E) ∈ A) (l : E →L[ℝ] ℝ) :
    0 ≤ SupportGeometry.support A l := by
  first
  | simpa only [map_zero] using SupportGeometry.le_support hA l h0

theorem support_pos_of_zero_mem_interior {A : Set E} (hA : IsCompact A)
    (h0 : (0 : E) ∈ interior A) (l : E →L[ℝ] ℝ) (hl : l ≠ 0) :
    0 < SupportGeometry.support A l := by
  first
  | obtain ⟨v, hv⟩ := LinearFrame.exists_unit_value l hl
    have hv0 : v ≠ 0 := by intro h; simpa [h] using hv
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let t : ℝ := ε / (2 * ‖v‖)
    have ht : 0 < t := div_pos hε (mul_pos (by norm_num) hn)
    have htv : t • v ∈ A := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have heq : t * ‖v‖ = ε / 2 := by dsimp [t]; field_simp
      rw [heq]
      linarith
    have h := SupportGeometry.le_support hA l htv
    simp only [map_smul, smul_eq_mul, hv, mul_one] at h
    exact ht.trans_le h

theorem exposed_eq_support_level {A : Set E} (hA : IsCompact A) (hne : A.Nonempty)
    (l : E →L[ℝ] ℝ) :
    l.toExposed A = {x | x ∈ A ∧ l x = SupportGeometry.support A l} := by
  first
  | ext x
    constructor
    · intro hx
      exact ⟨hx.1, le_antisymm (SupportGeometry.le_support hA l hx.1)
        (SupportGeometry.support_le hne l hx.2)⟩
    · rintro ⟨hx, heq⟩
      refine ⟨hx, ?_⟩
      intro y hy
      rw [heq]
      exact SupportGeometry.le_support hA l hy

namespace FixedFacets

variable {ι : Type*} [Fintype ι] {A : ι → Set E} (D : FixedFacets A)

def heightCoefficient (i : Fin D.count) (j : ι) : ℝ :=
  SupportGeometry.support (A j) (D.normal i)

def height (t : ι → ℝ) (i : Fin D.count) : ℝ :=
  ∑ j, t j * D.heightCoefficient i j

theorem heightCoefficient_nonneg (hA : ∀ j, IsCompact (A j))
    (h0 : ∀ j, (0 : E) ∈ A j) (i : Fin D.count) (j : ι) :
    0 ≤ D.heightCoefficient i j :=
  support_nonneg_of_zero_mem (hA j) (h0 j) (D.normal i)

theorem height_eq_support (hA : ∀ j, IsCompact (A j))
    (hne : ∀ j, (A j).Nonempty) (t : ι → ℝ) (ht : ∀ j, 0 < t j) (i : Fin D.count) :
    D.height t i = SupportGeometry.support (∑ j, t j • A j) (D.normal i) :=
  (support_positive_sum A hA hne t ht (D.normal i)).symm

theorem height_one_pos (hA : ∀ j, IsCompact (A j))
    (h0 : ∀ j, (0 : E) ∈ A j) (hint : (0 : E) ∈ interior (∑ j, A j))
    (i : Fin D.count) : 0 < ∑ j, D.heightCoefficient i j := by
  first
  | have hcompact : IsCompact (∑ j, A j) :=
      Finset.sum_induction A IsCompact (fun _ _ ha hb => ha.add hb)
        isCompact_singleton (fun j _ => hA j)
    have h := support_pos_of_zero_mem_interior hcompact hint (D.normal i) (D.normal_ne_zero i)
    rw [SupportGeometry.support_sum Finset.univ A (fun j _ => hA j)
      (fun j _ => ⟨0, h0 j⟩)] at h
    exact h

theorem height_pos (hA : ∀ j, IsCompact (A j))
    (h0 : ∀ j, (0 : E) ∈ A j) (hint : (0 : E) ∈ interior (∑ j, A j))
    (t : ι → ℝ) (ht : ∀ j, 0 < t j) (i : Fin D.count) : 0 < D.height t i := by
  first
  | have hn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ D.heightCoefficient i j :=
      fun j _ => D.heightCoefficient_nonneg hA h0 i j
    obtain ⟨j, hj, hjpos⟩ := (Finset.sum_pos_iff_of_nonneg hn).mp (D.height_one_pos hA h0 hint i)
    apply (Finset.sum_pos_iff_of_nonneg (fun j _ =>
      mul_nonneg (ht j).le (D.heightCoefficient_nonneg hA h0 i j))).mpr
    exact ⟨j, hj, mul_pos (ht j) hjpos⟩

def normalized (t : ι → ℝ) (i : Fin D.count) : E →L[ℝ] ℝ :=
  (D.height t i)⁻¹ • D.normal i

theorem normalized_le_one_iff (t : ι → ℝ) (i : Fin D.count)
    (hi : 0 < D.height t i) (x : E) :
    D.normalized t i x ≤ 1 ↔ D.normal i x ≤ D.height t i := by
  first
  | change (D.height t i)⁻¹ * D.normal i x ≤ 1 ↔ _
    rw [mul_comm, ← div_eq_mul_inv, div_le_one hi]

theorem normalized_eq_one_iff (t : ι → ℝ) (i : Fin D.count)
    (hi : 0 < D.height t i) (x : E) :
    D.normalized t i x = 1 ↔ D.normal i x = D.height t i := by
  first
  | change (D.height t i)⁻¹ * D.normal i x = 1 ↔ _
    rw [mul_comm, ← div_eq_mul_inv, div_eq_one_iff_eq hi.ne']

theorem normalized_body (t : ι → ℝ) (ht : ∀ j, 0 < t j)
    (hheight : ∀ i, 0 < D.height t i) :
    HalfspacePyramids.body (D.normalized t) = ∑ j, t j • A j := by
  first
  | rw [D.body_eq t ht]
    ext x
    change (∀ i, D.normalized t i x ≤ 1) ↔ _
    simp_rw [D.normalized_le_one_iff t _ (hheight _) x]
    rfl

theorem normalized_injective (t : ι → ℝ) (hheight : ∀ i, 0 < D.height t i) :
    Function.Injective (D.normalized t) := by
  first
  | intro i j hij
    apply D.positive_ray_injective i j (div_pos (hheight i) (hheight j))
    have h := congrArg (fun L : E →L[ℝ] ℝ => D.height t i • L) hij
    simpa only [normalized, smul_smul, mul_inv_cancel₀ (hheight i).ne', one_smul,
      ← div_eq_mul_inv] using h

theorem normalized_face (hA : ∀ j, IsCompact (A j))
    (hne : ∀ j, (A j).Nonempty) (t : ι → ℝ) (ht : ∀ j, 0 < t j)
    (hheight : ∀ i, 0 < D.height t i) (i : Fin D.count) :
    HalfspacePyramids.face (D.normalized t) i =
      (D.normal i).toExposed (∑ j, t j • A j) := by
  first
  | have hc : IsCompact (∑ j, t j • A j) :=
      Finset.sum_induction _ IsCompact (fun _ _ ha hb => ha.add hb)
        isCompact_singleton (fun j _ => (hA j).image (continuous_const.smul continuous_id))
    have hn : (∑ j, t j • A j).Nonempty :=
      PolytopeFaces.nonempty_sum Finset.univ _ (fun j _ => (hne j).image (fun x => t j • x))
    rw [exposed_eq_support_level hc hn, ← D.height_eq_support hA hne t ht i]
    ext x
    change (x ∈ HalfspacePyramids.body (D.normalized t) ∧ D.normalized t i x = 1) ↔ _
    rw [D.normalized_body t ht hheight, D.normalized_eq_one_iff t i (hheight i) x]
    rfl

end FixedFacets

section KernelBody

variable [FiniteDimensional ℝ E]

def kernelBody (K : ConvexBody E) (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    ConvexBody (LinearMap.ker l.toLinearMap) where
  carrier := LinearFrame.kernelPart l v hv '' l.toExposed (K : Set E)
  convex' := (ContinuousLinearMap.toExposed.isExposed.convex K.convex).linear_image
    (LinearFrame.kernelPart l v hv)
  isCompact' := (ContinuousLinearMap.toExposed.isExposed.isCompact K.isCompact).image
    (LinearFrame.kernelPart l v hv).continuous_of_finiteDimensional
  nonempty' := (PolytopeFaces.exposed_nonempty l K.isCompact K.nonempty).image _

theorem kernelBody_isFiniteHull (K : ConvexBody E) (hK : IsFiniteHull (K : Set E))
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    IsFiniteHull (kernelBody K l v hv : Set (LinearMap.ker l.toLinearMap)) :=
  (hK.exposed l).linear_image (LinearFrame.kernelPart l v hv)

theorem image_exposed_positive_sum {ι : Type*} [Fintype ι]
    (K : ι → ConvexBody E) (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (t : ι → ℝ) (ht : ∀ j, 0 < t j) :
    Prod.snd '' (LinearFrame.continuousEquiv l v hv ''
      l.toExposed (∑ j, t j • (K j : Set E))) =
        (↑(∑ j, t j • kernelBody (K j) l v hv) : Set (LinearMap.ker l.toLinearMap)) := by
  first
  | rw [Set.image_image]
    change LinearFrame.kernelPart l v hv '' l.toExposed (∑ j, t j • (K j : Set E)) = _
    rw [PolytopeFaces.exposed_weighted_sum l Finset.univ _ t (fun j _ => ht j),
      image_weighted_sum, coe_sum_body]
    apply Finset.sum_congr rfl
    intro j hj
    rfl

end KernelBody
end VolumePolynomials.PolytopeGeometry
end -- closes the original EOF section from source line 20
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/centered_facet_family.lean -/

/- BEGIN SOURCE: volume_polynomials/polytope_volume_decomposition.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Facet-volume decomposition of positive sums of finite convex hulls

Every entry of the decomposition is built from the given bodies: a nonzero
facet functional, its kernel, a genuine additive Haar measure on that kernel,
and the projected exposed faces of the summands. The volume identity follows
from the exact halfspace representation, disjoint radial pyramids, and Fubini.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

def kernelMeasure (l : E →L[ℝ] ℝ) : Measure (LinearMap.ker l.toLinearMap) :=
  Measure.addHaar

instance kernelMeasure_isAddHaarMeasure (l : E →L[ℝ] ℝ) :
    IsAddHaarMeasure (kernelMeasure l) := by
  first
  | unfold kernelMeasure
    infer_instance

def facetConstant (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) : ℝ :=
  letI : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
  letI : IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
    kernelMeasure_isAddHaarMeasure l
  (LinearFrame.volumeFactor (LinearFrame.continuousEquiv l v hv) : ℝ) /
    ((finrank ℝ (LinearMap.ker l.toLinearMap) + 1 : ℕ) : ℝ)

theorem facetConstant_pos (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    0 < facetConstant l v hv := by
  first
  | letI : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
    letI : IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
      kernelMeasure_isAddHaarMeasure l
    exact PyramidVolume.frame_pyramid_constant_pos (LinearFrame.continuousEquiv l v hv)

theorem realVolume_radialHull_exposed_sum {ι : Type*} [Fintype ι]
    (K : ι → ConvexBody E) (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (t : ι → ℝ) (ht : ∀ j, 0 < t j)
    (hh : 0 ≤ SupportGeometry.support (∑ j, t j • (K j : Set E)) l) :
    volume.real (PyramidVolume.radialHull (l.toExposed (∑ j, t j • (K j : Set E)))) =
      facetConstant l v hv * SupportGeometry.support (∑ j, t j • (K j : Set E)) l *
        (kernelMeasure l).real
          (↑(∑ j, t j • kernelBody (K j) l v hv) : Set (LinearMap.ker l.toLinearMap)) := by
  first
  | letI : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
    letI : IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
      kernelMeasure_isAddHaarMeasure l
    have hc : IsCompact (∑ j, t j • (K j : Set E)) := by
      simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).isCompact
    have hn : (∑ j, t j • (K j : Set E)).Nonempty := by
      simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).nonempty
    have he : IsExposed ℝ (∑ j, t j • (K j : Set E))
        (l.toExposed (∑ j, t j • (K j : Set E))) := ContinuousLinearMap.toExposed.isExposed
    have hplane : ∀ x ∈ l.toExposed (∑ j, t j • (K j : Set E)),
        (LinearFrame.continuousEquiv l v hv x).1 =
          SupportGeometry.support (∑ j, t j • (K j : Set E)) l := by
      intro x hx
      rw [exposed_eq_support_level hc hn l] at hx
      exact hx.2
    have h := PyramidVolume.realVolume_radialHull_of_equiv
      (LinearFrame.continuousEquiv l v hv) (he.isCompact hc) hplane
    rw [image_exposed_positive_sum K l v hv t ht, abs_of_nonneg hh] at h
    rw [h]
    change ((_ : ℝ) * _ / _) * (kernelMeasure l).real _ = (_ / _) * _ * _
    ring

theorem FixedFacets.volume_decomposition [Nontrivial E]
    {ι : Type*} [Fintype ι] (K : ι → ConvexBody E)
    (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j)
    (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1)
    (t : ι → ℝ) (ht : ∀ j, 0 < t j) :
    volume.real (↑(∑ j, t j • K j) : Set E) =
      ∑ i, facetConstant (D.normal i) (v i) (hv i) * D.height t i *
        (kernelMeasure (D.normal i)).real
          (↑(∑ j, t j • kernelBody (K j) (D.normal i) (v i) (hv i)) :
            Set (LinearMap.ker (D.normal i).toLinearMap)) := by
  first
  | have hheight : ∀ i, 0 < D.height t i :=
      D.height_pos (fun j => (K j).isCompact) h0 hint t ht
    have hbody := D.normalized_body t ht hheight
    have hc : IsCompact (HalfspacePyramids.body (D.normalized t)) := by
      rw [hbody]
      simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).isCompact
    rw [coe_sum_body]
    change volume.real (∑ j, t j • (K j : Set E)) = _
    rw [← hbody, HalfspacePyramids.realVolume_body_eq_sum_radialHull
      (D.normalized t) hc (D.normalized_injective t hheight)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [D.normalized_face (fun j => (K j).isCompact) (fun j => (K j).nonempty)
      t ht hheight i]
    have hh : 0 ≤ SupportGeometry.support (∑ j, t j • (K j : Set E)) (D.normal i) := by
      rw [← D.height_eq_support (fun j => (K j).isCompact) (fun j => (K j).nonempty) t ht i]
      exact (hheight i).le
    rw [realVolume_radialHull_exposed_sum K (D.normal i) (v i) (hv i) t ht hh,
      ← D.height_eq_support (fun j => (K j).isCompact) (fun j => (K j).nonempty) t ht i]

/-- The complete geometric data needed by induction on dimension. In
particular, the lower-dimensional bodies and their Haar measures are part of
the constructed data, and the identity concerns actual set volume. -/
structure CenteredDecomposition {n : ℕ} (K : Fin n → ConvexBody E) where
  count : ℕ
  kernel : Fin count → Submodule ℝ E
  lowerBody : ∀ i, Fin n → ConvexBody (kernel i)
  lowerMeasure : ∀ i, Measure (kernel i)
  lowerMeasure_haar : ∀ i, IsAddHaarMeasure (lowerMeasure i)
  lowerBody_finite : ∀ i j, IsFiniteHull (lowerBody i j : Set (kernel i))
  lower_finrank : ∀ i, finrank ℝ (kernel i) + 1 = finrank ℝ E
  constant : Fin count → ℝ
  constant_pos : ∀ i, 0 < constant i
  height : Fin count → Fin n → ℝ
  height_nonneg : ∀ i j, 0 ≤ height i j
  volume_identity : ∀ t : Fin n → ℝ, (∀ j, 0 < t j) →
    volume.real (↑(∑ j, t j • K j) : Set E) =
      ∑ i, constant i * (∑ j, t j * height i j) *
        (lowerMeasure i).real (↑(∑ j, t j • lowerBody i j) : Set (kernel i))

/-- Every centered full-dimensional finite-hull tuple has the exact inductive
volume decomposition, with no simplicity or general-position assumption. -/
theorem exists_centeredDecomposition [Nontrivial E] {n : ℕ}
    (K : Fin n → ConvexBody E) (hK : ∀ j, IsFiniteHull (K j : Set E))
    (h0 : ∀ j, (0 : E) ∈ K j)
    (hint : (0 : E) ∈ interior (∑ j, (K j : Set E))) :
    Nonempty (CenteredDecomposition K) := by
  first
  | classical
    obtain ⟨D⟩ := exists_fixedFacets (fun j => (K j : Set E)) hK
      (fun j => (K j).nonempty) ⟨0, hint⟩
    choose v hv using fun i => LinearFrame.exists_unit_value (D.normal i) (D.normal_ne_zero i)
    refine ⟨{
      count := D.count
      kernel := fun i => LinearMap.ker (D.normal i).toLinearMap
      lowerBody := fun i j => kernelBody (K j) (D.normal i) (v i) (hv i)
      lowerMeasure := fun i => kernelMeasure (D.normal i)
      lowerMeasure_haar := fun i => inferInstance
      lowerBody_finite := fun i j => kernelBody_isFiniteHull (K j) (hK j) _ _ _
      lower_finrank := fun i => LinearFrame.finrank_kernel_add_one (D.normal i) (v i) (hv i)
      constant := fun i => facetConstant (D.normal i) (v i) (hv i)
      constant_pos := fun i => facetConstant_pos (D.normal i) (v i) (hv i)
      height := D.heightCoefficient
      height_nonneg := D.heightCoefficient_nonneg (fun j => (K j).isCompact) h0
      volume_identity := fun t ht => D.volume_decomposition K h0 hint v hv t ht
    }⟩

end VolumePolynomials.PolytopeGeometry
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polytope_volume_decomposition.lean -/

/- BEGIN SOURCE: volume_polynomials/volume_polynomial_existence.lean -/
section

@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Polynomiality of volume and nonnegative mixed coefficients

The proof is induction on ambient dimension for arbitrary finite convex hulls,
using the actual facet/kernel decomposition. Finite-hull approximation and the
closed evaluation embedding then give the theorem for every tuple of nonempty
compact convex bodies. Degenerate bodies and zero weights are included.
-/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials
open PolytopeGeometry

theorem finiteHull_hasPositiveVolumePolynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {n : ℕ} (K : Fin n → ConvexBody E)
    (hpoly : ∀ i, IsFiniteHull (K i : Set E)) :
    HasPositiveVolumePolynomial volume K := by
  first
  | classical
    suffices ∀ d, finrank ℝ E = d → HasPositiveVolumePolynomial volume K from this _ rfl
    intro d hdim
    induction d using Nat.strong_induction_on generalizing E with
    | h d ih =>
      cases d with
      | zero =>
          letI : Subsingleton E := Module.finrank_zero_iff.mp hdim
          refine ⟨MvPolynomial.C (volume.real (Set.univ : Set E)), ?_,
            PolynomialNonnegativeCoefficients.C ENNReal.toReal_nonneg, ?_⟩
          · rw [hdim]
            exact MvPolynomial.isHomogeneous_C (σ := Fin n) (R := ℝ)
              (volume.real (Set.univ : Set E))
          · intro t _
            have hset : ((∑ i, t i • K i : ConvexBody E) : Set E) = Set.univ := by
              apply Set.eq_univ_of_forall
              intro x
              obtain ⟨y, hy⟩ := (∑ i, t i • K i : ConvexBody E).nonempty
              exact (Subsingleton.elim y x) ▸ hy
            rw [MvPolynomial.eval_C, hset]
      | succ d =>
          letI : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.zero_lt_succ d)
          apply hasPositiveVolumePolynomial_of_centered_case volume ?_ K hpoly
          intro L hL hzero hinterior
          have hint : (0 : E) ∈ interior (∑ i, (L i : Set E)) := by
            simpa only [coe_sum_body] using hinterior
          obtain ⟨D⟩ := exists_centeredDecomposition L hL hzero hint
          have hd : ∀ i, finrank ℝ (D.kernel i) = d := by
            intro i
            exact Nat.add_right_cancel ((D.lower_finrank i).trans hdim)
          have hsmall : ∀ i, HasPositiveVolumePolynomial (D.lowerMeasure i) (D.lowerBody i) := by
            intro i
            letI : MeasureSpace (D.kernel i) := ⟨D.lowerMeasure i⟩
            letI : Measure.IsAddHaarMeasure (volume : Measure (D.kernel i)) := D.lowerMeasure_haar i
            exact ih d (Nat.lt_succ_self d) (K := D.lowerBody i)
              (hpoly := D.lowerBody_finite i) (hd i)
          choose q hqdegree hqcoeff hqvolume using hsmall
          apply hasPositiveVolumePolynomial_of_facets volume L d hdim D.constant
            (fun i => (D.constant_pos i).le) D.height D.height_nonneg q
            (fun i => (hd i) ▸ hqdegree i) hqcoeff
          intro t ht
          rw [D.volume_identity t ht]
          apply Finset.sum_congr rfl
          intro i _
          rw [hqvolume i t (fun j => (ht j).le)]
          congr 2
          exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- Minkowski's volume polynomial for every tuple and every dimension, with
ordinary monomial coefficients nonnegative and no interior assumption. -/
theorem exists_nonnegative_volume_polynomial {n d : ℕ} (K : Fin n → Body d) :
    ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c := by
  first
  | apply exists_nonnegative_realizes_of_all_finiteHulls n d _ K
    intro L hL
    exact (finiteHull_hasPositiveVolumePolynomial L hL).exists_realizes

theorem exists_volume_polynomial {n d : ℕ} (K : Fin n → Body d) :
    ∃ c : Coefficients n d, Realizes K c := by
  first
  | obtain ⟨c, _, hc⟩ := exists_nonnegative_volume_polynomial K
    exact ⟨c, hc⟩

theorem Realizes.coefficients_nonnegative {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (hc : Realizes K c) : ∀ α, 0 ≤ c α := by
  first
  | obtain ⟨c', hn, hc'⟩ := exists_nonnegative_volume_polynomial K
    rw [hc.unique hc']
    exact hn

theorem volumeLocus_coefficients_nonnegative {n d : ℕ} {c : Coefficients n d}
    (hc : c ∈ VolumeLocus n d) : ∀ α, 0 ≤ c α := by
  first
  | obtain ⟨K, hK⟩ := hc
    exact hK.coefficients_nonnegative

end VolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/volume_polynomial_existence.lean -/

/- BEGIN SOURCE: volume_polynomials/generic_volume_polynomial.lean -/
section


@[expose] public section
set_option autoImplicit false
noncomputable section

/-!
# Volume polynomials in arbitrary finite-dimensional Haar spaces

An actual continuous linear coordinate equivalence transports a compact
convex tuple to the coordinate space. Haar uniqueness supplies its positive
volume factor. Thus the coordinate-space existence theorem gives the same
polynomial theorem for every specified additive Haar measure.
-/

open Set MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise

namespace VolumePolynomials

theorem polynomialNonnegativeCoefficients_coefficientPolynomial {n d : ℕ}
    {c : Coefficients n d} (hc : ∀ α, 0 ≤ c α) :
    PolynomialNonnegativeCoefficients (coefficientPolynomial c) := by
  first
  | classical
    intro m
    simp only [coefficientPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    apply Finset.sum_nonneg
    intro α _
    split_ifs <;> first | exact hc α | exact le_rfl

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- General Minkowski polynomiality, with a specified actual Haar measure
and no full-dimensionality assumption on any of the bodies. -/
theorem hasPositiveVolumePolynomial {n : ℕ} (K : Fin n → ConvexBody E) :
    HasPositiveVolumePolynomial μ K := by
  first
  | letI : MeasureSpace E := ⟨μ⟩
    letI : Measure.IsAddHaarMeasure (volume : Measure E) :=
      inferInstanceAs (Measure.IsAddHaarMeasure μ)
    let e : E ≃L[ℝ] Space (finrank ℝ E) := (Module.finBasis ℝ E).equivFunL
    let L : Fin n → Body (finrank ℝ E) := fun i => mapBody e.toContinuousLinearMap (K i)
    obtain ⟨c, hc, hreal⟩ := exists_nonnegative_volume_polynomial L
    let q := coefficientPolynomial c
    let a : ℝ := LinearFrame.volumeFactor e
    have ha : 0 ≤ a := NNReal.coe_nonneg _
    refine ⟨C a * q, (coefficientPolynomial_homogeneous c).C_mul a,
      (PolynomialNonnegativeCoefficients.C ha).mul
        (polynomialNonnegativeCoefficients_coefficientPolynomial hc), ?_⟩
    intro t ht
    have hm : (∑ i, t i • L i) = mapBody e.toContinuousLinearMap (∑ i, t i • K i) := by
      first
      | rw [show mapBody e.toContinuousLinearMap (∑ i, t i • K i) =
          ∑ i, mapBody e.toContinuousLinearMap (t i • K i) from
            map_sum (mapBodyHom e.toContinuousLinearMap) _ _]
        simp only [L, mapBody_smul]
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
    change a * MvPolynomial.eval t (coefficientPolynomial c) = _
    rw [← evaluate_eq_polynomial_eval, hreal t ht]
    change a * volume.real
      ((∑ i, t i • L i : ConvexBody (Space (finrank ℝ E))) : Set (Space (finrank ℝ E))) = _
    rw [hm, coe_mapBody]
    exact (LinearFrame.realVolume_eq_factor_mul_image e
      ((∑ i, t i • K i : ConvexBody E) : Set E)).symm

def volumePolynomial {n : ℕ} (K : Fin n → ConvexBody E) : MvPolynomial (Fin n) ℝ :=
  Classical.choose (hasPositiveVolumePolynomial μ K)

theorem volumePolynomial_homogeneous {n : ℕ} (K : Fin n → ConvexBody E) :
    (volumePolynomial μ K).IsHomogeneous (finrank ℝ E) :=
  (Classical.choose_spec (hasPositiveVolumePolynomial μ K)).1

theorem volumePolynomial_nonnegative {n : ℕ} (K : Fin n → ConvexBody E) :
    PolynomialNonnegativeCoefficients (volumePolynomial μ K) :=
  (Classical.choose_spec (hasPositiveVolumePolynomial μ K)).2.1

theorem volumePolynomial_eval {n : ℕ} (K : Fin n → ConvexBody E)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    MvPolynomial.eval t (volumePolynomial μ K) =
      μ.real ((∑ i, t i • K i : ConvexBody E) : Set E) :=
  (Classical.choose_spec (hasPositiveVolumePolynomial μ K)).2.2 t ht

/-- The polynomial is unique from its values on the whole nonnegative
orthant. No assumed coefficient identity is used. -/
theorem volumePolynomial_eq_of_eval {n : ℕ} (K : Fin n → ConvexBody E)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      MvPolynomial.eval t p = μ.real ((∑ i, t i • K i : ConvexBody E) : Set E)) :
    volumePolynomial μ K = p := by
  first
  | apply MvPolynomial.funext_set (fun _ => Ici (0 : ℝ)) (fun _ => Ici_infinite 0)
    intro t ht
    exact (volumePolynomial_eval μ K t (fun i => ht i (mem_univ i))).trans
      (hp t (fun i => ht i (mem_univ i))).symm

def genericCoefficientMap {n : ℕ} (K : Fin n → ConvexBody E) :
    Coefficients n (finrank ℝ E) := coefficientsOfPolynomial (volumePolynomial μ K)

theorem coefficientPolynomial_genericCoefficientMap {n : ℕ} (K : Fin n → ConvexBody E) :
    coefficientPolynomial (genericCoefficientMap μ K) = volumePolynomial μ K :=
  coefficientPolynomial_coefficientsOfPolynomial _ (volumePolynomial_homogeneous μ K)

theorem evaluate_genericCoefficientMap {n : ℕ} (K : Fin n → ConvexBody E)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    evaluate (genericCoefficientMap μ K) t =
      μ.real ((∑ i, t i • K i : ConvexBody E) : Set E) := by
  first
  | rw [evaluate_eq_polynomial_eval, coefficientPolynomial_genericCoefficientMap]
    exact volumePolynomial_eval μ K t ht

theorem continuous_genericCoefficientMap (n : ℕ) :
    Continuous (genericCoefficientMap μ (n := n)) := by
  first
  | apply (isClosedEmbedding_evaluation n (finrank ℝ E)).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro t
    have heq : (fun K : Fin n → ConvexBody E =>
        evaluationEmbedding n (finrank ℝ E) (genericCoefficientMap μ K) t) =
        (fun K => μ.real ((∑ i, t.1 i • K i : ConvexBody E) : Set E)) := by
      first
      | funext K
        exact evaluate_genericCoefficientMap μ K t.1 t.2
    change Continuous (fun K : Fin n → ConvexBody E =>
      evaluationEmbedding n (finrank ℝ E) (genericCoefficientMap μ K) t)
    rw [heq]
    exact (continuous_convexBody_realMeasure μ).comp (by fun_prop)

theorem continuous_volumePolynomial_coeff {n : ℕ} (m : Fin n →₀ ℕ) :
    Continuous (fun K : Fin n → ConvexBody E => (volumePolynomial μ K).coeff m) := by
  first
  | have heq : (fun K : Fin n → ConvexBody E => (volumePolynomial μ K).coeff m) =
        (fun K => (coefficientPolynomial (genericCoefficientMap μ K)).coeff m) := by
      first
      | funext K
        rw [coefficientPolynomial_genericCoefficientMap]
    rw [heq]
    classical
    simp only [coefficientPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    apply continuous_finsetSum Finset.univ
    intro α _
    split_ifs
    · exact (continuous_apply α).comp (continuous_genericCoefficientMap μ n)
    · exact continuous_const

theorem volumePolynomial_translate {n : ℕ} (K : Fin n → ConvexBody E) (v : Fin n → E) :
    volumePolynomial μ (fun i => translateBody (v i) (K i)) = volumePolynomial μ K := by
  first
  | apply volumePolynomial_eq_of_eval
    intro t ht
    rw [volumePolynomial_eval μ K t ht]
    have hsum : (∑ i, t i • translateBody (v i) (K i)) =
        translateBody (∑ i, t i • v i) (∑ i, t i • K i) := by
      first
      | simp only [translateBody, smul_add, ← pointBody_smul, Finset.sum_add_distrib]
        congr 1
        exact (map_sum (pointBodyHom (E := E)) (fun i => t i • v i) Finset.univ).symm
    rw [hsum, coe_translateBody]
    simp only [measureReal_def, measure_vadd]

end Generic
end VolumePolynomials
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/generic_volume_polynomial.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_volume.lean -/
section


@[expose] public section
set_option autoImplicit false
noncomputable section

/-!
# Normalized mixed volume of actual convex bodies

The definition extracts the squarefree coefficient of the proved volume
polynomial and divides it by the factorial of the number of arguments.
Its geometric use has exactly as many arguments as the ambient dimension.
It is not an abstract functional supplied with assumed mixed-volume laws.
-/

open Set MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise

namespace VolumePolynomials

def squarefreeExponent (d : ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

@[simp] theorem squarefreeExponent_apply (d : ℕ) (i : Fin d) :
    squarefreeExponent d i = 1 := by simp [squarefreeExponent]

theorem squarefreeExponent_sum (d : ℕ) :
    (squarefreeExponent d).sum (fun _ m => m) = d := by
  first
  | rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp

theorem squarefreeExponent_multinomial (d : ℕ) :
    (squarefreeExponent d).multinomial = d.factorial := by
  first
  | rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), Nat.multinomial]
    simp

theorem squarefreeExponent_mapDomain {d : ℕ} (e : Equiv.Perm (Fin d)) :
    (squarefreeExponent d).mapDomain e = squarefreeExponent d := by
  first
  | ext i
    rw [Finsupp.mapDomain_equiv_apply]
    simp

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

def mixedVolume {d : ℕ} (K : Fin d → ConvexBody E) : ℝ :=
  (volumePolynomial μ K).coeff (squarefreeExponent d) / d.factorial

theorem mixedVolume_nonnegative {d : ℕ} (K : Fin d → ConvexBody E) :
    0 ≤ mixedVolume μ K :=
  div_nonneg (volumePolynomial_nonnegative μ K _) (Nat.cast_nonneg _)

theorem continuous_mixedVolume (d : ℕ) : Continuous (mixedVolume μ (d := d)) :=
  (continuous_volumePolynomial_coeff μ (squarefreeExponent d)).div_const _

theorem mixedVolume_translate {d : ℕ} (K : Fin d → ConvexBody E) (v : Fin d → E) :
    mixedVolume μ (fun i => translateBody (v i) (K i)) = mixedVolume μ K := by
  first
  | simp only [mixedVolume, volumePolynomial_translate]

theorem volumePolynomial_reindex {n : ℕ} (K : Fin n → ConvexBody E)
    (e : Equiv.Perm (Fin n)) :
    volumePolynomial μ (fun i => K (e.symm i)) =
      MvPolynomial.rename e (volumePolynomial μ K) := by
  first
  | apply volumePolynomial_eq_of_eval
    intro t ht
    rw [MvPolynomial.eval_rename, volumePolynomial_eval μ K (t ∘ e)
      (fun i => ht (e i))]
    congr 2
    exact Fintype.sum_equiv e _ _ (fun i => by simp)

theorem mixedVolume_reindex {d : ℕ} (K : Fin d → ConvexBody E)
    (e : Equiv.Perm (Fin d)) : mixedVolume μ (fun i => K (e i)) = mixedVolume μ K := by
  first
  | have h := volumePolynomial_reindex μ K e.symm
    simp only [Equiv.symm_symm] at h
    change (volumePolynomial μ (fun i => K (e i))).coeff _ / _ = _
    rw [h]
    apply congrArg (fun r : ℝ => r / (d.factorial : ℝ))
    simpa only [squarefreeExponent_mapDomain] using
      MvPolynomial.coeff_rename_mapDomain e.symm e.symm.injective
        (volumePolynomial μ K) (squarefreeExponent d)

theorem sum_smul_one_body {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → ℝ) (K : ConvexBody E) (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, r i • K) = (∑ i ∈ s, r i) • K := by
  first
  | induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, body_zero_smul]
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi,
          ih (fun j hj => hr j (Finset.mem_insert_of_mem hj)),
          body_add_smul K (hr i (Finset.mem_insert_self i s))
            (Finset.sum_nonneg (fun j hj => hr j (Finset.mem_insert_of_mem hj)))]

theorem haar_real_smul_body (K : ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    μ.real ((r • K : ConvexBody E) : Set E) = r ^ finrank ℝ E * μ.real (K : Set E) := by
  first
  | simp only [ConvexBody.coe_smul, measureReal_def,
      Measure.addHaar_smul_of_nonneg μ hr (K : Set E), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr _)]

theorem volumePolynomial_diagonal {n : ℕ} (K : ConvexBody E) :
    volumePolynomial μ (fun _ : Fin n => K) =
      C (μ.real (K : Set E)) * (∑ i : Fin n, X i) ^ finrank ℝ E := by
  first
  | apply volumePolynomial_eq_of_eval
    intro t ht
    rw [sum_smul_one_body Finset.univ t K (fun i _ => ht i),
      haar_real_smul_body μ K (Finset.sum_nonneg (fun i _ => ht i))]
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow,
      MvPolynomial.eval_sum, MvPolynomial.eval_X]
    exact mul_comm _ _

/-- The normalization agrees with ordinary volume on the diagonal, in the
ambient dimension, including dimension zero. -/
theorem mixedVolume_diagonal {d : ℕ} (hdim : finrank ℝ E = d) (K : ConvexBody E) :
    mixedVolume μ (fun _ : Fin d => K) = μ.real (K : Set E) := by
  first
  | rw [mixedVolume, volumePolynomial_diagonal, hdim, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_sum_X_pow_of_fintype, squarefreeExponent_sum,
      if_pos rfl, squarefreeExponent_multinomial]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.factorial_ne_zero d))

/-- Simultaneously scaling the bodies has exactly the ambient volume degree. -/
theorem volumePolynomial_common_smul {n : ℕ} (K : Fin n → ConvexBody E)
    {r : ℝ} (hr : 0 ≤ r) :
    volumePolynomial μ (fun i => r • K i) =
      C (r ^ finrank ℝ E) * volumePolynomial μ K := by
  first
  | apply volumePolynomial_eq_of_eval
    intro t ht
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, volumePolynomial_eval μ K t ht]
    have hsum : (∑ i, t i • (r • K i)) = r • (∑ i, t i • K i) := by
      first
      | rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul, smul_smul, mul_comm]
    rw [hsum, haar_real_smul_body μ _ hr]

theorem mixedVolume_common_smul {d : ℕ} (K : Fin d → ConvexBody E)
    {r : ℝ} (hr : 0 ≤ r) :
    mixedVolume μ (fun i => r • K i) = r ^ finrank ℝ E * mixedVolume μ K := by
  first
  | rw [mixedVolume, volumePolynomial_common_smul μ K hr, MvPolynomial.coeff_C_mul,
      mixedVolume]
    ring

end Generic
end VolumePolynomials
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_volume.lean -/

/- BEGIN SOURCE: volume_polynomials/first_variable_coefficient.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Extracting the first added-body coefficient by actual differentiation

The coefficient in the first variable is a polynomial in all the remaining
variables. Its evaluation is the genuine derivative at zero, and its
squarefree coefficient is the squarefree coefficient of the original volume
polynomial. These identities justify coefficient extraction after first
variation without any assumption about a mixed-volume functional.
-/

noncomputable section
open Set Filter MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise Topology

namespace VolumePolynomials

def firstVariableCoefficient {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial (Fin n) ℝ := (MvPolynomial.finSuccEquiv ℝ n p).coeff 1

theorem firstVariableCoefficient_coeff {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (m : Fin n →₀ ℕ) :
    (firstVariableCoefficient p).coeff m = p.coeff (m.cons 1) :=
  MvPolynomial.finSuccEquiv_coeff_coeff m p 1

theorem squarefreeExponent_cons (n : ℕ) :
    (squarefreeExponent n).cons 1 = squarefreeExponent (n + 1) := by
  first
  | ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem firstVariableCoefficient_squarefree {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (firstVariableCoefficient p).coeff (squarefreeExponent n) =
      p.coeff (squarefreeExponent (n + 1)) := by
  first
  | rw [firstVariableCoefficient_coeff, squarefreeExponent_cons]

theorem hasDerivAt_eval_firstVariableCoefficient {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (t : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => MvPolynomial.eval (Fin.cons s t) p)
      (MvPolynomial.eval t (firstVariableCoefficient p)) 0 := by
  first
  | let q : Polynomial ℝ :=
      Polynomial.map (MvPolynomial.eval t) (MvPolynomial.finSuccEquiv ℝ n p)
    have he (s : ℝ) : q.eval s = MvPolynomial.eval (Fin.cons s t) p :=
      (MvPolynomial.eval_eq_eval_mv_eval' t s p).symm
    have hd : q.derivative.eval 0 = MvPolynomial.eval t (firstVariableCoefficient p) := by
      first
      | rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
        simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, zero_add, mul_one, q,
          Polynomial.coeff_map, firstVariableCoefficient]
    simpa only [he, hd] using q.hasDerivAt 0

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem volumePolynomial_eval_cons {n : ℕ} (A : ConvexBody E)
    (K : Fin n → ConvexBody E) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    {s : ℝ} (hs : 0 ≤ s) :
    MvPolynomial.eval (Fin.cons s t) (volumePolynomial μ (Fin.cons A K)) =
      μ.real ((↑(∑ i, t i • K i) : Set E) + s • (A : Set E)) := by
  first
  | rw [volumePolynomial_eval μ (Fin.cons A K) (Fin.cons s t)
      (by intro i; exact Fin.cases hs ht i)]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ConvexBody.coe_add,
      ConvexBody.coe_smul, add_comm]

/-- A genuine right derivative of actual Minkowski volume identifies the
first-variable coefficient, for every fixed nonnegative background tuple. -/
theorem eval_firstVariableCoefficient_eq_of_volume_derivative {n : ℕ}
    (A : ConvexBody E) (K : Fin n → ConvexBody E)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {c : ℝ}
    (hc : HasDerivWithinAt
      (fun s : ℝ => μ.real ((↑(∑ i, t i • K i) : Set E) + s • (A : Set E))) c (Ioi 0) 0) :
    MvPolynomial.eval t (firstVariableCoefficient (volumePolynomial μ (Fin.cons A K))) = c := by
  first
  | let p := volumePolynomial μ (Fin.cons A K)
    have hp := (hasDerivAt_eval_firstVariableCoefficient p t).hasDerivWithinAt
      (s := Ioi (0 : ℝ))
    have he := volumePolynomial_eval_cons μ A K t ht (s := 0) le_rfl
    have hv : HasDerivWithinAt
        (fun s : ℝ => μ.real ((↑(∑ i, t i • K i) : Set E) + s • (A : Set E)))
        (MvPolynomial.eval t (firstVariableCoefficient p)) (Ioi 0) 0 :=
      hp.congr (fun s hs => (volumePolynomial_eval_cons μ A K t ht hs.le).symm) he.symm
    have h₁ := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp hv
    have h₂ := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp hc
    exact tendsto_nhds_unique h₁ h₂

end Volume
end VolumePolynomials
end -- closes the original EOF section from source line 20
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/first_variable_coefficient.lean -/

/- BEGIN SOURCE: volume_polynomials/polytope_radial_geometry.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Radial fibers of an actual Minkowski perturbation

The old polytope is the literal bounded intersection `lᵢ x ≤ 1`. At a point
lying on exactly one old facet, a maximizer of that facet functional on the
added body gives the exact moving radial endpoint for all sufficiently small
nonnegative parameters. This is the geometric input to first variation;
no mixed-volume or first-variation formula is assumed.
-/

noncomputable section
open Set Filter
open scoped Pointwise Topology BigOperators

namespace VolumePolynomials.PolytopeRadialGeometry

open HalfspacePyramids

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem convex_body (l : ι → E →L[ℝ] ℝ) : Convex ℝ (body l) := by
  first
  | intro x hx y hy a b ha hb hab i
    change l i (a • x + b • y) ≤ 1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)
    simpa only [mul_one, hab] using h

theorem mem_smul_body_iff (l : ι → E →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) (x : E) :
    x ∈ r • body l ↔ ∀ i, l i x ≤ r := by
  first
  | constructor
    · rintro ⟨y, hy, rfl⟩ i
      simpa only [map_smul, smul_eq_mul, mul_one] using
        mul_le_mul_of_nonneg_left (hy i) hr.le
    · intro hx
      refine ⟨r⁻¹ • x, ?_, by simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      intro i
      change l i (r⁻¹ • x) ≤ 1
      rw [map_smul, smul_eq_mul]
      simpa only [inv_mul_cancel₀ hr.ne'] using
        mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.mpr hr.le)

theorem body_subset_add_smul (l : ι → E →L[ℝ] ℝ) {A : Set E}
    (hA0 : (0 : E) ∈ A) (t : ℝ) : body l ⊆ body l + t • A := by
  first
  | intro x hx
    exact ⟨x, hx, 0, ⟨0, hA0, by simp⟩, add_zero x⟩

theorem add_smul_subset_smul_body (l : ι → E →L[ℝ] ℝ) {A : Set E}
    {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hbound : ∀ i a, a ∈ A → l i a ≤ C) :
    body l + t • A ⊆ (1 + t * C) • body l := by
  first
  | rintro x ⟨s, hs, z, ⟨a, ha, rfl⟩, rfl⟩
    apply Iff.mpr (mem_smul_body_iff l (by positivity) _)
    intro i
    change l i (s + t • a) ≤ 1 + t * C
    rw [map_add, map_smul, smul_eq_mul]
    exact add_le_add (hs i) (mul_le_mul_of_nonneg_left (hbound i a ha) ht)

/-- The candidate endpoint is obtained by translating an old facet point back
by an actual support maximizer. All inactive inequalities remain strict locally. -/
theorem eventually_radial_endpoint_mem
    (l : ι → E →L[ℝ] ℝ) (i : ι) {q a : E}
    (hq : q ∈ face l i) (hstrict : ∀ j, j ≠ i → l j q < 1)
    {A : Set E} (ha : a ∈ A) :
    ∀ᶠ t : ℝ in 𝓝 0, (1 + t * l i a) • q ∈ body l + t • A := by
  first
  | have hall : ∀ j, ∀ᶠ t : ℝ in 𝓝 0,
        l j ((1 + t * l i a) • q - t • a) ≤ 1 := by
      first
      | intro j
        by_cases hji : j = i
        · subst j
          exact Eventually.of_forall fun t => by
            rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hq.2]
            linarith
        · have hc : Continuous (fun t : ℝ => l j ((1 + t * l i a) • q - t • a)) := by
            first
            | fun_prop
          have hh : l j ((1 + (0 : ℝ) * l i a) • q - (0 : ℝ) • a) < 1 := by
            first
            | simpa using hstrict j hji
          exact (hc.continuousAt.eventually (Iio_mem_nhds hh)).mono fun _ h => h.le
    filter_upwards [Filter.eventually_all.mpr hall] with t ht
    refine ⟨(1 + t * l i a) • q - t • a, ht, t • a, ⟨a, ha, rfl⟩, ?_⟩
    exact sub_add_cancel _ _

/-- At almost every old facet point, every nonnegative radial coordinate has
the exact interval-membership description for a small positive perturbation. -/
theorem eventually_radial_mem_iff
    (l : ι → E →L[ℝ] ℝ) (i : ι) {q a : E}
    (hq : q ∈ face l i) (hstrict : ∀ j, j ≠ i → l j q < 1)
    {A : Set E} (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a) :
    ∀ᶠ t : ℝ in 𝓝[≥] 0, ∀ r : ℝ, 0 ≤ r →
      (r • q ∈ body l + t • A ↔ r ≤ 1 + t * l i a) := by
  first
  | have hc : 0 ≤ l i a := by simpa using hmax 0 hA0
    have hend : ∀ᶠ t : ℝ in 𝓝[≥] 0,
        (1 + t * l i a) • q ∈ body l + t • A :=
      (eventually_radial_endpoint_mem l i hq hstrict ha).filter_mono nhdsWithin_le_nhds
    filter_upwards [hend, self_mem_nhdsWithin] with t ht htn
    have ht0 : 0 ≤ t := htn
    have hlam : 0 < 1 + t * l i a := by positivity
    have hzero : (0 : E) ∈ body l + t • A :=
      body_subset_add_smul l hA0 t (zero_mem_body l)
    have hconv : Convex ℝ (body l + t • A) := (convex_body l).add (hA.smul t)
    intro r hr
    constructor
    · rintro ⟨s, hs, z, ⟨b, hb, rfl⟩, heq⟩
      have hli := congrArg (l i) heq
      simp only [map_add, map_smul, smul_eq_mul, hq.2, mul_one] at hli
      have hb' := mul_le_mul_of_nonneg_left (hmax b hb) ht0
      linarith [hs i]
    · intro hrlam
      have hratio : r / (1 + t * l i a) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hr hlam.le, (div_le_one hlam).mpr hrlam⟩
      have hm := hconv.smul_mem_of_zero_mem hzero ht hratio
      simpa only [smul_smul, div_mul_cancel₀ _ hlam.ne'] using hm

/-- Compactness supplies a genuine uniform bound on every normal, independent
of the boundary point and of the perturbation parameter. -/
theorem exists_uniform_normal_bound
    (l : ι → E →L[ℝ] ℝ) {A : Set E} (hA : IsCompact A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i a, a ∈ A → |l i a| ≤ C := by
  first
  | classical
    obtain ⟨R, hR, hbound⟩ := hA.isBounded.exists_pos_norm_le
    refine ⟨R * ∑ j, ‖l j‖, mul_nonneg hR.le (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
    intro i a ha
    have hnorm : ‖l i‖ ≤ ∑ j, ‖l j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (l j)) (Finset.mem_univ i)
    calc
      |l i a| = ‖l i a‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖l i‖ * ‖a‖ := (l i).le_opNorm a
      _ ≤ ‖l i‖ * R := mul_le_mul_of_nonneg_left (hbound a ha) (norm_nonneg _)
      _ ≤ (∑ j, ‖l j‖) * R := mul_le_mul_of_nonneg_right hnorm hR.le
      _ = _ := mul_comm _ _

end VolumePolynomials.PolytopeRadialGeometry
end -- closes the original EOF section from source line 20
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polytope_radial_geometry.lean -/

/- BEGIN SOURCE: volume_polynomials/facet_almost_everywhere.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Null exceptional sets in the actual facet Haar measure

Distinct normalized facet functionals cut a proper affine subspace of the
chosen facet coordinates. Thus almost every point of each old facet satisfies
all the other defining inequalities strictly. This is a statement in the
lower-dimensional Haar measure, not merely an ambient null-set assertion.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.FacetAlmostEverywhere

open HalfspacePyramids LinearFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def facetCut (l m : E →L[ℝ] ℝ) (v : E) :
    AffineSubspace ℝ (LinearMap.ker l.toLinearMap) where
  carrier := {y | m (v + y.val) = 1}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ := by
    first
    | change m (v + (c • (p₁.val - p₂.val) + p₃.val)) = 1
      change m (v + p₁.val) = 1 at h₁
      change m (v + p₂.val) = 1 at h₂
      change m (v + p₃.val) = 1 at h₃
      simp only [map_add] at h₁ h₂ h₃
      have he : m p₁.val = m p₂.val := by linarith
      simpa only [map_add, map_smul, map_sub, smul_eq_mul, he, sub_self,
        mul_zero, zero_add] using h₃

theorem facetCut_ne_top (l m : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (hlm : l ≠ m) : facetCut l m v ≠ ⊤ := by
  first
  | intro htop
    have hall : ∀ y : LinearMap.ker l.toLinearMap, m (v + y.val) = 1 := by
      first
      | intro y
        have hy : y ∈ facetCut l m v := by rw [htop]; trivial
        exact hy
    have hmv : m v = 1 := by simpa using hall 0
    have hker : ∀ y : LinearMap.ker l.toLinearMap, m y.val = 0 := by
      first
      | intro y
        have h := hall y
        rw [map_add, hmv] at h
        linarith
    apply hlm
    ext x
    have h := hker (kernelPart l v hv x)
    rw [kernelPart_coe, map_sub, map_smul, smul_eq_mul, hmv, mul_one] at h
    exact (sub_eq_zero.mp h).symm

section FiniteDimensional

variable [FiniteDimensional ℝ E]

theorem measure_facetCut_eq_zero (l m : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (hlm : l ≠ m)
    [MeasurableSpace (LinearMap.ker l.toLinearMap)]
    [BorelSpace (LinearMap.ker l.toLinearMap)]
    (μ : Measure (LinearMap.ker l.toLinearMap))
    [Measure.IsAddHaarMeasure μ] :
    μ {y : LinearMap.ker l.toLinearMap | m (v + y.val) = 1} = 0 :=
  Measure.addHaar_affineSubspace μ (facetCut l m v) (facetCut_ne_top l m v hv hlm)

variable {ι : Type*} [Fintype ι]

def facetBase (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) :
    Set (LinearMap.ker (l i).toLinearMap) :=
  {y | v + y.val ∈ body l}

theorem facetBase_eq_image (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E)
    (hv : l i v = 1) :
    facetBase l i v = Prod.snd '' (continuousEquiv (l i) v hv '' face l i) := by
  first
  | ext y
    constructor
    · intro hy
      refine ⟨continuousEquiv (l i) v hv (v + y.val), ?_, ?_⟩
      · exact ⟨v + y.val, ⟨hy, by simp [map_add, hv, y.property]⟩, rfl⟩
      · apply Subtype.ext
        change v + y.val - l i (v + y.val) • v = y.val
        have hy0 : l i y.val = 0 := y.property
        simp only [map_add, hv, hy0, add_zero, one_smul]
        abel
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩
      change v + (x - l i x • v) ∈ body l
      have he : v + (x - v) = x := by abel
      simpa only [hx.2, one_smul, he] using hx.1

theorem facetBase_compact (l : ι → E →L[ℝ] ℝ)
    (hC : IsCompact (body l)) (i : ι) (v : E) (hv : l i v = 1) :
    IsCompact (facetBase l i v) := by
  first
  | rw [facetBase_eq_image l i v hv]
    exact ((face_compact l hC i).image (continuousEquiv (l i) v hv).continuous).image
      continuous_snd

theorem facetBase_point_mem_face (l : ι → E →L[ℝ] ℝ)
    (i : ι) (v : E) (hv : l i v = 1)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v) :
    v + y.val ∈ face l i :=
  ⟨hy, by simp [map_add, hv, y.property]⟩

/-- Exceptional intersections with other facets have zero measure in the
actual kernel coordinates, including redundant and lower-dimensional facets. -/
theorem ae_strict_other_facets
    (l : ι → E →L[ℝ] ℝ) (hl : Function.Injective l)
    (hC : IsCompact (body l)) (i : ι) (v : E) (hv : l i v = 1)
    [MeasurableSpace (LinearMap.ker (l i).toLinearMap)]
    [BorelSpace (LinearMap.ker (l i).toLinearMap)]
    (μ : Measure (LinearMap.ker (l i).toLinearMap)) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ y ∂μ.restrict (facetBase l i v), ∀ j, j ≠ i → l j (v + y.val) < 1 := by
  first
  | have hall : ∀ j, ∀ᵐ y ∂μ, j ≠ i → l j (v + y.val) ≠ 1 := by
      first
      | intro j
        by_cases hji : j = i
        · exact Filter.Eventually.of_forall fun _ h => (h hji).elim
        · have hnull := measure_facetCut_eq_zero (l i) (l j) v hv
            (fun h => hji (hl h).symm) μ
          have hne : ∀ᵐ y ∂μ, l j (v + y.val) ≠ 1 := by
            first
            | rw [ae_iff]
              simpa only [not_not] using hnull
          exact hne.mono fun _ h _ => h
    have hne : ∀ᵐ y ∂μ, ∀ j, j ≠ i → l j (v + y.val) ≠ 1 :=
      Filter.eventually_all.mpr hall
    filter_upwards [ae_restrict_mem (facetBase_compact l hC i v hv).measurableSet,
      ae_restrict_of_ae hne] with y hy hyne
    intro j hji
    exact lt_of_le_of_ne (hy j) (hyne j hji)

end FiniteDimensional
end VolumePolynomials.FacetAlmostEverywhere
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/facet_almost_everywhere.lean -/

/- BEGIN SOURCE: volume_polynomials/clipped_cone_volume.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Fubini formula for a fixed cone clipped by a moving compact set

The radial integration coordinates are over a fixed old facet. Consequently
no continuity of a moving radial function is needed for first variation.
-/

noncomputable section
open Set MeasureTheory Module
open scoped ENNReal Pointwise

namespace VolumePolynomials.ClippedConeVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialMap (p : ℝ × E) : ℝ × E := (p.1, p.1 • p.2)

theorem continuous_radialMap : Continuous (radialMap (E := E)) := by
  first
  | unfold radialMap
    fun_prop

def clippedCone (R : ℝ) (A : Set E) (K : Set (ℝ × E)) : Set (ℝ × E) :=
  (radialMap '' (Icc (0 : ℝ) R ×ˢ A)) ∩ K

theorem clippedCone_compact {R : ℝ} {A : Set E} (hA : IsCompact A)
    {K : Set (ℝ × E)} (hK : IsClosed K) : IsCompact (clippedCone R A K) :=
  ((isCompact_Icc.prod hA).image continuous_radialMap).inter_right hK

theorem clippedCone_fiber (R : ℝ) (A : Set E) (K : Set (ℝ × E)) (r : ℝ) :
    Prod.mk r ⁻¹' clippedCone R A K =
      if r ∈ Icc (0 : ℝ) R then
        r • {x : E | x ∈ A ∧ radialMap (r, x) ∈ K} else ∅ := by
  first
  | classical
    by_cases hr : r ∈ Icc (0 : ℝ) R
    · rw [if_pos hr]
      ext y
      constructor
      · rintro ⟨⟨⟨s, x⟩, ⟨hs, hx⟩, heq⟩, hyK⟩
        have hsr : s = r := congrArg Prod.fst heq
        subst s
        have hxy : r • x = y := congrArg Prod.snd heq
        refine ⟨x, ⟨hx, ?_⟩, hxy⟩
        simpa only [radialMap, hxy] using hyK
      · rintro ⟨x, ⟨hxA, hxK⟩, rfl⟩
        exact ⟨⟨(r, x), ⟨hr, hxA⟩, rfl⟩, hxK⟩
    · rw [if_neg hr]
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨⟨⟨s, x⟩, ⟨hs, hx⟩, heq⟩, hyK⟩
      have hsr : s = r := congrArg Prod.fst heq
      exact hr (hsr ▸ hs)

def radialWeight (k : ℕ) (K : Set (ℝ × E)) : ℝ × E → ℝ≥0∞ :=
  (radialMap ⁻¹' K).indicator (fun p => ENNReal.ofReal (p.1 ^ k))

section Measure

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem measurable_radialWeight (k : ℕ) {K : Set (ℝ × E)}
    (hK : MeasurableSet K) : Measurable (radialWeight k K) := by
  first
  | apply Measurable.indicator (by fun_prop)
    exact hK.preimage continuous_radialMap.measurable

theorem clippedCone_fiber_measure (R : ℝ) (A : Set E) (K : Set (ℝ × E)) (r : ℝ) :
    volume (Prod.mk r ⁻¹' clippedCone R A K) =
      (Icc (0 : ℝ) R).indicator
        (fun s => ENNReal.ofReal (s ^ finrank ℝ E) *
          volume {x : E | x ∈ A ∧ radialMap (s, x) ∈ K}) r := by
  first
  | classical
    rw [clippedCone_fiber]
    by_cases hr : r ∈ Icc (0 : ℝ) R
    · rw [if_pos hr, Set.indicator_of_mem hr,
        Measure.addHaar_smul_of_nonneg volume hr.1]
    · simp only [if_neg hr, measure_empty, Set.indicator_of_notMem hr]

theorem lintegral_radialWeight (k : ℕ) (A : Set E) {K : Set (ℝ × E)}
    (hK : MeasurableSet K) (r : ℝ) :
    (∫⁻ x in A, radialWeight k K (r, x)) =
      ENNReal.ofReal (r ^ k) * volume {x : E | x ∈ A ∧ radialMap (r, x) ∈ K} := by
  first
  | have hm : MeasurableSet {x : E | radialMap (r, x) ∈ K} :=
      hK.preimage (continuous_radialMap.comp (continuous_const.prodMk continuous_id)).measurable
    have heq : (fun x : E => radialWeight k K (r, x)) =
        {x : E | radialMap (r, x) ∈ K}.indicator (fun _ => ENNReal.ofReal (r ^ k)) := rfl
    rw [heq, lintegral_indicator_const hm, Measure.restrict_apply hm]
    congr 2
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, and_comm]

/-- The genuine volume of the clipped cone as an integral over the fixed base
and a fixed interval. The moving set occurs only in a measurable indicator. -/
theorem volume_clippedCone {R : ℝ} {A : Set E} (hA : IsCompact A)
    {K : Set (ℝ × E)} (hK : IsClosed K) :
    volume (clippedCone R A K) =
      ∫⁻ x in A, ∫⁻ r in Icc (0 : ℝ) R, radialWeight (finrank ℝ E) K (r, x) := by
  first
  | calc
      volume (clippedCone R A K) =
          ∫⁻ r : ℝ, volume (Prod.mk r ⁻¹' clippedCone R A K) :=
        Measure.prod_apply (clippedCone_compact hA hK).measurableSet
      _ = ∫⁻ r : ℝ, (Icc (0 : ℝ) R).indicator
          (fun s => ENNReal.ofReal (s ^ finrank ℝ E) *
            volume {x : E | x ∈ A ∧ radialMap (s, x) ∈ K}) r :=
        lintegral_congr (clippedCone_fiber_measure R A K)
      _ = ∫⁻ r in Icc (0 : ℝ) R, ENNReal.ofReal (r ^ finrank ℝ E) *
          volume {x : E | x ∈ A ∧ radialMap (r, x) ∈ K} :=
        lintegral_indicator measurableSet_Icc _
      _ = ∫⁻ r in Icc (0 : ℝ) R, ∫⁻ x in A, radialWeight (finrank ℝ E) K (r, x) := by
        first
        | apply lintegral_congr
          intro r
          exact (lintegral_radialWeight _ A hK.measurableSet r).symm
      _ = _ := lintegral_lintegral_swap (measurable_radialWeight _ hK.measurableSet).aemeasurable

end Measure
end VolumePolynomials.ClippedConeVolume
end -- closes the original EOF section from source line 15
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/clipped_cone_volume.lean -/

/- BEGIN SOURCE: volume_polynomials/cone_derivative.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Dominated right differentiation of radial cone integrals

These are ordinary calculus and integration lemmas. Their hypotheses concern
pointwise radial fibers and an explicit integrable difference-quotient bound;
the geometric input is proved separately for literal Minkowski sums.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace VolumePolynomials.ConeDerivative

theorem radialPower_hasDerivAt (k : ℕ) (c : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t * c) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) c 0 := by
  first
  | have hn : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    convert ((((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1).pow (k + 1)).div_const
      (((k + 1 : ℕ) : ℝ)) using 1 <;> simp [hn] <;> field_simp <;> ring

theorem tendsto_radialPower_quotient (k : ℕ) (c : ℝ) :
    Tendsto (fun t : ℝ =>
      ((1 + t * c) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) -
        1 / ((k + 1 : ℕ) : ℝ)) / t) (𝓝[>] 0) (𝓝 c) := by
  first
  | have h := (radialPower_hasDerivAt k c).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    change Tendsto
      (fun t : ℝ => slope
        (fun u : ℝ => (1 + u * c) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) 0 t)
      (𝓝[>] 0) (𝓝 c) at h
    simpa only [slope_def_field, zero_mul, add_zero, one_pow, sub_zero] using h

theorem radialPower_quotient_bound (k : ℕ) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1) :
    (((1 + t * C) ^ (k + 1) - 1) / (((k + 1 : ℕ) : ℝ) * t)) ≤
      C * (1 + C) ^ k := by
  first
  | have hbase : 1 ≤ 1 + t * C := by linarith [mul_nonneg ht.le hC]
    have hpow : 1 ≤ (1 + t * C) ^ (k + 1) := one_le_pow₀ hbase
    have hdiff := abs_pow_sub_pow_le (a := 1 + t * C) (b := (1 : ℝ)) (n := k + 1)
    rw [one_pow, abs_of_nonneg (sub_nonneg.mpr hpow),
      show 1 + t * C - 1 = t * C by ring,
      abs_of_nonneg (mul_nonneg ht.le hC),
      abs_of_nonneg (zero_le_one.trans hbase), abs_one,
      max_eq_left hbase, Nat.add_sub_cancel] at hdiff
    have hmono : (1 + t * C) ^ k ≤ (1 + C) ^ k := by
      apply pow_le_pow_left₀ (zero_le_one.trans hbase)
      nlinarith
    have hbound := hdiff.trans (mul_le_mul_of_nonneg_left hmono
      (mul_nonneg (mul_nonneg ht.le hC) (Nat.cast_nonneg _)))
    apply (div_le_iff₀ (mul_pos (by positivity) ht)).mpr
    nlinarith

/-- Differentiation of an actual integral along the positive parameter filter.
The finite-measure constant bound is particularly convenient on compact facets. -/
theorem tendsto_integral_difference_quotient
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (F : ℝ → α → ℝ) (g : α → ℝ) (C : ℝ)
    (hF0 : Integrable (F 0) μ)
    (hF : ∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (F t) μ)
    (hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ x ∂μ, |(F t x - F 0 x) / t| ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun t : ℝ => (F t x - F 0 x) / t)
      (𝓝[>] 0) (𝓝 (g x))) :
    Tendsto (fun t : ℝ => ((∫ x, F t x ∂μ) - ∫ x, F 0 x ∂μ) / t)
      (𝓝[>] 0) (𝓝 (∫ x, g x ∂μ)) := by
  first
  | have hmeas : ∀ᶠ t : ℝ in 𝓝[>] 0,
        AEStronglyMeasurable (fun x => (F t x - F 0 x) / t) μ :=
      hF.mono fun t ht => ((ht.sub hF0).div_const t).aestronglyMeasurable
    have hnorm : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ∀ᵐ x ∂μ, ‖(F t x - F 0 x) / t‖ ≤ C := by
      simpa only [Real.norm_eq_abs] using hbound
    have h := tendsto_integral_filter_of_dominated_convergence (fun _ : α => C)
      hmeas hnorm (integrable_const C) hlim
    apply h.congr'
    filter_upwards [hF] with t ht
    rw [integral_div, integral_sub ht hF0]

end VolumePolynomials.ConeDerivative
end -- closes the original EOF section from source line 20
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/cone_derivative.lean -/

/- BEGIN SOURCE: volume_polynomials/radial_slice_integral.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Finite radial slice integrals

Actual nonnegative cone fibers are converted to finite real integrals. Uniform
bounds come from a containing radial interval, while exact interval fibers
give the elementary power primitive used in first variation.
-/

noncomputable section
open Set MeasureTheory Module
open scoped ENNReal Topology

namespace VolumePolynomials.ClippedConeVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialSlice (k : ℕ) (R : ℝ) (K : Set (ℝ × E)) (x : E) : ℝ :=
  (∫⁻ r in Icc (0 : ℝ) R, radialWeight k K (r, x)).toReal

theorem lintegral_radial_pow (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ r in Icc (0 : ℝ) R, ENNReal.ofReal (r ^ k)) =
      ENNReal.ofReal (R ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
  first
  | have hi : IntegrableOn (fun r : ℝ => r ^ k) (Icc (0 : ℝ) R) :=
      (continuous_id.pow k).integrableOn_Icc
    have hn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) R)] (fun r : ℝ => r ^ k) := by
      first
      | filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        exact pow_nonneg hr.1 _
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR, integral_pow]
    simp

theorem lintegral_radialWeight_le (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (K : Set (ℝ × E)) (x : E) :
    (∫⁻ r in Icc (0 : ℝ) R, radialWeight k K (r, x)) ≤
      ENNReal.ofReal (R ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
  first
  | rw [← lintegral_radial_pow k hR]
    apply lintegral_mono
    intro r
    by_cases h : radialMap (r, x) ∈ K
    · simp [radialWeight, h]
    · simp [radialWeight, h]

theorem lintegral_radialWeight_lt_top (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (K : Set (ℝ × E)) (x : E) :
    (∫⁻ r in Icc (0 : ℝ) R, radialWeight k K (r, x)) < ∞ :=
  (lintegral_radialWeight_le k hR K x).trans_lt ENNReal.ofReal_lt_top

theorem radialSlice_nonneg (k : ℕ) (R : ℝ) (K : Set (ℝ × E)) (x : E) :
    0 ≤ radialSlice k R K x := ENNReal.toReal_nonneg

theorem radialSlice_le (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (K : Set (ℝ × E)) (x : E) :
    radialSlice k R K x ≤ R ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  first
  | have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_radialWeight_le k hR K x)
    simpa only [radialSlice, ENNReal.toReal_ofReal
      (div_nonneg (pow_nonneg hR _) (Nat.cast_nonneg _))] using h

theorem radialSlice_mono (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {K L : Set (ℝ × E)} (hKL : K ⊆ L) (x : E) :
    radialSlice k R K x ≤ radialSlice k R L x := by
  first
  | apply ENNReal.toReal_mono (lintegral_radialWeight_lt_top k hR L x).ne
    apply lintegral_mono
    intro r
    by_cases h : radialMap (r, x) ∈ K
    · simp [radialWeight, h, hKL h]
    · simp [radialWeight, h]

theorem radialSlice_mono_on_ray (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (K L : Set (ℝ × E)) (x : E)
    (hKL : ∀ r : ℝ, 0 ≤ r → radialMap (r, x) ∈ K → radialMap (r, x) ∈ L) :
    radialSlice k R K x ≤ radialSlice k R L x := by
  first
  | apply ENNReal.toReal_mono (lintegral_radialWeight_lt_top k hR L x).ne
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    by_cases h : radialMap (r, x) ∈ K
    · simp [radialWeight, h, hKL r hr.1 h]
    · simp [radialWeight, h]

theorem radialSlice_eq_power_of_interval (k : ℕ) {R L : ℝ}
    (hL : 0 ≤ L) (hLR : L ≤ R) (K : Set (ℝ × E)) (x : E)
    (hfiber : ∀ r : ℝ, 0 ≤ r → (radialMap (r, x) ∈ K ↔ r ≤ L)) :
    radialSlice k R K x = L ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  first
  | have heq : (∫⁻ r in Icc (0 : ℝ) R, radialWeight k K (r, x)) =
        ∫⁻ r in Icc (0 : ℝ) R,
          (Icc (0 : ℝ) L).indicator (fun s => ENNReal.ofReal (s ^ k)) r := by
      first
      | apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        by_cases hrL : r ≤ L
        · have hrI : r ∈ Icc (0 : ℝ) L := ⟨hr.1, hrL⟩
          simp [radialWeight, (hfiber r hr.1).mpr hrL, Set.indicator_of_mem hrI]
        · simp [radialWeight, (hfiber r hr.1).not.mpr hrL, Set.indicator_of_notMem
            (show r ∉ Icc (0 : ℝ) L from fun h => hrL h.2)]
    have hsub : Icc (0 : ℝ) L ⊆ Icc (0 : ℝ) R := fun r hr => ⟨hr.1, hr.2.trans hLR⟩
    rw [radialSlice, heq, setLIntegral_indicator measurableSet_Icc,
      inter_eq_left.mpr hsub, lintegral_radial_pow k hL,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hL _) (Nat.cast_nonneg _))]

theorem radialSlice_le_power_of_upper_bound (k : ℕ) {R L : ℝ}
    (hL : 0 ≤ L) (hLR : L ≤ R) (K : Set (ℝ × E)) (x : E)
    (hupper : ∀ r : ℝ, 0 ≤ r → radialMap (r, x) ∈ K → r ≤ L) :
    radialSlice k R K x ≤ L ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  first
  | let S : Set (ℝ × E) := {p | p.1 ≤ L}
    have hm := radialSlice_mono_on_ray k (hL.trans hLR) K S x hupper
    rw [radialSlice_eq_power_of_interval k hL hLR S x (fun _ _ => Iff.rfl)] at hm
    exact hm

theorem power_le_radialSlice_of_lower_bound (k : ℕ) {R L : ℝ}
    (hL : 0 ≤ L) (hLR : L ≤ R) (K : Set (ℝ × E)) (x : E)
    (hlower : ∀ r : ℝ, 0 ≤ r → r ≤ L → radialMap (r, x) ∈ K) :
    L ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ radialSlice k R K x := by
  first
  | let S : Set (ℝ × E) := {p | p.1 ≤ L}
    have hm := radialSlice_mono_on_ray k (hL.trans hLR) S K x hlower
    rw [radialSlice_eq_power_of_interval k hL hLR S x (fun _ _ => Iff.rfl)] at hm
    exact hm

section Measurable

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem measurable_radialSlice (k : ℕ) (R : ℝ) {K : Set (ℝ × E)}
    (hK : MeasurableSet K) : Measurable (radialSlice k R K) :=
  ((measurable_radialWeight k hK).lintegral_prod_left'
    (μ := volume.restrict (Icc (0 : ℝ) R))).ennreal_toReal

theorem integrableOn_radialSlice (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {A : Set E} (hA : IsCompact A) {K : Set (ℝ × E)} (hK : MeasurableSet K) :
    IntegrableOn (radialSlice k R K) A := by
  first
  | letI : IsFiniteMeasure (volume.restrict A) := ⟨by
      simpa only [Measure.restrict_apply_univ] using hA.measure_lt_top⟩
    apply (integrable_const (R ^ (k + 1) / ((k + 1 : ℕ) : ℝ))).mono'
      (measurable_radialSlice k R hK).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (radialSlice_nonneg k R K x)]
      exact radialSlice_le k hR K x

theorem realVolume_clippedCone {R : ℝ} (hR : 0 ≤ R) {A : Set E} (hA : IsCompact A)
    {K : Set (ℝ × E)} (hK : IsClosed K) :
    volume.real (clippedCone R A K) = ∫ x in A, radialSlice (finrank ℝ E) R K x := by
  first
  | rw [measureReal_def, volume_clippedCone hA hK]
    exact (integral_toReal
      ((measurable_radialWeight (finrank ℝ E) hK.measurableSet).lintegral_prod_left'
        (μ := volume.restrict (Icc (0 : ℝ) R))).aemeasurable
      (Filter.Eventually.of_forall fun x => lintegral_radialWeight_lt_top _ hR K x)).symm

end Measurable
end VolumePolynomials.ClippedConeVolume
end -- closes the original EOF section from source line 16
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/radial_slice_integral.lean -/

/- BEGIN SOURCE: volume_polynomials/radial_sector_decomposition.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Fixed radial sectors and actual volume decomposition

The sectors are truncated rays through the old facets. They cover every set
inside a fixed positive dilation of the old polytope and have pairwise null
overlaps. Each sector is integrated in its actual linear Haar frame.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.RadialSectorDecomposition

open HalfspacePyramids LinearFrame FacetAlmostEverywhere ClippedConeVolume

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def radialTruncation (R : ℝ) (A : Set E) : Set E :=
  (fun p : ℝ × E => p.1 • p.2) '' (Icc (0 : ℝ) R ×ˢ A)

theorem radialTruncation_compact (R : ℝ) {A : Set E} (hA : IsCompact A) :
    IsCompact (radialTruncation R A) :=
  (isCompact_Icc.prod hA).image (by fun_prop)

theorem smul_body_subset_sectors (l : ι → E →L[ℝ] ℝ)
    (hC : IsCompact (body l)) {R : ℝ} (hR : 0 ≤ R) :
    R • body l ⊆ (⋃ i, radialTruncation R (face l i)) ∪ {0} := by
  first
  | rintro x ⟨y, hy, rfl⟩
    by_cases hy0 : y = 0
    · right
      simp only [hy0, smul_zero, mem_singleton_iff]
    · obtain ⟨i, ⟨⟨r, q⟩, ⟨hr, hq⟩, hyq⟩⟩ :=
        mem_radialHull_face_of_ne_zero l hC hy hy0
      left
      apply mem_iUnion.mpr
      refine ⟨i, (R * r, q), ⟨⟨mul_nonneg hR hr.1, ?_⟩, hq⟩, ?_⟩
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 hR
      · change (R * r) • q = R • y
        have hyq' : r • q = y := hyq
        rw [mul_smul, hyq']

theorem radialTruncation_inter_subset_ker (l : ι → E →L[ℝ] ℝ)
    (R : ℝ) (i j : ι) :
    radialTruncation R (face l i) ∩ radialTruncation R (face l j) ⊆
      LinearMap.ker ((l i - l j).toLinearMap) := by
  first
  | rintro x ⟨⟨⟨r, a⟩, ⟨hr, ha⟩, hax⟩, ⟨⟨s, b⟩, ⟨hs, hb⟩, hbx⟩⟩
    have hi : l i x = r := by
      first
      | rw [← hax, map_smul, smul_eq_mul, ha.2, mul_one]
    have hj : l j x = s := by
      first
      | rw [← hbx, map_smul, smul_eq_mul, hb.2, mul_one]
    have hij : l i x ≤ s := by
      first
      | rw [← hbx, map_smul, smul_eq_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb.1 i) hs.1
    have hji : l j x ≤ r := by
      first
      | rw [← hax, map_smul, smul_eq_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha.1 j) hr.1
    change l i x - l j x = 0
    linarith

section Measure

variable [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem radialTruncation_faces_aedisjoint (l : ι → E →L[ℝ] ℝ)
    (hl : Function.Injective l) (R : ℝ) :
    Pairwise (fun i j => AEDisjoint volume
      (radialTruncation R (face l i)) (radialTruncation R (face l j))) := by
  first
  | intro i j hij
    have hker : LinearMap.ker ((l i - l j).toLinearMap) ≠ ⊤ := by
      first
      | intro htop
        apply hij
        apply hl
        ext x
        have hx : x ∈ LinearMap.ker ((l i - l j).toLinearMap) := by
          first
          | rw [htop]
            exact Submodule.mem_top
        change l i x - l j x = 0 at hx
        exact sub_eq_zero.mp hx
    exact measure_mono_null (radialTruncation_inter_subset_ker l R i j)
      (Measure.addHaar_submodule volume _ hker)

theorem realVolume_eq_sum_sector_intersections
    (l : ι → E →L[ℝ] ℝ) (hl : Function.Injective l)
    (hC : IsCompact (body l)) {R : ℝ} (hR : 0 ≤ R)
    {K : Set E} (hK : IsCompact K) (hKR : K ⊆ R • body l) :
    volume.real K = ∑ i, volume.real (K ∩ radialTruncation R (face l i)) := by
  first
  | classical
    let S : ι → Set E := fun i => K ∩ radialTruncation R (face l i)
    have hcover : K ⊆ (⋃ i, S i) ∪ {0} := by
      first
      | intro x hx
        rcases smul_body_subset_sectors l hC hR (hKR hx) with hi | hz
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hi
          exact Or.inl (mem_iUnion.mpr ⟨i, hx, hi⟩)
        · exact Or.inr hz
    have hvol : volume K = volume (⋃ i, S i) := by
      first
      | apply le_antisymm
        · calc
            volume K ≤ volume ((⋃ i, S i) ∪ {0}) := measure_mono hcover
            _ ≤ volume (⋃ i, S i) + volume ({0} : Set E) := measure_union_le _ _
            _ = _ := by simp
        · exact measure_mono (iUnion_subset fun i => inter_subset_left)
    have hcomp (i : ι) : IsCompact (S i) :=
      hK.inter (radialTruncation_compact R (face_compact l hC i))
    have hdis : Pairwise (fun i j => AEDisjoint volume (S i) (S j)) := by
      first
      | intro i j hij
        exact (radialTruncation_faces_aedisjoint l hl R hij).mono inter_subset_right inter_subset_right
    rw [measureReal_def, hvol]
    change volume.real (⋃ i, S i) = _
    simpa only [S, Finset.mem_univ, iUnion_true] using
      measureReal_biUnion_finset₀ (μ := volume) (s := Finset.univ) (f := S)
      (fun i _ j _ hij => hdis hij)
      (fun i _ => (hcomp i).measurableSet.nullMeasurableSet)
      (fun i _ => (hcomp i).measure_ne_top)

end Measure

section Frame

variable [FiniteDimensional ℝ E]

theorem frame_radialMap (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (y : LinearMap.ker l.toLinearMap) (r : ℝ) :
    continuousEquiv l v hv (r • (v + y.val)) = radialMap (r, y) := by
  first
  | apply Prod.ext
    · change l (r • (v + y.val)) = r
      simp [map_smul, map_add, hv, y.property]
    · apply Subtype.ext
      change r • (v + y.val) - l (r • (v + y.val)) • v = r • y.val
      have hy0 : l y.val = 0 := y.property
      simp only [map_smul, map_add, hv, hy0, mul_zero, add_zero, smul_eq_mul, mul_one,
        smul_add]
      abel

theorem radialMap_mem_frame_image_iff (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (y : LinearMap.ker l.toLinearMap) (r : ℝ) (K : Set E) :
    radialMap (r, y) ∈ continuousEquiv l v hv '' K ↔ r • (v + y.val) ∈ K := by
  first
  | rw [← frame_radialMap l v hv y r]
    constructor
    · rintro ⟨x, hx, heq⟩
      have hxq := (continuousEquiv l v hv).injective heq
      simpa only [hxq] using hx
    · intro hx
      exact ⟨r • (v + y.val), hx, rfl⟩

theorem image_sector_frame (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E)
    (hv : l i v = 1) (R : ℝ) :
    continuousEquiv (l i) v hv '' radialTruncation R (face l i) =
      radialMap '' (Icc (0 : ℝ) R ×ˢ facetBase l i v) := by
  first
  | ext z
    constructor
    · rintro ⟨x, ⟨⟨r, q⟩, ⟨hr, hq⟩, rfl⟩, rfl⟩
      refine ⟨(r, kernelPart (l i) v hv q), ⟨hr, ?_⟩, ?_⟩
      · have he : v + (q - v) = q := by abel
        change v + (q - l i q • v) ∈ body l
        simpa only [hq.2, one_smul, he] using hq.1
      · apply Prod.ext
        · change r = l i (r • q)
          simp only [map_smul, smul_eq_mul, hq.2, mul_one]
        · change r • kernelPart (l i) v hv q = kernelPart (l i) v hv (r • q)
          exact (map_smul (kernelPart (l i) v hv) r q).symm
    · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
      refine ⟨r • (v + y.val),
        ⟨(r, v + y.val), ⟨hr, facetBase_point_mem_face l i v hv hy⟩, rfl⟩, ?_⟩
      exact frame_radialMap (l i) v hv y r

theorem image_sector_intersection_frame
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    (R : ℝ) (K : Set E) :
    continuousEquiv (l i) v hv '' (K ∩ radialTruncation R (face l i)) =
      clippedCone R (facetBase l i v) (continuousEquiv (l i) v hv '' K) := by
  first
  | rw [Set.image_inter (continuousEquiv (l i) v hv).injective, image_sector_frame]
    exact Set.inter_comm _ _

end Frame
end VolumePolynomials.RadialSectorDecomposition
end -- closes the original EOF section from source line 16
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/radial_sector_decomposition.lean -/

/- BEGIN SOURCE: volume_polynomials/polytope_cone_first_variation.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # First variation on one fixed old facet cone

The moving body is the actual Minkowski sum. The proof uses the exact radial
endpoint off the lower-dimensional intersections, a uniform polynomial bound,
and dominated convergence. The support maximizer is an actual point of the
added compact body, whose existence follows from compactness.
-/

noncomputable section
open Set Filter MeasureTheory Module
open scoped Pointwise Topology BigOperators

-- The supplied kernel MeasureSpace determines its measurable-space structure.
-- Give that projection priority over the inherited ambient subtype instance.
attribute [local instance 1100] MeasureSpace.toMeasurableSpace

namespace VolumePolynomials.PolytopeConeFirstVariation

open HalfspacePyramids LinearFrame FacetAlmostEverywhere PolytopeRadialGeometry
open RadialSectorDecomposition ClippedConeVolume ConeDerivative

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

def movingFrame (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    (A : Set E) (t : ℝ) : Set (ℝ × LinearMap.ker (l i).toLinearMap) :=
  continuousEquiv (l i) v hv '' (body l + t • A)

theorem movingFrame_compact (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E)
    (hv : l i v = 1) (hS : IsCompact (body l)) {A : Set E} (hA : IsCompact A)
    (t : ℝ) : IsCompact (movingFrame l i v hv A t) :=
  (hS.add (hA.smul t)).image (continuousEquiv (l i) v hv).continuous

theorem radialSlice_moving_bounds
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA0 : (0 : E) ∈ A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ A, l i a ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / ((k + 1 : ℕ) : ℝ) ≤ radialSlice k (1 + C) (movingFrame l i v hv A t) y ∧
      radialSlice k (1 + C) (movingFrame l i v hv A t) y ≤
        (1 + t * C) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  first
  | have hq := facetBase_point_mem_face l i v hv hy
    constructor
    · simpa only [one_pow] using power_le_radialSlice_of_lower_bound k
        (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ 1 + C)
        (movingFrame l i v hv A t) y (by
          intro r hr hr1
          rw [movingFrame, radialMap_mem_frame_image_iff]
          exact body_subset_add_smul l hA0 t
            ((convex_body l).smul_mem_of_zero_mem (zero_mem_body l) hq.1 ⟨hr, hr1⟩))
    · apply radialSlice_le_power_of_upper_bound k (by positivity)
        (by nlinarith : 1 + t * C ≤ 1 + C)
      intro r hr hrK
      rw [movingFrame, radialMap_mem_frame_image_iff] at hrK
      rcases hrK with ⟨s, hs, z, ⟨a, ha, rfl⟩, heq⟩
      have he := congrArg (l i) heq
      simp only [map_add, map_smul, smul_eq_mul, hq.2, mul_one] at he
      have hb := mul_le_mul_of_nonneg_left (hbound a ha) ht
      linarith [hs i]

theorem radialSlice_moving_zero
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA0 : (0 : E) ∈ A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ A, l i a ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v) :
    radialSlice k (1 + C) (movingFrame l i v hv A 0) y = 1 / ((k + 1 : ℕ) : ℝ) := by
  first
  | have h := radialSlice_moving_bounds l i v hv hA0 hC hbound k hy (t := 0)
      le_rfl zero_le_one
    simp only [zero_mul, add_zero, one_pow] at h
    exact le_antisymm h.2 h.1

theorem radialSlice_moving_quotient_bound
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA0 : (0 : E) ∈ A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ A, l i a ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |(radialSlice k (1 + C) (movingFrame l i v hv A t) y -
        radialSlice k (1 + C) (movingFrame l i v hv A 0) y) / t| ≤ C * (1 + C) ^ k := by
  first
  | rw [radialSlice_moving_zero l i v hv hA0 hC hbound k hy]
    have hb := radialSlice_moving_bounds l i v hv hA0 hC hbound k hy ht.le ht1
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hb.1) ht.le)]
    calc
      (radialSlice k (1 + C) (movingFrame l i v hv A t) y - 1 / ((k + 1 : ℕ) : ℝ)) / t ≤
          ((1 + t * C) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) -
            1 / ((k + 1 : ℕ) : ℝ)) / t :=
        div_le_div_of_nonneg_right (sub_le_sub_right hb.2 _) ht.le
      _ = ((1 + t * C) ^ (k + 1) - 1) / (((k + 1 : ℕ) : ℝ) * t) := by ring
      _ ≤ _ := radialPower_quotient_bound k hC ht ht1

theorem tendsto_radialSlice_moving_quotient
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    {a : E} (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ A, l i x ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v)
    (hstrict : ∀ j, j ≠ i → l j (v + y.val) < 1) :
    Tendsto (fun t : ℝ =>
      (radialSlice k (1 + C) (movingFrame l i v hv A t) y -
        radialSlice k (1 + C) (movingFrame l i v hv A 0) y) / t)
      (𝓝[>] 0) (𝓝 (l i a)) := by
  first
  | have hc : 0 ≤ l i a := by simpa using hmax 0 hA0
    have hcC : l i a ≤ C := hbound a ha
    have hevent := (eventually_radial_mem_iff l i
      (facetBase_point_mem_face l i v hv hy) hstrict hA hA0 ha hmax).filter_mono
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds zero_lt_one)
    apply (tendsto_radialPower_quotient k (l i a)).congr'
    filter_upwards [hevent, self_mem_nhdsWithin, hlt] with t ht ht0 ht1
    change 0 < t at ht0
    have hlam : 0 ≤ 1 + t * l i a := by positivity
    have hlamR : 1 + t * l i a ≤ 1 + C := by nlinarith
    rw [radialSlice_moving_zero l i v hv hA0 hC hbound k hy,
      radialSlice_eq_power_of_interval k hlam hlamR (movingFrame l i v hv A t) y]
    intro r hr
    rw [movingFrame, radialMap_mem_frame_image_iff]
    exact ht r hr

section Measure

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The actual integral over one old facet has right derivative equal to its
support displacement times its actual lower-dimensional Haar measure. -/
theorem tendsto_facet_integral_quotient
    (l : ι → E →L[ℝ] ℝ) (hl : Function.Injective l) (hS : IsCompact (body l))
    (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    {a : E} (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ A, l i x ≤ C)
    [MeasureSpace (LinearMap.ker (l i).toLinearMap)]
    [BorelSpace (LinearMap.ker (l i).toLinearMap)]
    [Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l i).toLinearMap))] :
    Tendsto (fun t : ℝ =>
      ((∫ y in facetBase l i v, radialSlice (finrank ℝ (LinearMap.ker (l i).toLinearMap))
          (1 + C) (movingFrame l i v hv A t) y) -
        ∫ y in facetBase l i v, radialSlice (finrank ℝ (LinearMap.ker (l i).toLinearMap))
          (1 + C) (movingFrame l i v hv A 0) y) / t)
      (𝓝[>] 0) (𝓝 (l i a * volume.real (facetBase l i v))) := by
  first
  | let k := finrank ℝ (LinearMap.ker (l i).toLinearMap)
    let B := facetBase l i v
    let μ : Measure (LinearMap.ker (l i).toLinearMap) := volume.restrict B
    let F : ℝ → (LinearMap.ker (l i).toLinearMap) → ℝ :=
      fun t => radialSlice k (1 + C) (movingFrame l i v hv A t)
    have hB := facetBase_compact l hS i v hv
    letI : IsFiniteMeasure μ := ⟨by
      simpa only [μ, B, Measure.restrict_apply_univ] using hB.measure_lt_top⟩
    have hFi (t : ℝ) : Integrable (F t) μ :=
      integrableOn_radialSlice k (by positivity) hB
        (IsCompact.measurableSet (movingFrame_compact l i v hv hS hAcompact t))
    have hbound' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ y ∂μ,
        |(F t y - F 0 y) / t| ≤ C * (1 + C) ^ k := by
      first
      | have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
          Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds zero_lt_one)
        filter_upwards [self_mem_nhdsWithin, hlt] with t ht ht1
        filter_upwards [ae_restrict_mem hB.measurableSet] with y hy
        exact radialSlice_moving_quotient_bound l i v hv hA0 hC hbound k hy ht ht1.le
    have hlim : ∀ᵐ y ∂μ, Tendsto (fun t : ℝ => (F t y - F 0 y) / t)
        (𝓝[>] 0) (𝓝 (l i a)) := by
      first
      | filter_upwards [ae_restrict_mem hB.measurableSet,
          ae_strict_other_facets l hl hS i v hv volume] with y hy hstrict
        exact tendsto_radialSlice_moving_quotient l i v hv hA hA0 ha hmax hC hbound k hy hstrict
    have h := tendsto_integral_difference_quotient μ F (fun _ => l i a)
      (C * (1 + C) ^ k) (hFi 0) (Eventually.of_forall hFi) hbound' hlim
    simpa only [F, k, μ, B, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul, mul_comm] using h

end Measure
end VolumePolynomials.PolytopeConeFirstVariation
end -- closes the original EOF section from source line 16
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polytope_cone_first_variation.lean -/

/- BEGIN SOURCE: volume_polynomials/polytope_first_variation.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Actual first variation of a finite halfspace polytope

The derivative is proved by summing fixed old facet sectors. Each coefficient
is the actual Haar change-of-frame factor times the actual facet-base measure.
No mixed-volume formula, divergence theorem, or cancellation of moving facet
derivatives is assumed.
-/

noncomputable section
open Set Filter MeasureTheory Module
open scoped Pointwise Topology BigOperators

-- Keep the specified facet measures and their Borel structures on the same
-- measurable space when the facet is presented as an ambient subtype.
attribute [local instance 1100] MeasureSpace.toMeasurableSpace

namespace VolumePolynomials.PolytopeFirstVariation

open HalfspacePyramids LinearFrame FacetAlmostEverywhere PolytopeRadialGeometry
open RadialSectorDecomposition ClippedConeVolume PolytopeConeFirstVariation
open OAI.Paper092

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

section GivenFacetMeasures

variable (l : ι → E →L[ℝ] ℝ)
  [∀ i, MeasureSpace (LinearMap.ker (l i).toLinearMap)]
  [∀ i, BorelSpace (LinearMap.ker (l i).toLinearMap)]
  [∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l i).toLinearMap))]

def facetWeight (i : ι) (v : E) (hv : l i v = 1) : ℝ :=
  (volumeFactor (continuousEquiv (l i) v hv) : ℝ) * volume.real (facetBase l i v)

theorem facetWeight_nonneg (i : ι) (v : E) (hv : l i v = 1) :
    0 ≤ facetWeight l i v hv :=
  mul_nonneg (NNReal.coe_nonneg _) measureReal_nonneg

theorem realVolume_add_smul_translate (S A : Set E) (a : E) (t : ℝ) :
    volume.real (S + t • (({a} : Set E) + A)) = volume.real (S + t • A) := by
  first
  | rw [smul_add, Set.smul_set_singleton,
      show S + (({t • a} : Set E) + t • A) = ({t • a} : Set E) + (S + t • A) by ac_rfl,
      Set.singleton_add]
    simp only [measureReal_def, Set.image_add_left, measure_preimage_add]

theorem sector_volume_identity (hS : IsCompact (body l)) (i : ι)
    (v : E) (hv : l i v = 1) {A : Set E} (hA : IsCompact A)
    {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    volume.real ((body l + t • A) ∩ radialTruncation R (face l i)) =
      (volumeFactor (continuousEquiv (l i) v hv) : ℝ) *
        ∫ y in facetBase l i v, radialSlice (finrank ℝ (LinearMap.ker (l i).toLinearMap))
          R (movingFrame l i v hv A t) y := by
  first
  | rw [realVolume_eq_factor_mul_image (continuousEquiv (l i) v hv),
      image_sector_intersection_frame]
    change (volumeFactor (continuousEquiv (l i) v hv) : ℝ) *
      volume.real (clippedCone R (facetBase l i v) (movingFrame l i v hv A t)) = _
    rw [realVolume_clippedCone hR (facetBase_compact l hS i v hv)
      (IsCompact.isClosed (movingFrame_compact l i v hv hS hA t))]

theorem tendsto_sector_volume_quotient
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    {a : E} (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ A, l i x ≤ C) :
    Tendsto (fun t : ℝ =>
      (volume.real ((body l + t • A) ∩ radialTruncation (1 + C) (face l i)) -
        volume.real ((body l + (0 : ℝ) • A) ∩ radialTruncation (1 + C) (face l i))) / t)
      (𝓝[>] 0) (𝓝 (facetWeight l i v hv * l i a)) := by
  first
  | have h := Filter.Tendsto.const_mul
      (volumeFactor (continuousEquiv (l i) v hv) : ℝ)
      (tendsto_facet_integral_quotient l hl hS i v hv hAcompact hA hA0 ha hmax hC hbound)
    have heq : (volumeFactor (continuousEquiv (l i) v hv) : ℝ) *
        (l i a * volume.real (facetBase l i v)) = facetWeight l i v hv * l i a := by
      first
      | unfold facetWeight
        ring
    rw [heq] at h
    apply h.congr'
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [sector_volume_identity l hS i v hv hAcompact (by positivity) t,
        sector_volume_identity l hS i v hv hAcompact (by positivity) 0]
      ring

/-- First variation for any compact convex added set containing the origin.
All support values on the right are the actual suprema on that set. -/
theorem tendsto_volume_quotient_centered
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A) :
    Tendsto (fun t : ℝ => (volume.real (body l + t • A) - volume.real (body l)) / t)
      (𝓝[>] 0)
      (𝓝 (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))) := by
  first
  | classical
    obtain ⟨C, hC, hbound⟩ := exists_uniform_normal_bound l hAcompact
    choose a ha hsupp using fun i => SupportGeometry.exists_support hAcompact ⟨0, hA0⟩ (l i)
    have hmax (i : ι) (x : E) (hx : x ∈ A) : l i x ≤ l i (a i) := by
      first
      | rw [hsupp i]
        exact SupportGeometry.le_support hAcompact (l i) hx
    let f : ι → ℝ → ℝ := fun i t =>
      volume.real ((body l + t • A) ∩ radialTruncation (1 + C) (face l i))
    have hlim (i : ι) :
        Tendsto (fun t : ℝ => (f i t - f i 0) / t) (𝓝[>] 0)
          (𝓝 (facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))) := by
      first
      | rw [← hsupp i]
        exact tendsto_sector_volume_quotient l hl hS i (v i) (hv i) hAcompact hA hA0
          (ha i) (hmax i) hC (fun x hx => (le_abs_self _).trans (hbound i x hx))
    have hsum := tendsto_finsetSum Finset.univ (fun i _ => hlim i)
    have hdecomp {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
        volume.real (body l + t • A) = ∑ i, f i t := by
      first
      | apply realVolume_eq_sum_sector_intersections l hl hS (by positivity)
          (hS.add (hAcompact.smul t))
        intro x hx
        apply Iff.mpr (mem_smul_body_iff l (by positivity : 0 < 1 + C) x)
        have hx' := add_smul_subset_smul_body l hC ht
          (fun i a ha => (le_abs_self _).trans (hbound i a ha)) hx
        have hb := Iff.mp (mem_smul_body_iff l (by positivity : 0 < 1 + t * C) x) hx'
        intro i
        exact (hb i).trans (by nlinarith)
    have hzero : body l + (0 : ℝ) • A = body l := by
      first
      | rw [Set.zero_smul_set ⟨0, hA0⟩]
        simp
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds zero_lt_one)
    apply hsum.congr'
    filter_upwards [self_mem_nhdsWithin, hlt] with t ht ht1
    rw [hdecomp ht.le ht1.le, ← hzero, hdecomp le_rfl zero_le_one,
      ← Finset.sum_sub_distrib, Finset.sum_div]

/-- The balance identity follows from actual translation invariance applied to
the two oppositely oriented segments. It is not an assumed divergence theorem. -/
theorem facet_balance
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1) (a : E) :
    (∑ i, facetWeight l i (v i) (hv i) * l i a) = 0 := by
  first
  | have hp := tendsto_volume_quotient_centered l hl hS v hv
      (SupportGeometry.isCompact_segment (0 : E) a) (convex_segment (0 : E) a)
      (left_mem_segment ℝ (0 : E) a)
    have hm := tendsto_volume_quotient_centered l hl hS v hv
      (SupportGeometry.isCompact_segment (0 : E) (-a)) (convex_segment (0 : E) (-a))
      (left_mem_segment ℝ (0 : E) (-a))
    have htranslate : segment ℝ (0 : E) a = ({a} : Set E) + segment ℝ (0 : E) (-a) := by
      first
      | rw [Set.singleton_add]
        change segment ℝ (0 : E) a = a +ᵥ segment ℝ (0 : E) (-a)
        rw [vadd_segment]
        simp only [vadd_eq_add, add_zero, add_neg_cancel]
        exact segment_symm ℝ 0 a
    have hsame (t : ℝ) : volume.real (body l + t • segment ℝ (0 : E) a) =
        volume.real (body l + t • segment ℝ (0 : E) (-a)) := by
      first
      | rw [htranslate, realVolume_add_smul_translate]
    have heq := tendsto_nhds_unique hp (hm.congr' (Eventually.of_forall fun t => by
      dsimp only
      rw [hsame]))
    simp only [SupportGeometry.support_segment, map_zero, map_neg] at heq
    have hmax (x : ℝ) : max 0 x - max 0 (-x) = x := by
      first
      | by_cases hx : 0 ≤ x
        · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), sub_zero]
        · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
          rw [max_eq_left hx', max_eq_right (neg_nonneg.mpr hx'), zero_sub, neg_neg]
    calc
      (∑ i, facetWeight l i (v i) (hv i) * l i a) =
          ∑ i, facetWeight l i (v i) (hv i) * (max 0 (l i a) - max 0 (-l i a)) := by
        first
        | simp only [hmax]
      _ = (∑ i, facetWeight l i (v i) (hv i) * max 0 (l i a)) -
          ∑ i, facetWeight l i (v i) (hv i) * max 0 (-l i a) := by
        first
        | simp only [mul_sub, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr heq

/-- Full first variation for an arbitrary nonempty compact convex added set.
The support values and Haar facet weights retain their literal meanings. -/
theorem tendsto_volume_quotient
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    Tendsto (fun t : ℝ => (volume.real (body l + t • A) - volume.real (body l)) / t)
      (𝓝[>] 0)
      (𝓝 (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))) := by
  first
  | classical
    obtain ⟨a, ha⟩ := hAne
    let A' : Set E := ({-a} : Set E) + A
    have hA'compact : IsCompact A' := isCompact_singleton.add hAcompact
    have hA' : Convex ℝ A' := (convex_singleton (-a)).add hA
    have hA'0 : (0 : E) ∈ A' := ⟨-a, rfl, a, ha, neg_add_cancel a⟩
    have hsupp (i : ι) : SupportGeometry.support A' (l i) =
        -l i a + SupportGeometry.support A (l i) := by
      first
      | dsimp only [A']
        rw [SupportGeometry.support_add isCompact_singleton (singleton_nonempty _)
          hAcompact ⟨a, ha⟩]
        simp [SupportGeometry.support, map_neg]
    have h := tendsto_volume_quotient_centered l hl hS v hv hA'compact hA' hA'0
    have hsum : (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A' (l i)) =
        ∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i) := by
      first
      | simp_rw [hsupp, mul_add, mul_neg]
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, facet_balance l hl hS v hv a,
          neg_zero, zero_add]
    rw [hsum] at h
    apply h.congr'
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [show A' = ({-a} : Set E) + A from rfl, realVolume_add_smul_translate]

theorem hasDerivWithinAt_volume
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    HasDerivWithinAt (fun t : ℝ => volume.real (body l + t • A))
      (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i)) (Ioi 0) 0 := by
  first
  | apply (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mpr
    have hzero : body l + (0 : ℝ) • A = body l := by
      first
      | rw [Set.zero_smul_set hAne]
        simp
    change Tendsto (fun t : ℝ => slope (fun s : ℝ => volume.real (body l + s • A)) 0 t) _ _
    simpa only [slope_def_field, hzero, sub_zero] using
      tendsto_volume_quotient l hl hS v hv hAcompact hA hAne

end GivenFacetMeasures

/-- Canonical actual Haar measures on the facet kernels, so the final endpoint
has no unprovided family of lower-dimensional measures as a hypothesis. -/
def canonicalFacetWeight (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1) : ℝ :=
  letI : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
  letI : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
    fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
  facetWeight l i v hv

theorem canonicalFacetWeight_nonneg (l : ι → E →L[ℝ] ℝ)
    (i : ι) (v : E) (hv : l i v = 1) : 0 ≤ canonicalFacetWeight l i v hv := by
  first
  | letI : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
    letI : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
      fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
    exact facetWeight_nonneg l i v hv

theorem firstVariation_coefficient_mono (l : ι → E →L[ℝ] ℝ)
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A B : Set E} (hA : A.Nonempty) (hB : IsCompact B) (hAB : A ⊆ B) :
    (∑ i, canonicalFacetWeight l i (v i) (hv i) * SupportGeometry.support A (l i)) ≤
      ∑ i, canonicalFacetWeight l i (v i) (hv i) * SupportGeometry.support B (l i) := by
  first
  | apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (canonicalFacetWeight_nonneg l i (v i) (hv i))
    exact SupportGeometry.support_le hA (l i)
      (fun x hx => SupportGeometry.le_support hB (l i) (hAB hx))

theorem first_variation (l : ι → E →L[ℝ] ℝ)
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    HasDerivWithinAt (fun t : ℝ => volume.real (body l + t • A))
      (∑ i, canonicalFacetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))
      (Ioi 0) 0 := by
  first
  | letI : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
    letI : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
      fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
    exact hasDerivWithinAt_volume l hl hS v hv hAcompact hA hAne

end VolumePolynomials.PolytopeFirstVariation
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polytope_first_variation.lean -/

/- BEGIN SOURCE: volume_polynomials/polyhedral_support.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Finite halfspace systems and generic support heights

The exceptional support vectors form a finite union of proper linear
subspaces. Outside this union every feasible active system is independent,
and at an extreme point it is an actual coordinate system. This is the
linear-algebraic content of the simple-polytope perturbation argument in
Schneider, *Convex Bodies*, Lemmas 2.4.13--2.4.14.

No assertion about mixed volumes is assumed or encoded in these definitions.
-/

noncomputable section
open Set Filter Module
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def body (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) : Set E :=
  {x | ∀ i, l i x ≤ h i}

theorem body_convex (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    Convex ℝ (body l h) := by
  first
  | have he (i : ι) : (l i).toLinearMap ⁻¹' Iic (h i) = {x : E | l i x ≤ h i} := by
      ext x
      simp only [mem_preimage, mem_Iic, ContinuousLinearMap.coe_coe, mem_ofPred_eq]
    simpa only [body, Set.ofPred_forall, he] using
      (convex_iInter fun i => (convex_Iic (h i)).linear_preimage (l i).toLinearMap)

theorem body_isClosed (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    IsClosed (body l h) := by
  first
  | simpa only [body, Set.ofPred_forall] using
      (isClosed_iInter fun i => isClosed_le (l i).continuous (continuous_const (y := h i)))

def restriction (s : Finset ι) : (ι → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun h i := h i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluation (l : ι → E →L[ℝ] ℝ) (s : Finset ι) : E →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi (fun i : s => (l i).toLinearMap)

@[simp] theorem restriction_apply (s : Finset ι) (h : ι → ℝ) (i : s) :
    restriction s h i = h i := rfl

@[simp] theorem evaluation_apply (l : ι → E →L[ℝ] ℝ)
    (s : Finset ι) (x : E) (i : s) : evaluation l s x i = l i x := rfl

theorem restriction_surjective (s : Finset ι) : Function.Surjective (restriction s) := by
  first
  | intro r
    refine ⟨fun i => if hi : i ∈ s then r ⟨i, hi⟩ else 0, ?_⟩
    funext i
    simp only [restriction_apply, dif_pos i.property]

/-- Heights on `s` that are jointly attained by some point of the ambient
space. If the active equations are dependent, this is a proper subspace. -/
def compatibleHeights (l : ι → E →L[ℝ] ℝ) (s : Finset ι) :
    Submodule ℝ (ι → ℝ) := (evaluation l s).range.comap (restriction s)

theorem mem_compatibleHeights (l : ι → E →L[ℝ] ℝ) (s : Finset ι) (h : ι → ℝ) :
    h ∈ compatibleHeights l s ↔ ∃ x : E, ∀ i ∈ s, l i x = h i := by
  first
  | constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => congrFun hx ⟨i, hi⟩⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, funext fun i => hx i i.property⟩

theorem compatibleHeights_ne_top (l : ι → E →L[ℝ] ℝ) (s : Finset ι)
    (hs : ¬ Function.Surjective (evaluation l s)) : compatibleHeights l s ≠ ⊤ := by
  first
  | intro heq
    apply hs
    intro r
    obtain ⟨h, hh⟩ := restriction_surjective s r
    have hm : h ∈ compatibleHeights l s := by rw [heq]; trivial
    obtain ⟨x, hx⟩ := hm
    exact ⟨x, hx.trans hh⟩

def Generic (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) : Prop :=
  ∀ s : Finset ι, h ∈ compatibleHeights l s →
    Function.Surjective (evaluation l s)

open scoped Classical in
theorem generic_eq_iInter (l : ι → E →L[ℝ] ℝ) :
    {h | Generic l h} = ⋂ s : Finset ι,
      if Function.Surjective (evaluation l s) then Set.univ
      else (compatibleHeights l s : Set (ι → ℝ))ᶜ := by
  first
  | classical
    ext h
    simp only [Generic, mem_setOf_eq, mem_iInter]
    apply forall_congr'
    intro s
    by_cases hs : Function.Surjective (evaluation l s) <;> simp [hs]

theorem isOpen_generic (l : ι → E →L[ℝ] ℝ) : IsOpen {h | Generic l h} := by
  first
  | classical
    rw [generic_eq_iInter]
    apply isOpen_iInter_of_finite
    intro s
    split_ifs
    · exact isOpen_univ
    · exact (compatibleHeights l s).closed_of_finiteDimensional.isOpen_compl

/-- Generic support vectors occur in every nonempty open subset of the full
space of heights; no restriction of the number of facets is imposed. -/
theorem dense_generic (l : ι → E →L[ℝ] ℝ) : Dense {h | Generic l h} := by
  first
  | classical
    rw [generic_eq_iInter]
    apply dense_iInter_of_isOpen
    · intro s
      split_ifs
      · exact isOpen_univ
      · exact (compatibleHeights l s).closed_of_finiteDimensional.isOpen_compl
    · intro s
      split_ifs with hs
      · exact dense_univ
      · apply interior_eq_empty_iff_dense_compl.mp
        apply Set.not_nonempty_iff_eq_empty.mp
        intro hi
        exact compatibleHeights_ne_top l s hs
          ((compatibleHeights l s).eq_top_of_nonempty_interior' hi)

def active (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (x : E) : Finset ι :=
  Finset.univ.filter fun i => l i x = h i

@[simp] theorem mem_active (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (x : E) (i : ι) :
    i ∈ active l h x ↔ l i x = h i := by simp [active]

/-- A point with the same active equalities as an extreme point must equal
that extreme point. The proof uses a two-sided sufficiently small segment. -/
theorem extreme_active_unique (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    {x y : E} (hx : x ∈ (body l h).extremePoints ℝ)
    (hy : ∀ i, l i x = h i → l i y = h i) : y = x := by
  first
  | have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
        l i x < h i → l i (x + t • (y - x)) < h i := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases hi : l i x < h i
      · have ht : ∀ᶠ t : ℝ in 𝓝 0, l i (x + t • (y - x)) < h i :=
          (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hi)
        filter_upwards [ht] with t ht
        exact fun _ => ht
      · exact Filter.Eventually.of_forall fun _ hi' => (hi hi').elim
    obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
    have hpert (t : ℝ) (ht : dist t 0 < ε) : x + t • (y - x) ∈ body l h := by
      intro i
      rcases (hx.1 i).lt_or_eq with hi | hi
      · exact (hsmall ht i hi).le
      · simp only [map_add, map_smul, map_sub, smul_eq_mul, hi, hy i hi,
          sub_self, mul_zero, add_zero, le_refl]
    have hp : dist (ε / 2) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hm : dist (-(ε / 2)) 0 < ε := by simpa using hp
    have he := hx.2 (hpert (ε / 2) hp)
      (show x - (ε / 2) • (y - x) ∈ body l h by
        simpa only [neg_smul, ← sub_eq_add_neg] using hpert (-(ε / 2)) hm)
      (mem_openSegment_add_sub (𝕜 := ℝ) x ((ε / 2) • (y - x)))
    have hz : (ε / 2) • (y - x) = 0 := add_left_cancel (he.trans (add_zero x).symm)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (ne_of_gt (half_pos hε)))

theorem active_evaluation_injective (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    Function.Injective (evaluation l (active l h v)) := by
  first
  | intro x y hxy
    have hz : v + (x - y) = v := by
      apply extreme_active_unique l h hv
      intro i hi
      have he : l i x = l i y := congrFun hxy ⟨i, (mem_active l h v i).mpr hi⟩
      simp [map_add, map_sub, hi, he]
    have hzero : x - y = 0 := add_left_cancel (hz.trans (add_zero v).symm)
    exact sub_eq_zero.mp hzero

theorem active_evaluation_bijective (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    Function.Bijective (evaluation l (active l h v)) := by
  first
  | refine ⟨active_evaluation_injective l h hv, hg (active l h v) ?_⟩
    exact (mem_compatibleHeights l _ h).mpr ⟨v, fun i hi => (mem_active l h v i).mp hi⟩

/-- The finite type of sets of normals that give an ambient coordinate system. -/
def BasisIndex (l : ι → E →L[ℝ] ℝ) :=
  {s : Finset ι // Function.Bijective (evaluation l s)}

instance basisIndex_fintype (l : ι → E →L[ℝ] ℝ) : Fintype (BasisIndex l) := by
  classical
  change Fintype {s : Finset ι // Function.Bijective (evaluation l s)}
  exact Fintype.ofFinite _

def coordinates (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) : E ≃L[ℝ] (b.val → ℝ) :=
  (LinearEquiv.ofBijective (evaluation l b.val) b.property).toContinuousLinearEquiv

@[simp] theorem coordinates_apply (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (x : E) (i : b.val) : coordinates l b x i = l i x := rfl

def vertexMap (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) : (ι → ℝ) →L[ℝ] E :=
  ((coordinates l b).symm.toLinearMap.comp (restriction b.val)).toContinuousLinearMap

@[simp] theorem vertexMap_active (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (h : ι → ℝ) (i : b.val) : l i (vertexMap l b h) = h i := by
  first
  | change (coordinates l b ((coordinates l b).symm (restriction b.val h))) i = h i
    simp only [ContinuousLinearEquiv.apply_symm_apply, restriction_apply]

theorem vertexMap_unique (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (h : ι → ℝ) {x : E} (hx : ∀ i ∈ b.val, l i x = h i) :
    vertexMap l b h = x := by
  first
  | apply (coordinates l b).injective
    funext i
    exact (vertexMap_active l b h i).trans (hx i i.property).symm

theorem extreme_eq_vertexMap (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    ∃ b : BasisIndex l, vertexMap l b h = v := by
  first
  | refine ⟨⟨active l h v, active_evaluation_bijective l h hg hv⟩, ?_⟩
    exact vertexMap_unique l _ h (fun i hi => (mem_active l h v i).mp hi)

theorem vertexMap_mem_extremePoints (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (h : ι → ℝ) (hv : vertexMap l b h ∈ body l h) :
    vertexMap l b h ∈ (body l h).extremePoints ℝ := by
  first
  | refine ⟨hv, ?_⟩
    intro x hx y hy hseg
    apply (coordinates l b).injective
    funext i
    have he : IsExposed ℝ (body l h) ((l i).toExposed (body l h)) :=
      ContinuousLinearMap.toExposed.isExposed
    have hve : vertexMap l b h ∈ (l i).toExposed (body l h) := by
      refine ⟨hv, fun z hz => ?_⟩
      rw [vertexMap_active]
      exact hz i
    have hxe := he.isExtreme.left_mem_of_mem_openSegment hx hy hve hseg
    have hmax := hxe.2 (vertexMap l b h) hv
    rw [vertexMap_active] at hmax
    exact (le_antisymm (hx i) hmax).trans (vertexMap_active l b h i).symm

theorem finite_extremePoints (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    ((body l h).extremePoints ℝ).Finite := by
  first
  | have hinj : Set.InjOn (active l h) ((body l h).extremePoints ℝ) := by
      intro x hx y _ hxy
      apply (extreme_active_unique l h hx ?_).symm
      intro i hi
      have hm := (mem_active l h x i).mpr hi
      rw [hxy] at hm
      exact (mem_active l h y i).mp hm
    exact (Set.toFinite (Set.univ : Set (Finset ι))).of_injOn
      (fun _ _ => Set.mem_univ _) hinj

theorem body_eq_convexHull_extremePoints (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hc : IsCompact (body l h)) :
    body l h = convexHull ℝ ((body l h).extremePoints ℝ) := by
  first
  | have he := closure_convexHull_extremePoints hc (body_convex l h)
    rw [(finite_extremePoints l h).isClosed_convexHull ℝ |>.closure_eq] at he
    exact he.symm

theorem generic_active_card (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    (active l h v).card = finrank ℝ E := by
  first
  | let b : BasisIndex l := ⟨active l h v, active_evaluation_bijective l h hg hv⟩
    have he := (coordinates l b).toLinearEquiv.finrank_eq
    simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe] using he.symm

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 25
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polyhedral_support.lean -/

/- BEGIN SOURCE: volume_polynomials/facet_weight_pyramid.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# First variation in fixed, unnormalized facet coordinates

The normalization is justified through actual pyramid volumes. For a facet
at normalized height one, its first-variation weight is the ambient dimension
times its radial pyramid volume. Computing that same pyramid in a fixed
unnormalized frame multiplies the fixed facet weight by its height. The
inverse height in the support function cancels it. Thus no identification of
different kernel measures is assumed or hidden in a change of coordinates.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

-- Let the explicitly supplied kernel measure choose its Borel measurable
-- structure before the generic measurable-space instance for a subtype.
attribute [local instance 1100] MeasureSpace.toMeasurableSpace

namespace VolumePolynomials.FacetWeightPyramid

open HalfspacePyramids LinearFrame FacetAlmostEverywhere PolytopeFirstVariation
open OAI.Paper092

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem facetWeight_eq_dimension_mul_pyramid
    (l : ι → E →L[ℝ] ℝ)
    [∀ i, MeasureSpace (LinearMap.ker (l i).toLinearMap)]
    [∀ i, BorelSpace (LinearMap.ker (l i).toLinearMap)]
    [∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l i).toLinearMap))]
    (hS : IsCompact (body l)) (i : ι) (v : E) (hv : l i v = 1) :
    facetWeight l i v hv = (finrank ℝ E : ℝ) *
      volume.real (PyramidVolume.radialHull (face l i)) := by
  first
  | have he := PyramidVolume.realVolume_radialHull_of_equiv
      (continuousEquiv (l i) v hv) (face_compact l hS i)
      (fun x hx => (show l i x = 1 from hx.2))
    rw [← facetBase_eq_image l i v hv, abs_one, mul_one,
      finrank_kernel_add_one (l i) v hv] at he
    have hd : (finrank ℝ E : ℝ) ≠ 0 := by
      first
      | have hn : finrank ℝ E ≠ 0 := by
          rw [← finrank_kernel_add_one (l i) v hv]
          omega
        exact_mod_cast hn
    rw [he, facetWeight]
    field_simp [hd]

theorem canonicalFacetWeight_eq_dimension_mul_pyramid
    (l : ι → E →L[ℝ] ℝ) (hS : IsCompact (body l))
    (i : ι) (v : E) (hv : l i v = 1) :
    canonicalFacetWeight l i v hv = (finrank ℝ E : ℝ) *
      volume.real (PyramidVolume.radialHull (face l i)) := by
  first
  | letI : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
    letI : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
      fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
    exact facetWeight_eq_dimension_mul_pyramid l hS i v hv

def normalized (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (i : ι) : E →L[ℝ] ℝ :=
  (h i)⁻¹ • u i

def fixedFace (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (i : ι) : Set E :=
  {x | x ∈ PolyhedralSupport.body u h ∧ u i x = h i}

theorem normalized_body (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) : body (normalized u h) = PolyhedralSupport.body u h := by
  first
  | ext x
    apply forall_congr'
    intro i
    change (h i)⁻¹ * u i x ≤ 1 ↔ u i x ≤ h i
    rw [← div_eq_inv_mul, div_le_one (hp i)]

theorem normalized_face (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (i : ι) : face (normalized u h) i = fixedFace u h i := by
  first
  | ext x
    change (x ∈ body (normalized u h) ∧ (h i)⁻¹ * u i x = 1) ↔ _
    rw [normalized_body u h hp, ← div_eq_inv_mul, div_eq_one_iff_eq (hp i).ne']
    rfl

theorem normalized_injective (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i)
    (hrel : ∀ i j {c : ℝ}, 0 < c → u i = c • u j → i = j) :
    Function.Injective (normalized u h) := by
  first
  | intro i j hij
    apply hrel i j (div_pos (hp i) (hp j))
    have he := congrArg (fun f : E →L[ℝ] ℝ => h i • f) hij
    simpa only [normalized, smul_smul, mul_inv_cancel₀ (hp i).ne', one_smul,
      div_eq_mul_inv] using he

theorem normalized_unit (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (i : ι) (v : E) (hv : u i v = 1) :
    normalized u h i (h i • v) = 1 := by
  first
  | simp only [normalized, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul,
      hv, mul_one, inv_mul_cancel₀ (hp i).ne', mul_inv_cancel₀ (hp i).ne']

section FixedMeasures

variable (u : ι → E →L[ℝ] ℝ)
  [∀ i, MeasureSpace (LinearMap.ker (u i).toLinearMap)]
  [∀ i, BorelSpace (LinearMap.ker (u i).toLinearMap)]
  [∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (u i).toLinearMap))]

def fixedFacetBase (h : ι → ℝ) (i : ι) (v : E) (hv : u i v = 1) :
    Set (LinearMap.ker (u i).toLinearMap) :=
  Prod.snd '' (continuousEquiv (u i) v hv '' fixedFace u h i)

def fixedFacetWeight (h : ι → ℝ) (i : ι) (v : E) (hv : u i v = 1) : ℝ :=
  (volumeFactor (continuousEquiv (u i) v hv) : ℝ) * volume.real (fixedFacetBase u h i v hv)

theorem dimension_mul_pyramid_eq_height_mul_weight
    (h : ι → ℝ) (hp : ∀ i, 0 < h i) (hS : IsCompact (PolyhedralSupport.body u h))
    (i : ι) (v : E) (hv : u i v = 1) :
    (finrank ℝ E : ℝ) * volume.real (PyramidVolume.radialHull (fixedFace u h i)) =
      h i * fixedFacetWeight u h i v hv := by
  first
  | have hface : IsCompact (fixedFace u h i) :=
      hS.inter_right (isClosed_eq (u i).continuous continuous_const)
    have he := PyramidVolume.realVolume_radialHull_of_equiv
      (continuousEquiv (u i) v hv) hface (fun x hx => hx.2)
    rw [abs_of_pos (hp i), finrank_kernel_add_one (u i) v hv] at he
    have hd : (finrank ℝ E : ℝ) ≠ 0 := by
      first
      | have hn : finrank ℝ E ≠ 0 := by
          rw [← finrank_kernel_add_one (u i) v hv]
          omega
        exact_mod_cast hn
    rw [he, fixedFacetWeight, fixedFacetBase]
    field_simp [hd]

theorem normalized_weight_mul_support (h : ι → ℝ) (hp : ∀ i, 0 < h i)
    (hS : IsCompact (PolyhedralSupport.body u h)) (i : ι) (v : E) (hv : u i v = 1)
    (A : Set E) :
    canonicalFacetWeight (normalized u h) i (h i • v) (normalized_unit u h hp i v hv) *
      SupportGeometry.support A (normalized u h i) =
        fixedFacetWeight u h i v hv * SupportGeometry.support A (u i) := by
  first
  | have hSn : IsCompact (body (normalized u h)) := by rwa [normalized_body u h hp]
    rw [canonicalFacetWeight_eq_dimension_mul_pyramid (normalized u h) hSn,
      normalized_face u h hp,
      dimension_mul_pyramid_eq_height_mul_weight u h hp hS i v hv]
    have hs : SupportGeometry.support A (normalized u h i) =
        (h i)⁻¹ * SupportGeometry.support A (u i) := by
      first
      | unfold SupportGeometry.support normalized
        rw [show ((h i)⁻¹ • u i) '' A = (h i)⁻¹ • (u i '' A) by
          ext y; simp only [Set.mem_image, Set.mem_smul_set, ContinuousLinearMap.smul_apply];
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨u i x, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩]
        simpa only [smul_eq_mul] using
          Real.sSup_smul_of_nonneg (inv_nonneg.mpr (hp i).le) (u i '' A)
    rw [hs]
    field_simp [(hp i).ne']

/-- First variation with arbitrary positive heights and fixed lower-dimensional
kernel spaces. Every weight is a literal frame factor times a literal facet
measure, so it is suitable for exact coefficient comparison. -/
theorem first_variation_fixed_heights
    (h : ι → ℝ) (hp : ∀ i, 0 < h i)
    (hrel : ∀ i j {c : ℝ}, 0 < c → u i = c • u j → i = j)
    (hS : IsCompact (PolyhedralSupport.body u h))
    (v : ι → E) (hv : ∀ i, u i (v i) = 1)
    {A : Set E} (hAc : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    HasDerivWithinAt (fun t : ℝ => volume.real (PolyhedralSupport.body u h + t • A))
      (∑ i, fixedFacetWeight u h i (v i) (hv i) * SupportGeometry.support A (u i))
      (Ioi 0) 0 := by
  first
  | have hSn : IsCompact (body (normalized u h)) := by rwa [normalized_body u h hp]
    have hd := PolytopeFirstVariation.first_variation (normalized u h)
      (normalized_injective u h hp hrel) hSn (fun i => h i • v i)
      (fun i => normalized_unit u h hp i (v i) (hv i)) hAc hA hAne
    rw [normalized_body u h hp] at hd
    have he : (∑ i, canonicalFacetWeight (normalized u h) i (h i • v i)
        (normalized_unit u h hp i (v i) (hv i)) * SupportGeometry.support A (normalized u h i)) =
        ∑ i, fixedFacetWeight u h i (v i) (hv i) * SupportGeometry.support A (u i) :=
      Finset.sum_congr rfl (fun i _ => normalized_weight_mul_support u h hp hS i (v i) (hv i) A)
    rw [he] at hd
    exact hd

end FixedMeasures
end VolumePolynomials.FacetWeightPyramid
end -- closes the original EOF section from source line 22
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/facet_weight_pyramid.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_facet_identity.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The mixed-facet identity from genuine first variation

The first-variable coefficient is identified on the entire positive orthant,
then its squarefree coefficient is extracted. Lower-dimensional coefficient
nonnegativity comes from the proved volume-polynomial theorem, not from
pointwise comparison of unrelated polynomials.
-/

noncomputable section
open Set Filter MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise Topology

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092
open LinearFrame FacetWeightPyramid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def facetFrameFactor (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) : ℝ :=
  letI : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
  letI : Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
    kernelMeasure_isAddHaarMeasure l
  volumeFactor (continuousEquiv l v hv)

theorem facetFrameFactor_nonneg (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    0 ≤ facetFrameFactor l v hv := by
  first
  | letI : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
    letI : Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
      kernelMeasure_isAddHaarMeasure l
    exact NNReal.coe_nonneg _

def facetDerivativePolynomial {n : ℕ} (K : Fin n → ConvexBody E)
    (D : FixedFacets (fun j => (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1) (A : ConvexBody E) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, C (facetFrameFactor (D.normal i) (v i) (hv i) *
      SupportGeometry.support (A : Set E) (D.normal i)) *
    volumePolynomial (kernelMeasure (D.normal i))
      (fun j => kernelBody (K j) (D.normal i) (v i) (hv i))

theorem firstVariableCoefficient_eq_facetPolynomial {n : ℕ}
    (K : Fin n → ConvexBody E) (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1) (A : ConvexBody E) :
    firstVariableCoefficient (volumePolynomial volume (Fin.cons A K)) =
      facetDerivativePolynomial K D v hv A := by
  first
  | classical
    letI : ∀ i, MeasureSpace (LinearMap.ker (D.normal i).toLinearMap) :=
      fun i => ⟨kernelMeasure (D.normal i)⟩
    letI : ∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (D.normal i).toLinearMap)) :=
      fun i => kernelMeasure_isAddHaarMeasure (D.normal i)
    apply MvPolynomial.funext_set (fun _ => Ioi (0 : ℝ)) (fun _ => Ioi_infinite 0)
    intro t ht'
    have ht : ∀ j, 0 < t j := fun j => ht' j (mem_univ j)
    have hp : ∀ i, 0 < D.height t i :=
      D.height_pos (fun j => (K j).isCompact) h0 hint t ht
    have hbody : PolyhedralSupport.body D.normal (D.height t) =
        (↑(∑ j, t j • K j) : Set E) := by
      first
      | rw [coe_sum_body]
        exact (D.body_eq t ht).symm
    have hS : IsCompact (PolyhedralSupport.body D.normal (D.height t)) := by
      first
      | rw [hbody]
        exact (∑ j, t j • K j).isCompact
    have hface (i : Fin D.count) : fixedFace D.normal (D.height t) i =
        (D.normal i).toExposed (∑ j, t j • (K j : Set E)) := by
      first
      | have hc : IsCompact (∑ j, t j • (K j : Set E)) := by
          simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).isCompact
        have hn : (∑ j, t j • (K j : Set E)).Nonempty := by
          simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).nonempty
        rw [exposed_eq_support_level hc hn,
          ← D.height_eq_support (fun j => (K j).isCompact) (fun j => (K j).nonempty) t ht i]
        unfold fixedFace
        rw [hbody, coe_sum_body]
        rfl
    have hbase (i : Fin D.count) : fixedFacetBase D.normal (D.height t) i (v i) (hv i) =
        (↑(∑ j, t j • kernelBody (K j) (D.normal i) (v i) (hv i)) :
          Set (LinearMap.ker (D.normal i).toLinearMap)) := by
      first
      | rw [fixedFacetBase, hface, image_exposed_positive_sum K _ _ _ t ht]
    have hd := first_variation_fixed_heights D.normal (D.height t) hp
      D.positive_ray_injective hS v hv A.isCompact A.convex A.nonempty
    rw [hbody] at hd
    have he := eval_firstVariableCoefficient_eq_of_volume_derivative volume A K t
      (fun j => (ht j).le) hd
    rw [he]
    simp only [facetDerivativePolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
      MvPolynomial.eval_C]
    apply Finset.sum_congr rfl
    intro i hi
    rw [volumePolynomial_eval (kernelMeasure (D.normal i)) _ t (fun j => (ht j).le)]
    rw [fixedFacetWeight, hbase]
    let q : ℝ := (kernelMeasure (D.normal i)).real
      (↑(∑ j, t j • kernelBody (K j) (D.normal i) (v i) (hv i)) :
        Set (LinearMap.ker (D.normal i).toLinearMap))
    change (facetFrameFactor (D.normal i) (v i) (hv i) * q) *
        SupportGeometry.support (A : Set E) (D.normal i) =
      (facetFrameFactor (D.normal i) (v i) (hv i) *
        SupportGeometry.support (A : Set E) (D.normal i)) * q
    ring

/-- The genuine mixed-facet identity. The `(n+1)` factor is the exact factorial
normalization in the definition of mixed volume. -/
theorem mixedVolume_facet_identity {n : ℕ}
    (K : Fin n → ConvexBody E) (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1) (A : ConvexBody E) :
    ((n + 1 : ℕ) : ℝ) * mixedVolume volume (Fin.cons A K) =
      ∑ i, facetFrameFactor (D.normal i) (v i) (hv i) *
        SupportGeometry.support (A : Set E) (D.normal i) *
        mixedVolume (kernelMeasure (D.normal i))
          (fun j => kernelBody (K j) (D.normal i) (v i) (hv i)) := by
  first
  | classical
    have hc := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff (squarefreeExponent n))
      (firstVariableCoefficient_eq_facetPolynomial K D h0 hint v hv A)
    simp only [firstVariableCoefficient_squarefree, facetDerivativePolynomial,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hc
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    calc
      ((n + 1 : ℕ) : ℝ) * mixedVolume volume (Fin.cons A K) =
          (volumePolynomial volume (Fin.cons A K)).coeff (squarefreeExponent (n + 1)) /
            (n.factorial : ℝ) := by
        first
        | rw [mixedVolume, Nat.factorial_succ, Nat.cast_mul]
          field_simp [hn, hn1]
      _ = (∑ i, facetFrameFactor (D.normal i) (v i) (hv i) *
          SupportGeometry.support (A : Set E) (D.normal i) *
          (volumePolynomial (kernelMeasure (D.normal i))
            (fun j => kernelBody (K j) (D.normal i) (v i) (hv i))).coeff
              (squarefreeExponent n)) / (n.factorial : ℝ) := congrArg (fun x => x / _) hc
      _ = _ := by
        first
        | rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          unfold mixedVolume
          ring

/-- Monotonicity in the first argument, for a finite background facet family.
Nonnegativity is coefficientwise on the lower-dimensional volume polynomials. -/
theorem mixedVolume_mono_first_of_fixedFacets {n : ℕ}
    (K : Fin n → ConvexBody E) (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1)
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume volume (Fin.cons A K) ≤ mixedVolume volume (Fin.cons B K) := by
  first
  | apply Iff.mp (mul_le_mul_iff_right₀ (by positivity : 0 < ((n + 1 : ℕ) : ℝ)))
    rw [mixedVolume_facet_identity K D h0 hint v hv A,
      mixedVolume_facet_identity K D h0 hint v hv B]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right
    · apply mul_le_mul_of_nonneg_left _ (facetFrameFactor_nonneg _ _ _)
      exact SupportGeometry.support_le A.nonempty (D.normal i)
        (fun x hx => SupportGeometry.le_support B.isCompact (D.normal i) (hAB hx))
    · exact mixedVolume_nonnegative (kernelMeasure (D.normal i)) _

theorem mixedVolume_mono_first_of_finite_polytopes {n : ℕ}
    (K : Fin n → ConvexBody E) (hK : ∀ j, IsFiniteHull (K j : Set E))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume volume (Fin.cons A K) ≤ mixedVolume volume (Fin.cons B K) := by
  first
  | classical
    obtain ⟨D⟩ := exists_fixedFacets (fun j => (K j : Set E)) hK
      (fun j => (K j).nonempty) ⟨0, hint⟩
    choose v hv using fun i => LinearFrame.exists_unit_value (D.normal i) (D.normal_ne_zero i)
    exact mixedVolume_mono_first_of_fixedFacets K D h0 hint v hv A B hAB

end VolumePolynomials.PolytopeGeometry
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_facet_identity.lean -/

/- BEGIN SOURCE: volume_polynomials/polynomial_merge_coefficient.lean -/
section


@[expose] public section
set_option autoImplicit false
noncomputable section

/-!
# Squarefree coefficients when two variables are identified

Identifying a new variable with one old variable has exactly two preimages
over the squarefree exponent. The resulting coefficient identity supplies
the algebraic additivity step for actual mixed volume.
-/

open MvPolynomial
open scoped BigOperators

namespace VolumePolynomials

theorem coeff_rename_two_preimages {σ τ : Type*}
    (f : σ → τ) (a b : σ →₀ ℕ) (e : τ →₀ ℕ) (hab : a ≠ b)
    (hfiber : ∀ u : σ →₀ ℕ, u.mapDomain f = e ↔ u = a ∨ u = b)
    (p : MvPolynomial σ ℝ) :
    (MvPolynomial.rename f p).coeff e = p.coeff a + p.coeff b := by
  first
  | classical
    induction p using MvPolynomial.induction_on' with
    | monomial u r =>
        simp only [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, hfiber]
        by_cases ha : u = a
        · subst u
          simp [hab]
        · by_cases hb : u = b
          · subst u
            simp [ha]
          · simp [ha, hb]
    | add p q hp hq =>
        simp only [map_add, MvPolynomial.coeff_add, hp, hq]
        ring

def mergeIndex {d : ℕ} (i : Fin d) : Fin (d + 1) → Fin d := Fin.cases i id

def oldSquarefreeLift (d : ℕ) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons 0 (fun _ : Fin d => 1))

def newSquarefreeLift {d : ℕ} (i : Fin d) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons 1 (fun j : Fin d => if j = i then 0 else 1))

@[simp] theorem oldSquarefreeLift_zero (d : ℕ) : oldSquarefreeLift d 0 = 0 := by
  first
  | simp [oldSquarefreeLift]

@[simp] theorem oldSquarefreeLift_succ {d : ℕ} (j : Fin d) :
    oldSquarefreeLift d j.succ = 1 := by simp [oldSquarefreeLift]

@[simp] theorem newSquarefreeLift_zero {d : ℕ} (i : Fin d) : newSquarefreeLift i 0 = 1 := by
  first
  | simp [newSquarefreeLift]

@[simp] theorem newSquarefreeLift_succ {d : ℕ} (i j : Fin d) :
    newSquarefreeLift i j.succ = if j = i then 0 else 1 := by simp [newSquarefreeLift]

theorem mapDomain_mergeIndex_apply {d : ℕ} (i j : Fin d) (u : Fin (d + 1) →₀ ℕ) :
    u.mapDomain (mergeIndex i) j = (if i = j then u 0 else 0) + u j.succ := by
  first
  | classical
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
      Fin.sum_univ_succ]
    simp [mergeIndex, Finsupp.single_apply, eq_comm]

theorem mergeIndex_squarefree_fiber {d : ℕ} (i : Fin d) (u : Fin (d + 1) →₀ ℕ) :
    u.mapDomain (mergeIndex i) = squarefreeExponent d ↔
      u = oldSquarefreeLift d ∨ u = newSquarefreeLift i := by
  first
  | constructor
    · intro h
      have hsum : u 0 + u i.succ = 1 := by
        first
        | have hi := congrArg (fun v : Fin d →₀ ℕ => v i) h
          rw [mapDomain_mergeIndex_apply, if_pos rfl, squarefreeExponent_apply] at hi
          exact hi
      have hothers (j : Fin d) (hj : j ≠ i) : u j.succ = 1 := by
        first
        | simpa only [mapDomain_mergeIndex_apply, if_neg (Ne.symm hj), zero_add,
            squarefreeExponent_apply] using congrArg (fun v : Fin d →₀ ℕ => v j) h
      have hcases : u 0 = 0 ∨ u 0 = 1 := by omega
      rcases hcases with hzero | hone
      · left
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [oldSquarefreeLift_zero] using hzero
        · rw [oldSquarefreeLift_succ]
          by_cases hj : j = i
          · subst j
            omega
          · exact hothers j hj
      · right
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [newSquarefreeLift_zero] using hone
        · rw [newSquarefreeLift_succ]
          by_cases hj : j = i
          · subst j
            rw [if_pos rfl]
            omega
          · rw [if_neg hj]
            exact hothers j hj
    · rintro (rfl | rfl)
      · ext j
        rw [mapDomain_mergeIndex_apply]
        simp
      · ext j
        rw [mapDomain_mergeIndex_apply]
        by_cases hij : i = j
        · subst j
          simp
        · simp [hij, Ne.symm hij]

theorem coeff_mergeIndex_squarefree {d : ℕ} (i : Fin d)
    (p : MvPolynomial (Fin (d + 1)) ℝ) :
    (MvPolynomial.rename (mergeIndex i) p).coeff (squarefreeExponent d) =
      p.coeff (oldSquarefreeLift d) + p.coeff (newSquarefreeLift i) := by
  first
  | apply coeff_rename_two_preimages _ _ _ _ _ (mergeIndex_squarefree_fiber i) p
    intro h
    have hz := congrArg (fun v : Fin (d + 1) →₀ ℕ => v 0) h
    have hzero : (0 : ℕ) = 1 := by
      first
      | simpa only [oldSquarefreeLift_zero, newSquarefreeLift_zero] using hz
    omega

theorem oldSquarefreeLift_eq_mapDomain (d : ℕ) :
    oldSquarefreeLift d = (squarefreeExponent d).mapDomain Fin.succ := by
  first
  | ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [oldSquarefreeLift_zero,
        Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i, hi⟩
          exact Fin.succ_ne_zero i hi)]
    · rw [oldSquarefreeLift_succ,
        Finsupp.mapDomain_apply_of_injective (Fin.succ_injective d), squarefreeExponent_apply]

def replaceIndex {d : ℕ} (i : Fin d) (j : Fin d) : Fin (d + 1) :=
  Equiv.swap 0 i.succ j.succ

theorem replaceIndex_injective {d : ℕ} (i : Fin d) : Function.Injective (replaceIndex i) :=
  (Equiv.swap 0 i.succ).injective.comp (Fin.succ_injective d)

@[simp] theorem replaceIndex_self {d : ℕ} (i : Fin d) : replaceIndex i i = 0 := by
  first
  | simp [replaceIndex]

theorem replaceIndex_of_ne {d : ℕ} {i j : Fin d} (hji : j ≠ i) :
    replaceIndex i j = j.succ := by
  first
  | simp [replaceIndex, Equiv.swap_apply_def, hji, Ne.symm hji, Fin.succ_inj]

theorem newSquarefreeLift_eq_mapDomain {d : ℕ} (i : Fin d) :
    newSquarefreeLift i = (squarefreeExponent d).mapDomain (replaceIndex i) := by
  first
  | ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [newSquarefreeLift_zero, ← replaceIndex_self i,
        Finsupp.mapDomain_apply_of_injective (replaceIndex_injective i),
        squarefreeExponent_apply]
    · rw [newSquarefreeLift_succ]
      by_cases hji : j = i
      · subst j
        rw [if_pos rfl]
        symm
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨j, hj⟩
        have h := congrArg (Equiv.swap 0 i.succ) hj
        simp only [replaceIndex, Equiv.swap_apply_self, Equiv.swap_apply_right] at h
        exact Fin.succ_ne_zero j h
      · rw [if_neg hji, ← replaceIndex_of_ne hji,
          Finsupp.mapDomain_apply_of_injective (replaceIndex_injective i),
          squarefreeExponent_apply]

end VolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/polynomial_merge_coefficient.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_volume_multilinear.lean -/
section


@[expose] public section
set_option autoImplicit false
noncomputable section

/-!
# Additivity of actual mixed volume

Selecting a subtuple sets the unused variables to zero. Adding two bodies
identifies their two variables. The squarefree-coefficient calculation then
proves additivity directly from the full volume-polynomial theorem.
-/

open Set MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise

namespace VolumePolynomials

def extendedWeights {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (t : Fin m → ℝ) (j : Fin n) : ℝ :=
  if h : j ∈ Set.range f then t ((Equiv.ofInjective f hf).symm ⟨j, h⟩) else 0

@[simp] theorem extendedWeights_apply {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) (t : Fin m → ℝ) (i : Fin m) :
    extendedWeights f hf t (f i) = t i := by
  first
  | simp [extendedWeights, Equiv.ofInjective_symm_apply]

theorem extendedWeights_nonnegative {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∀ j, 0 ≤ extendedWeights f hf t j := by
  first
  | intro j
    unfold extendedWeights
    split_ifs <;> first | exact ht _ | exact le_rfl

theorem eval_killCompl {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (t : Fin m → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval t (MvPolynomial.killCompl hf p) =
      MvPolynomial.eval (extendedWeights f hf t) p := by
  first
  | classical
    have h : (MvPolynomial.aeval t : MvPolynomial (Fin m) ℝ →ₐ[ℝ] ℝ).comp
        (MvPolynomial.killCompl hf) =
        MvPolynomial.aeval (extendedWeights f hf t) := by
      first
      | apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.comp_apply, MvPolynomial.killCompl, MvPolynomial.aeval_X]
        unfold extendedWeights
        split_ifs <;> simp only [MvPolynomial.aeval_X, map_zero]
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using
      congrArg (fun q : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ => q p) h

/-- Continuity extends additive nonnegative scalar behavior to every
nonnegative real scalar. The extension to the real line is proved additive
from the positive/negative-part identity. -/
theorem continuous_nonnegative_additive (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : f 0 = 0)
    (hadd : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → f (r + s) = f r + f s)
    {r : ℝ} (hr : 0 ≤ r) : f r = r * f 1 := by
  first
  | have hparts (x : ℝ) : max x 0 - max (-x) 0 = x := by
      first
      | rcases le_total 0 x with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
          ring
    let g : ℝ →+ ℝ :=
      { toFun := fun x => f (max x 0) - f (max (-x) 0)
        map_zero' := by simp only [neg_zero, max_self, hf0, sub_self]
        map_add' := fun x y => by
          have hb : max (x + y) 0 + max (-x) 0 + max (-y) 0 =
              max x 0 + max y 0 + max (-(x + y)) 0 := by
            first
            | linarith [hparts x, hparts y, hparts (x + y)]
          have h := congrArg f hb
          rw [hadd _ _ (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
            hadd _ _ (le_max_right _ _) (le_max_right _ _),
            hadd _ _ (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
            hadd _ _ (le_max_right _ _) (le_max_right _ _)] at h
          linarith }
    have hg : Continuous g :=
      (hf.comp (continuous_id.max continuous_const)).sub
        (hf.comp (continuous_neg.max continuous_const))
    have h := map_real_smul g hg r (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h
    change f (max r 0) - f (max (-r) 0) =
      r * (f (max 1 0) - f (max (-1) 0)) at h
    simpa only [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr),
      max_eq_left zero_le_one, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
      hf0, sub_zero] using h

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem sum_extendedWeights {m n : ℕ} (K : Fin n → ConvexBody E)
    (f : Fin m → Fin n) (hf : Function.Injective f) (t : Fin m → ℝ) :
    (∑ j, extendedWeights f hf t j • K j) = ∑ i, t i • K (f i) := by
  first
  | classical
    calc
      (∑ j, extendedWeights f hf t j • K j) =
          ∑ j ∈ Finset.univ.image f, extendedWeights f hf t j • K j := by
        first
        | symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hj' : j ∉ Set.range f := by
            first
            | rintro ⟨i, hi⟩
              exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
          simp only [extendedWeights, dif_neg hj', body_zero_smul]
      _ = ∑ i, extendedWeights f hf t (f i) • K (f i) :=
        Finset.sum_image (fun i _ j _ h => hf h)
      _ = ∑ i, t i • K (f i) := by simp only [extendedWeights_apply]

theorem volumePolynomial_subtuple {m n : ℕ} (K : Fin n → ConvexBody E)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    volumePolynomial μ (fun i => K (f i)) =
      MvPolynomial.killCompl hf (volumePolynomial μ K) := by
  first
  | apply volumePolynomial_eq_of_eval
    intro t ht
    rw [eval_killCompl f hf, volumePolynomial_eval μ K _
      (extendedWeights_nonnegative f hf t ht), sum_extendedWeights K f hf t]

def mergedTuple {d : ℕ} (i : Fin d) (K : Fin (d + 1) → ConvexBody E) :
    Fin d → ConvexBody E := Function.update (fun j => K j.succ) i (K 0 + K i.succ)

theorem sum_mergedTuple {d : ℕ} (i : Fin d) (K : Fin (d + 1) → ConvexBody E)
    (t : Fin d → ℝ) :
    (∑ j, t j • mergedTuple i K j) = ∑ j, t (mergeIndex i j) • K j := by
  first
  | classical
    rw [Fin.sum_univ_succ]
    change (∑ j, t j • mergedTuple i K j) = t i • K 0 + ∑ j, t j • K j.succ
    calc
      (∑ j, t j • mergedTuple i K j) =
          ∑ j, ((if j = i then t i • K 0 else 0) + t j • K j.succ) := by
        first
        | apply Finset.sum_congr rfl
          intro j _
          by_cases hji : j = i
          · subst j
            simp [mergedTuple, smul_add]
          · simp [mergedTuple, hji]
      _ = t i • K 0 + ∑ j, t j • K j.succ := by simp [Finset.sum_add_distrib]

theorem volumePolynomial_merge {d : ℕ} (i : Fin d) (K : Fin (d + 1) → ConvexBody E) :
    volumePolynomial μ (mergedTuple i K) =
      MvPolynomial.rename (mergeIndex i) (volumePolynomial μ K) := by
  first
  | apply volumePolynomial_eq_of_eval
    intro t ht
    rw [MvPolynomial.eval_rename]
    change MvPolynomial.eval (fun j => t (mergeIndex i j)) (volumePolynomial μ K) =
      μ.real (↑(∑ j, t j • mergedTuple i K j) : Set E)
    rw [volumePolynomial_eval μ K _
      (fun j => ht (mergeIndex i j)), sum_mergedTuple i K t]

/-- Additivity in every argument, proved for arbitrary compact convex bodies.
Together with nonnegative scalar homogeneity this is Minkowski multilinearity. -/
theorem mixedVolume_add {d : ℕ} (K : Fin d → ConvexBody E) (i : Fin d)
    (A B : ConvexBody E) :
    mixedVolume μ (Function.update K i (A + B)) =
      mixedVolume μ (Function.update K i A) + mixedVolume μ (Function.update K i B) := by
  first
  | classical
    let L : Fin (d + 1) → ConvexBody E := Fin.cons A (Function.update K i B)
    have hmerged : mergedTuple i L = Function.update K i (A + B) := by
      first
      | funext j
        by_cases hj : j = i
        · subst j
          simp only [mergedTuple, Function.update_self, L, Fin.cons_zero, Fin.cons_succ]
        · simp only [mergedTuple, Function.update_of_ne hj, L, Fin.cons_succ]
    have hold : (fun j : Fin d => L j.succ) = Function.update K i B := by
      first
      | funext j
        simp only [L, Fin.cons_succ]
    have hnew : (fun j : Fin d => L (replaceIndex i j)) = Function.update K i A := by
      first
      | funext j
        by_cases hj : j = i
        · subst j
          simp only [replaceIndex_self, L, Fin.cons_zero, Function.update_self]
        · rw [replaceIndex_of_ne hj]
          simp only [L, Fin.cons_succ, Function.update_of_ne hj]
    have hpoly := volumePolynomial_merge μ i L
    rw [hmerged] at hpoly
    have holdpoly := volumePolynomial_subtuple μ L Fin.succ (Fin.succ_injective d)
    rw [hold] at holdpoly
    have hnewpoly := volumePolynomial_subtuple μ L (replaceIndex i) (replaceIndex_injective i)
    rw [hnew] at hnewpoly
    have holdcoeff : (volumePolynomial μ L).coeff (oldSquarefreeLift d) =
        (volumePolynomial μ (Function.update K i B)).coeff (squarefreeExponent d) := by
      first
      | rw [holdpoly, MvPolynomial.coeff_killCompl, oldSquarefreeLift_eq_mapDomain]
    have hnewcoeff : (volumePolynomial μ L).coeff (newSquarefreeLift i) =
        (volumePolynomial μ (Function.update K i A)).coeff (squarefreeExponent d) := by
      first
      | rw [hnewpoly, MvPolynomial.coeff_killCompl, newSquarefreeLift_eq_mapDomain]
    simp only [mixedVolume, hpoly, coeff_mergeIndex_squarefree, holdcoeff, hnewcoeff]
    ring

theorem mixedVolume_zero_arg {d : ℕ} (K : Fin d → ConvexBody E) (i : Fin d) :
    mixedVolume μ (Function.update K i 0) = 0 := by
  first
  | have h := mixedVolume_add μ K i (0 : ConvexBody E) 0
    rw [zero_add] at h
    linarith

/-- Positive homogeneity in every argument, including scalar zero. -/
theorem mixedVolume_smul {d : ℕ} (K : Fin d → ConvexBody E) (i : Fin d)
    (A : ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    mixedVolume μ (Function.update K i (r • A)) =
      r * mixedVolume μ (Function.update K i A) := by
  first
  | let f : ℝ → ℝ := fun t => mixedVolume μ (Function.update K i (t • A))
    have hf : Continuous f := by
      first
      | apply (continuous_mixedVolume μ d).comp
        apply continuous_pi
        intro j
        by_cases hji : j = i
        · subst j
          simpa only [Function.update_self, Pi.smul_def', id_eq] using
            (continuous_id.smul continuous_const : Continuous (fun r : ℝ => r • A))
        · simpa only [Function.update_of_ne hji] using
            (continuous_const : Continuous (fun _ : ℝ => K j))
    have hf0 : f 0 = 0 := by
      first
      | dsimp only [f]
        rw [body_zero_smul, mixedVolume_zero_arg]
    have hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s + t) = f s + f t := by
      first
      | intro s t hs ht
        dsimp only [f]
        rw [body_add_smul A hs ht, mixedVolume_add]
    have h := continuous_nonnegative_additive f hf hf0 hadd hr
    simpa only [f, one_smul] using h

end Generic
end VolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_volume_multilinear.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_volume_monotonicity.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Monotonicity of genuine mixed volume for arbitrary convex bodies

The finite-polytope first-variation formula is extended first by a positive
finite-simplex thickening, then by finite-hull approximation and continuity.
All reference bodies and approximations are constructed in the actual space.
-/

noncomputable section
open Set Filter MeasureTheory Module
open scoped BigOperators Pointwise Topology

namespace VolumePolynomials

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_finiteHull_with_zero_interior :
    ∃ P : ConvexBody E, IsFiniteHull (P : Set E) ∧ (0 : E) ∈ interior (P : Set E) := by
  first
  | classical
    let b := Module.finBasis ℝ E
    let V : Set E := insert 0 (Set.range b)
    have hV : V.Finite := (Set.finite_range b).insert 0
    have hVne : V.Nonempty := ⟨0, Set.mem_insert _ _⟩
    let Q := finiteHullBody V hV hVne
    have hspan : affineSpan ℝ (Q : Set E) = ⊤ := by
      first
      | change affineSpan ℝ (convexHull ℝ (insert 0 (Set.range b))) = ⊤
        rw [affineSpan_convexHull, affineSpan_insert_zero, b.span_eq]
        ext x <;> rfl
    obtain ⟨q, hq⟩ := Q.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
    refine ⟨translateBody (-q) Q,
      isFiniteHull_translateBody (finiteHullBody_isFiniteHull V hV hVne) (-q), ?_⟩
    rw [coe_translateBody, interior_vadd]
    exact ⟨q, hq, neg_add_cancel q⟩

section Measure

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem mixedVolume_mono_first_finite_background {n : ℕ}
    (K : Fin n → ConvexBody E) (hn : 0 < n)
    (hK : ∀ i, IsFiniteHull (K i : Set E))
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Fin.cons A K) ≤ mixedVolume μ (Fin.cons B K) := by
  first
  | classical
    letI : MeasureSpace E := ⟨μ⟩
    letI : Measure.IsAddHaarMeasure (volume : Measure E) := inferInstanceAs (Measure.IsAddHaarMeasure μ)
    choose p hp using fun i => (K i).nonempty
    let L : Fin n → ConvexBody E := fun i => translateBody (-p i) (K i)
    have hL0 : ∀ i, (0 : E) ∈ L i := fun i => zero_mem_translateBody_neg (hp i)
    have hLpoly : ∀ i, IsFiniteHull (L i : Set E) :=
      fun i => isFiniteHull_translateBody (hK i) (-p i)
    obtain ⟨P, hPpoly, hPint⟩ := exists_finiteHull_with_zero_interior (E := E)
    have hP0 : (0 : E) ∈ P := interior_subset hPint
    let Q : ℝ → Fin n → ConvexBody E := fun r i => L i + r • P
    have hQ0 (r : ℝ) (i : Fin n) : (0 : E) ∈ Q r i :=
      ⟨0, hL0 i, 0, ⟨0, hP0, by simp⟩, zero_add 0⟩
    have hQpoly (r : ℝ) (i : Fin n) : IsFiniteHull (Q r i : Set E) :=
      (hLpoly i).add (hPpoly.smul r)
    have hQint {r : ℝ} (hr : 0 < r) :
        (0 : E) ∈ interior (∑ i, (Q r i : Set E)) := by
      first
      | have hsmall : (0 : E) ∈ interior (r • (P : Set E)) := by
          rw [interior_smul₀ hr.ne']
          exact ⟨0, hPint, by simp⟩
        have hsub : r • (P : Set E) ⊆ (↑(∑ i, Q r i) : Set E) := by
          intro x hx
          apply body_le_sum_of_zero_mem (Q r) (hQ0 r) (⟨0, hn⟩ : Fin n)
          exact ⟨0, hL0 _, x, hx, zero_add x⟩
        simpa only [coe_sum_body] using interior_mono hsub hsmall
    have hmono : ∀ᶠ r : ℝ in 𝓝[>] 0,
        mixedVolume μ (Fin.cons A (Q r)) ≤ mixedVolume μ (Fin.cons B (Q r)) := by
      first
      | filter_upwards [self_mem_nhdsWithin] with r hr
        exact mixedVolume_mono_first_of_finite_polytopes (Q r) (hQpoly r)
          (hQ0 r) (hQint hr) A B hAB
    have hcont (C : ConvexBody E) :
        Continuous (fun r : ℝ => mixedVolume μ (Fin.cons C (Q r))) := by
      first
      | apply (continuous_mixedVolume μ (n + 1)).comp
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : ℝ => C))
        · simp only [Fin.cons_succ, Q]
          fun_prop
    have hlim (C : ConvexBody E) :
        Tendsto (fun r : ℝ => mixedVolume μ (Fin.cons C (Q r)))
          (𝓝[>] 0) (𝓝 (mixedVolume μ (Fin.cons C L))) := by
      first
      | simpa only [Q, body_zero_smul, add_zero] using
          ((hcont C).tendsto 0).mono_left nhdsWithin_le_nhds
    have hL := le_of_tendsto_of_tendsto (hlim A) (hlim B) hmono
    have htranslate (C : ConvexBody E) :
        mixedVolume μ (Fin.cons C L) = mixedVolume μ (Fin.cons C K) := by
      first
      | have h := mixedVolume_translate μ (Fin.cons C K) (Fin.cons (0 : E) (fun i => -p i))
        have he : (fun i : Fin (n + 1) =>
            (translateBody ((Fin.cons (0 : E) (fun j : Fin n => -p j) :
                Fin (n + 1) → E) i)
              ((Fin.cons C K : Fin (n + 1) → ConvexBody E) i) : ConvexBody E)) =
            (Fin.cons C L : Fin (n + 1) → ConvexBody E) := by
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          simp only [Fin.cons_zero, translateBody_zero]
        rwa [he] at h
    simpa only [htranslate] using hL

/-- Monotonicity in a genuine argument of dimension-matched mixed volume.
There is no full-dimensional, polytope, smoothness, or centering restriction
on any of the bodies. The background is nonempty, as in every dimension at
least two. -/
theorem mixedVolume_mono_first {n : ℕ}
    (K : Fin n → ConvexBody E) (hn : 0 < n) (_hdim : finrank ℝ E = n + 1)
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Fin.cons A K) ≤ mixedVolume μ (Fin.cons B K) := by
  first
  | let S : Set (Fin n → ConvexBody E) :=
      {L | mixedVolume μ (Fin.cons A L) ≤ mixedVolume μ (Fin.cons B L)}
    have hcont (C : ConvexBody E) :
        Continuous (fun L : Fin n → ConvexBody E => mixedVolume μ (Fin.cons C L)) := by
      first
      | apply (continuous_mixedVolume μ (n + 1)).comp
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact continuous_const
        · exact continuous_apply j
    have hclosed : IsClosed S := isClosed_le (hcont A) (hcont B)
    have hsub : {L : Fin n → ConvexBody E | ∀ i, IsFiniteHull (L i : Set E)} ⊆ S := by
      first
      | intro L hL
        exact mixedVolume_mono_first_finite_background μ L hn hL A B hAB
    exact closure_minimal hsub hclosed (dense_finiteHullBodyTuples (E := E) n K)

/-- The dimension-matched monotonicity theorem also includes the one-dimensional
case, where there are no background bodies and mixed volume is ordinary Haar
length. -/
theorem mixedVolume_mono_first_all {n : ℕ}
    (K : Fin n → ConvexBody E) (hdim : finrank ℝ E = n + 1)
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Fin.cons A K) ≤ mixedVolume μ (Fin.cons B K) := by
  first
  | cases n with
    | zero =>
        have hcons (C : ConvexBody E) : Fin.cons C K = fun _ : Fin 1 => C := by
          first
          | funext i
            exact Fin.cases rfl (fun j => Fin.elim0 j) i
        rw [hcons A, hcons B, mixedVolume_diagonal μ hdim A,
          mixedVolume_diagonal μ hdim B]
        exact measureReal_mono hAB B.isCompact.measure_ne_top
    | succ n =>
        exact mixedVolume_mono_first μ K (Nat.succ_pos n) hdim A B hAB

end Measure
end VolumePolynomials
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_volume_monotonicity.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_volume_multilinear_map.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! The actual mixed-volume functional as a multilinear map over `ℝ≥0`.
Mathlib's convex bodies form a module over this semiring, so no formal
differences of convex bodies and no negative dilations are introduced. -/

open MeasureTheory Module
open scoped NNReal BigOperators Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

def mixedVolumeMultilinear (d : ℕ) :
    MultilinearMap ℝ≥0 (fun _ : Fin d => ConvexBody E) ℝ :=
  MultilinearMap.mk' (mixedVolume μ)
    (fun K i A B => mixedVolume_add μ K i A B)
    (fun K i r A => by
      first
      | change mixedVolume μ (Function.update K i ((r : ℝ) • A)) =
          (r : ℝ) * mixedVolume μ (Function.update K i A)
        exact mixedVolume_smul μ K i A r.coe_nonneg)

@[simp] theorem mixedVolumeMultilinear_apply {d : ℕ} (K : Fin d → ConvexBody E) :
    mixedVolumeMultilinear μ d K = mixedVolume μ K := rfl

theorem mixedVolume_independent_smul {d : ℕ} (K : Fin d → ConvexBody E)
    (r : Fin d → ℝ) (hr : ∀ i, 0 ≤ r i) :
    mixedVolume μ (fun i => r i • K i) = (∏ i, r i) * mixedVolume μ K := by
  first
  | let c : Fin d → ℝ≥0 := fun i => ⟨r i, hr i⟩
    have h := MultilinearMap.map_smul_univ (mixedVolumeMultilinear μ d) c K
    have hprod : ((∏ i, c i : ℝ≥0) : ℝ) = ∏ i, r i :=
      NNReal.coe_prod Finset.univ c
    change mixedVolume μ (fun i => r i • K i) =
      ((∏ i, c i : ℝ≥0) : ℝ) * mixedVolume μ K at h
    rw [hprod] at h
    exact h

theorem mixedVolume_add_all {d : ℕ} (K L : Fin d → ConvexBody E) :
    mixedVolume μ (fun i => K i + L i) =
      ∑ s : Finset (Fin d), mixedVolume μ (s.piecewise K L) := by
  first
  | have h := MultilinearMap.map_add_univ (mixedVolumeMultilinear μ d) K L
    change mixedVolume μ (K + L) =
      ∑ s : Finset (Fin d), mixedVolume μ (s.piecewise K L) at h
    have he : K + L = (fun i => K i + L i) := rfl
    rw [he] at h
    exact h

end VolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_volume_multilinear_map.lean -/

/- BEGIN SOURCE: volume_polynomials/mixed_volume_order.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! Coordinatewise monotonicity and strict positivity from a common
contained body. All inequalities concern the previously defined, actual
dimension-matched mixed volume. -/

open Set MeasureTheory Module
open scoped BigOperators Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem mixedVolume_mono_update {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (i : Fin (n + 1))
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Function.update K i A) ≤ mixedVolume μ (Function.update K i B) := by
  first
  | letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim
    let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    let L : Fin n → ConvexBody E := fun j => K (e j.succ)
    have htuple (C : ConvexBody E) :
        (fun j => (Function.update K i C) (e j)) = Fin.cons C L := by
      first
      | funext j
        cases j using Fin.cases with
        | zero => simp [e]
        | succ j =>
            have hne : e j.succ ≠ i := by
              first
              | intro heq
                have he0 : e 0 = i := by simp [e]
                have hzero := e.injective (heq.trans he0.symm)
                exact Fin.succ_ne_zero j hzero
            simp only [Function.update_of_ne hne, Fin.cons_succ, L]
    rw [← mixedVolume_reindex μ (Function.update K i A) e,
      ← mixedVolume_reindex μ (Function.update K i B) e, htuple A, htuple B]
    exact mixedVolume_mono_first_all μ L hdim A B hAB

theorem mixedVolume_mono_all {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K L : Fin (n + 1) → ConvexBody E) (hKL : ∀ i, K i ≤ L i) :
    mixedVolume μ K ≤ mixedVolume μ L := by
  first
  | classical
    have haux (s : Finset (Fin (n + 1))) :
        mixedVolume μ K ≤ mixedVolume μ (s.piecewise L K) := by
      first
      | induction s using Finset.induction_on with
        | empty => simp only [Finset.piecewise_empty, le_refl]
        | @insert i s hi ih =>
            have hold : Function.update (s.piecewise L K) i (K i) = s.piecewise L K := by
              first
              | ext j
                by_cases hji : j = i
                · subst j
                  simp [Finset.piecewise, hi]
                · simp [hji]
            have hnew : Function.update (s.piecewise L K) i (L i) =
                (insert i s).piecewise L K := by
              first
              | ext j
                by_cases hji : j = i
                · subst j
                  simp [Finset.piecewise]
                · simp [Finset.piecewise, hji]
            have hm := mixedVolume_mono_update μ hdim (s.piecewise L K) i (K i) (L i) (hKL i)
            rw [hold, hnew] at hm
            exact ih.trans hm
    simpa only [Finset.piecewise_univ] using haux Finset.univ

theorem mixedVolume_ge_common_body {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (S : ConvexBody E)
    (p : Fin (n + 1) → E) (hcontain : ∀ i, translateBody (p i) S ≤ K i) :
    μ.real (S : Set E) ≤ mixedVolume μ K := by
  first
  | have h := mixedVolume_mono_all μ hdim (fun i => translateBody (p i) S) K hcontain
    rwa [mixedVolume_translate, mixedVolume_diagonal μ hdim] at h

theorem mixedVolume_pos_of_common_body {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (S : ConvexBody E)
    (hS : 0 < μ.real (S : Set E))
    (p : Fin (n + 1) → E) (hcontain : ∀ i, translateBody (p i) S ≤ K i) :
    0 < mixedVolume μ K :=
  hS.trans_le (mixedVolume_ge_common_body μ hdim K S p hcontain)

end VolumePolynomials
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/mixed_volume_order.lean -/

/- BEGIN SOURCE: volume_polynomials/one_body.lean -/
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
/- END SOURCE: volume_polynomials/one_body.lean -/

/- BEGIN SOURCE: volume_polynomials/trivariate_mixed_volume.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! The exact ten-term cubic expansion of actual three-dimensional volume.
The factors three and six come from expanding the genuine multilinear map.
The planar seven-term specialization is a consequence of zero pure volumes. -/

open Set MeasureTheory Module
open scoped BigOperators Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

def mixedVolume3 (A B C : ConvexBody E) : ℝ := mixedVolume μ ![A, B, C]

theorem mixedVolume3_swap_first (A B C : ConvexBody E) :
    mixedVolume3 μ B A C = mixedVolume3 μ A B C := by
  first
  | have h := mixedVolume_reindex μ (![A, B, C] : Fin 3 → ConvexBody E) (Equiv.swap 0 1)
    have heq : (fun i => (![A, B, C] : Fin 3 → ConvexBody E) ((Equiv.swap 0 1) i)) =
        ![B, A, C] := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    simpa only [heq, mixedVolume3] using h

theorem mixedVolume3_swap_last (A B C : ConvexBody E) :
    mixedVolume3 μ A C B = mixedVolume3 μ A B C := by
  first
  | have h := mixedVolume_reindex μ (![A, B, C] : Fin 3 → ConvexBody E) (Equiv.swap 1 2)
    have heq : (fun i => (![A, B, C] : Fin 3 → ConvexBody E) ((Equiv.swap 1 2) i)) =
        ![A, C, B] := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    simpa only [heq, mixedVolume3] using h

theorem mixedVolume3_cycle (A B C : ConvexBody E) :
    mixedVolume3 μ B C A = mixedVolume3 μ A B C := by
  first
  | rw [mixedVolume3_swap_last μ B A C, mixedVolume3_swap_first μ A B C]

theorem mixedVolume3_diagonal (hdim : finrank ℝ E = 3) (A : ConvexBody E) :
    mixedVolume3 μ A A A = μ.real (A : Set E) := by
  first
  | have heq : (![A, A, A] : Fin 3 → ConvexBody E) = fun _ => A := by
      funext i
      fin_cases i <;> rfl
    simpa only [mixedVolume3, heq] using mixedVolume_diagonal μ hdim A

def tripleTupleEquiv (ι : Type*) : (Fin 3 → ι) ≃ ι × (ι × ι) where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

theorem sum_three_functions {ι : Type*} [Fintype ι] (f : (Fin 3 → ι) → ℝ) :
    (∑ p : Fin 3 → ι, f p) = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  first
  | classical
    calc
      _ = ∑ p : ι × (ι × ι), f ![p.1, p.2.1, p.2.2] :=
        Fintype.sum_equiv (tripleTupleEquiv ι) _ _ (fun p =>
          congrArg f ((tripleTupleEquiv ι).left_inv p).symm)
      _ = _ := by simp only [Fintype.sum_prod_type]

theorem mixedVolume_weighted_sum_expansion {n d : ℕ}
    (K : Fin n → ConvexBody E) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    mixedVolume μ (fun _ : Fin d => ∑ i, t i • K i) =
      ∑ p : Fin d → Fin n, (∏ j, t (p j)) * mixedVolume μ (fun j => K (p j)) := by
  first
  | have h := (mixedVolumeMultilinear μ d).map_sum (fun (_ : Fin d) (i : Fin n) => t i • K i)
    rw [mixedVolumeMultilinear_apply] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro p _
    exact mixedVolume_independent_smul μ (fun j => K (p j)) (fun j => t (p j)) (fun j => ht (p j))

theorem trivariate_volume_formula (hdim : finrank ℝ E = 3)
    (A B C : ConvexBody E) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    μ.real (a • A + b • B + c • C : Set E) =
      a ^ 3 * μ.real (A : Set E) + b ^ 3 * μ.real (B : Set E) + c ^ 3 * μ.real (C : Set E) +
      3 * a ^ 2 * b * mixedVolume3 μ A A B +
      3 * a ^ 2 * c * mixedVolume3 μ A A C +
      3 * a * b ^ 2 * mixedVolume3 μ B B A +
      3 * b ^ 2 * c * mixedVolume3 μ B B C +
      3 * a * c ^ 2 * mixedVolume3 μ C C A +
      3 * b * c ^ 2 * mixedVolume3 μ C C B +
      6 * a * b * c * mixedVolume3 μ A B C := by
  first
  | let K : Fin 3 → ConvexBody E := ![A, B, C]
    let t : Fin 3 → ℝ := ![a, b, c]
    have ht : ∀ i, 0 ≤ t i := by intro i; fin_cases i <;> assumption
    have h := mixedVolume_weighted_sum_expansion μ (d := 3) K t ht
    rw [mixedVolume_diagonal μ hdim] at h
    rw [sum_three_functions] at h
    have htuple (i j l : Fin 3) : (fun r => K (![i, j, l] r)) = ![K i, K j, K l] := by
      funext r
      fin_cases r <;> rfl
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, htuple] at h
    change μ.real (a • A + b • B + c • C : Set E) = _ at h
    have hAAA := mixedVolume3_diagonal μ hdim A
    have hBBB := mixedVolume3_diagonal μ hdim B
    have hCCC := mixedVolume3_diagonal μ hdim C
    have hABA := mixedVolume3_swap_last μ A A B
    have hBAA := (mixedVolume3_cycle μ A B A).trans hABA
    have hACA := mixedVolume3_swap_last μ A A C
    have hCAA := (mixedVolume3_cycle μ A C A).trans hACA
    have hBAB := mixedVolume3_swap_last μ B B A
    have hABB := (mixedVolume3_cycle μ B A B).trans hBAB
    have hBCB := mixedVolume3_swap_last μ B B C
    have hCBB := (mixedVolume3_cycle μ B C B).trans hBCB
    have hCAC := mixedVolume3_swap_last μ C C A
    have hACC := (mixedVolume3_cycle μ C A C).trans hCAC
    have hCBC := mixedVolume3_swap_last μ C C B
    have hBCC := (mixedVolume3_cycle μ C B C).trans hCBC
    have hACB := mixedVolume3_swap_last μ A B C
    have hBAC := mixedVolume3_swap_first μ A B C
    have hBCA := mixedVolume3_cycle μ A B C
    have hCAB : mixedVolume3 μ C A B = mixedVolume3 μ A B C :=
      (mixedVolume3_cycle μ B C A).trans hBCA
    have hCBA : mixedVolume3 μ C B A = mixedVolume3 μ A B C :=
      (mixedVolume3_swap_first μ B C A).trans hBCA
    change mixedVolume μ ![A, A, A] = μ.real (A : Set E) at hAAA
    dsimp only [mixedVolume3] at hBBB hCCC hABA hBAA hACA hCAA hBAB hABB hBCB hCBB
    dsimp only [mixedVolume3] at hCAC hACC hCBC hBCC hACB hBAC hBCA hCAB hCBA ⊢
    dsimp only [K, t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    simp only [Matrix.head_cons, Matrix.tail_cons] at h
    rw [hAAA, hBBB, hCCC, hABA, hBAA, hACA, hCAA, hBAB, hABB, hBCB, hCBB,
      hCAC, hACC, hCBC, hBCC, hACB, hBAC, hBCA, hCAB, hCBA] at h
    rw [h]
    ring

theorem trivariate_volume_formula_planar (hdim : finrank ℝ E = 3)
    (A B C : ConvexBody E) (hA : μ.real (A : Set E) = 0)
    (hB : μ.real (B : Set E) = 0) (hC : μ.real (C : Set E) = 0)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    μ.real (a • A + b • B + c • C : Set E) =
      3 * a ^ 2 * b * mixedVolume3 μ A A B +
      3 * a ^ 2 * c * mixedVolume3 μ A A C +
      3 * a * b ^ 2 * mixedVolume3 μ B B A +
      3 * b ^ 2 * c * mixedVolume3 μ B B C +
      3 * a * c ^ 2 * mixedVolume3 μ C C A +
      3 * b * c ^ 2 * mixedVolume3 μ C C B +
      6 * a * b * c * mixedVolume3 μ A B C := by
  first
  | simpa only [hA, hB, hC, mul_zero, zero_add] using
      trivariate_volume_formula μ hdim A B C ha hb hc

end VolumePolynomials
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/trivariate_mixed_volume.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_elimination.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Executable elimination of rational linear inequalities

Fourier--Motzkin elimination is implemented by finite lists and rational
arithmetic. The correctness theorem quantifies over actual real solutions.
It includes inconsistent, empty, unbounded, and lower-dimensional systems;
no numerical tolerance or linear-programming oracle is used.
-/

open scoped BigOperators

namespace VolumePolynomials.RationalElimination

/-- A closed rational halfspace in a coordinate space. -/
structure Inequality (n : ℕ) where
  coefficient : Fin n → ℚ
  bound : ℚ
  deriving DecidableEq

namespace Inequality

def value {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (p.coefficient i : ℝ) * x i

def Holds {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) : Prop :=
  p.value x ≤ (p.bound : ℝ)

def tail {n : ℕ} (p : Inequality (n + 1)) : Inequality n :=
  ⟨fun i => p.coefficient i.castSucc, p.bound⟩

def last {n : ℕ} (p : Inequality (n + 1)) : ℚ := p.coefficient (Fin.last n)

/-- Eliminate the last variable between a negative and a positive coefficient.
Both original inequalities are multiplied by nonnegative rational scalars. -/
def combine {n : ℕ} (l u : Inequality (n + 1)) : Inequality n :=
  ⟨fun i => u.last * l.coefficient i.castSucc - l.last * u.coefficient i.castSucc,
    u.last * l.bound - l.last * u.bound⟩

theorem value_snoc {n : ℕ} (p : Inequality (n + 1)) (x : Fin n → ℝ) (t : ℝ) :
    p.value (Fin.snoc x t) = p.tail.value x + (p.last : ℝ) * t := by
  first
  | simp only [value, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rfl

theorem combine_value {n : ℕ} (l u : Inequality (n + 1)) (x : Fin n → ℝ) :
    (combine l u).value x =
      (u.last : ℝ) * l.tail.value x - (l.last : ℝ) * u.tail.value x := by
  first
  | simp only [value, combine, tail, Rat.cast_sub, Rat.cast_mul, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

theorem holds_tail_of_zero {n : ℕ} (p : Inequality (n + 1))
    (hp : p.last = 0) (x : Fin n → ℝ) (t : ℝ) :
    p.Holds (Fin.snoc x t) ↔ p.tail.Holds x := by
  first
  | simp only [Holds, value_snoc, hp, Rat.cast_zero, zero_mul, add_zero, tail]

noncomputable def lower {n : ℕ} (p : Inequality (n + 1)) (x : Fin n → ℝ) : ℝ :=
  (p.tail.value x - (p.bound : ℝ)) / (-(p.last : ℝ))

noncomputable def upper {n : ℕ} (p : Inequality (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ((p.bound : ℝ) - p.tail.value x) / (p.last : ℝ)

theorem holds_snoc_of_negative {n : ℕ} (p : Inequality (n + 1))
    (hp : p.last < 0) (x : Fin n → ℝ) (t : ℝ) :
    p.Holds (Fin.snoc x t) ↔ p.lower x ≤ t := by
  first
  | have hp' : (p.last : ℝ) < 0 := by exact_mod_cast hp
    rw [Holds, value_snoc, lower, div_le_iff₀ (neg_pos.mpr hp')]
    constructor <;> intro h <;> nlinarith only [h]

theorem holds_snoc_of_positive {n : ℕ} (p : Inequality (n + 1))
    (hp : 0 < p.last) (x : Fin n → ℝ) (t : ℝ) :
    p.Holds (Fin.snoc x t) ↔ t ≤ p.upper x := by
  first
  | have hp' : 0 < (p.last : ℝ) := by exact_mod_cast hp
    rw [Holds, value_snoc, upper, le_div_iff₀ hp']
    constructor <;> intro h <;> nlinarith only [h]

theorem holds_combine_iff {n : ℕ} (l u : Inequality (n + 1))
    (hl : l.last < 0) (hu : 0 < u.last) (x : Fin n → ℝ) :
    (combine l u).Holds x ↔ l.lower x ≤ u.upper x := by
  first
  | have hl' : (l.last : ℝ) < 0 := by exact_mod_cast hl
    have hu' : 0 < (u.last : ℝ) := by exact_mod_cast hu
    rw [Holds, combine_value, lower, upper,
      div_le_div_iff₀ (neg_pos.mpr hl') hu']
    simp only [combine, Rat.cast_sub, Rat.cast_mul]
    constructor <;> intro h <;> nlinarith only [h]

end Inequality

def Satisfies {n : ℕ} (S : List (Inequality n)) (x : Fin n → ℝ) : Prop :=
  ∀ p ∈ S, p.Holds x

/-- One elimination step. This definition has no noncomputable operations. -/
def eliminate {n : ℕ} (S : List (Inequality (n + 1))) : List (Inequality n) :=
  ((S.filter fun p => p.last = 0).map Inequality.tail) ++
    (S.filter fun p => p.last < 0).flatMap (fun l =>
      (S.filter fun p => 0 < p.last).map (Inequality.combine l))

theorem mem_zeroFilter {n : ℕ} (S : List (Inequality (n + 1))) (p : Inequality (n + 1)) :
    p ∈ S.filter (fun q => q.last = 0) ↔ p ∈ S ∧ p.last = 0 := by simp

theorem mem_negativeFilter {n : ℕ} (S : List (Inequality (n + 1)))
    (p : Inequality (n + 1)) :
    p ∈ S.filter (fun q => q.last < 0) ↔ p ∈ S ∧ p.last < 0 := by simp

theorem mem_positiveFilter {n : ℕ} (S : List (Inequality (n + 1)))
    (p : Inequality (n + 1)) :
    p ∈ S.filter (fun q => 0 < q.last) ↔ p ∈ S ∧ 0 < p.last := by simp

theorem satisfies_eliminate_iff {n : ℕ} (S : List (Inequality (n + 1)))
    (x : Fin n → ℝ) :
    Satisfies (eliminate S) x ↔
      (∀ p ∈ S, p.last = 0 → p.tail.Holds x) ∧
      (∀ l ∈ S, l.last < 0 → ∀ u ∈ S, 0 < u.last → (Inequality.combine l u).Holds x) := by
  first
  | constructor
    · intro h
      constructor
      · intro p hp hzero
        apply h
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨p, (mem_zeroFilter S p).mpr ⟨hp, hzero⟩, rfl⟩
      · intro l hl hneg u hu hpos
        apply h
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨l, (mem_negativeFilter S l).mpr ⟨hl, hneg⟩,
          List.mem_map.mpr ⟨u, (mem_positiveFilter S u).mpr ⟨hu, hpos⟩, rfl⟩⟩
    · rintro ⟨hz, hp⟩ p hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨hq, hzero⟩ := (mem_zeroFilter S q).mp hq
        exact hz q hq hzero
      · obtain ⟨l, hl, hmem⟩ := List.mem_flatMap.mp hmem
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨hl, hneg⟩ := (mem_negativeFilter S l).mp hl
        obtain ⟨hu, hpos⟩ := (mem_positiveFilter S u).mp hu
        exact hp l hl hneg u hu hpos

/-- A finite family of lower and upper real bounds has a common point exactly
when every lower bound is at most every upper bound. Empty families are allowed. -/
theorem exists_between_finite_bounds (L U : Finset ℝ)
    (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t : ℝ, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
  first
  | classical
    by_cases hL : L.Nonempty
    · refine ⟨L.max' hL, ?_, ?_⟩
      · intro l hl
        exact L.le_max' l hl
      · intro u hu
        exact L.max'_le hL u (fun l hl => h l hl u hu)
    · have hLe : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
      by_cases hU : U.Nonempty
      · refine ⟨U.min' hU, ?_, ?_⟩
        · simp [hLe]
        · intro u hu
          exact U.min'_le u hu
      · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
        exact ⟨0, by simp [hLe], by simp [hUe]⟩

/-- Exact Fourier--Motzkin correctness over the real numbers. -/
theorem eliminate_correct {n : ℕ} (S : List (Inequality (n + 1))) (x : Fin n → ℝ) :
    Satisfies (eliminate S) x ↔ ∃ t : ℝ, Satisfies S (Fin.snoc x t) := by
  first
  | classical
    rw [satisfies_eliminate_iff]
    constructor
    · rintro ⟨hz, hp⟩
      let L := ((S.filter fun p => p.last < 0).map (fun p => p.lower x)).toFinset
      let U := ((S.filter fun p => 0 < p.last).map (fun p => p.upper x)).toFinset
      have hlu : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
        intro l hl u hu
        obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
        obtain ⟨q, hqS, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        obtain ⟨hpS, hpneg⟩ := (mem_negativeFilter S p).mp hpS
        obtain ⟨hqS, hqpos⟩ := (mem_positiveFilter S q).mp hqS
        exact (Inequality.holds_combine_iff p q hpneg hqpos x).mp
          (hp p hpS hpneg q hqS hqpos)
      obtain ⟨t, htL, htU⟩ := exists_between_finite_bounds L U hlu
      refine ⟨t, fun p hpS => ?_⟩
      rcases lt_trichotomy p.last 0 with hneg | hzero | hpos
      · apply (p.holds_snoc_of_negative hneg x t).mpr
        exact htL _ (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨p, (mem_negativeFilter S p).mpr ⟨hpS, hneg⟩, rfl⟩))
      · exact (p.holds_tail_of_zero hzero x t).mpr (hz p hpS hzero)
      · apply (p.holds_snoc_of_positive hpos x t).mpr
        exact htU _ (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨p, (mem_positiveFilter S p).mpr ⟨hpS, hpos⟩, rfl⟩))
    · rintro ⟨t, ht⟩
      constructor
      · intro p hp hzero
        exact (p.holds_tail_of_zero hzero x t).mp (ht p hp)
      · intro l hl hneg u hu hpos
        apply (Inequality.holds_combine_iff l u hneg hpos x).mpr
        exact ((l.holds_snoc_of_negative hneg x t).mp (ht l hl)).trans
          ((u.holds_snoc_of_positive hpos x t).mp (ht u hu))

/-- Eliminate a prescribed suffix of variables. The number of operations is
finite for every input; exponential growth does not affect computability. -/
def eliminateSuffix (n : ℕ) : (m : ℕ) → List (Inequality (n + m)) → List (Inequality n)
  | 0, S => S
  | m + 1, S => eliminateSuffix n m (eliminate S)

theorem eliminateSuffix_correct (n m : ℕ) (S : List (Inequality (n + m)))
    (x : Fin n → ℝ) :
    Satisfies (eliminateSuffix n m S) x ↔
      ∃ w : Fin m → ℝ, Satisfies S (Fin.append x w) := by
  first
  | induction m with
    | zero =>
        simp only [eliminateSuffix]
        constructor
        · intro h
          exact ⟨Fin.elim0, by simpa using h⟩
        · rintro ⟨w, hw⟩
          have hw0 : w = Fin.elim0 := by funext i; exact Fin.elim0 i
          simpa only [hw0, Fin.append_elim0, Fin.cast_refl, Function.comp_id] using hw
    | succ m ih =>
        rw [eliminateSuffix, ih]
        constructor
        · rintro ⟨w, hw⟩
          obtain ⟨t, ht⟩ := (eliminate_correct S (Fin.append x w)).mp hw
          exact ⟨Fin.snoc w t, by simpa only [Fin.append_snoc] using ht⟩
        · rintro ⟨w, hw⟩
          refine ⟨Fin.init w, (eliminate_correct S (Fin.append x (Fin.init w))).mpr
            ⟨w (Fin.last m), ?_⟩⟩
          simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hw

def eliminateAll : {n : ℕ} → List (Inequality n) → List (Inequality 0)
  | 0, S => S
  | n + 1, S => eliminateAll (eliminate S)

theorem eliminateAll_correct {n : ℕ} (S : List (Inequality n)) :
    Satisfies (eliminateAll S) Fin.elim0 ↔ ∃ x, Satisfies S x := by
  first
  | induction n with
    | zero =>
        constructor
        · intro h
          exact ⟨Fin.elim0, h⟩
        · rintro ⟨x, hx⟩
          have hx0 : x = Fin.elim0 := by funext i; exact Fin.elim0 i
          simpa only [hx0, eliminateAll] using hx
    | succ n ih =>
        rw [eliminateAll, ih]
        constructor
        · rintro ⟨x, hx⟩
          obtain ⟨t, ht⟩ := (eliminate_correct S x).mp hx
          exact ⟨Fin.snoc x t, ht⟩
        · rintro ⟨x, hx⟩
          exact ⟨Fin.init x, (eliminate_correct S (Fin.init x)).mpr
            ⟨x (Fin.last n), by simpa only [Fin.snoc_init_self] using hx⟩⟩

end VolumePolynomials.RationalElimination
end -- closes the original EOF section from source line 12
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_elimination.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_polytope_representation.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Exact computable halfspaces for a finite rational convex hull

The algorithm writes the usual barycentric inequalities and eliminates the
barycentric variables with the proved rational Fourier--Motzkin algorithm.
Thus the output is a finite list of rational halfspaces whose real solution
set is exactly the convex hull, including empty and lower-dimensional hulls.
-/

open Set
open scoped BigOperators

namespace VolumePolynomials.RationalElimination

theorem convexHull_range_finiteWeights {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) :
    convexHull ℝ (range v) =
      {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = x} := by
  first
  | classical
    apply Set.Subset.antisymm
    · apply convexHull_min
      · rintro x ⟨i, rfl⟩
        refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
        · intro j
          change 0 ≤ if j = i then (1 : ℝ) else 0
          split_ifs <;> norm_num
        · simp
        · simp
      · rintro x ⟨w, hw, hw1, rfl⟩ y ⟨z, hz, hz1, rfl⟩ a b ha hb hab
        refine ⟨fun i => a * w i + b * z i, ?_, ?_, ?_⟩
        · intro i
          exact add_nonneg (mul_nonneg ha (hw i)) (mul_nonneg hb (hz i))
        · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hz1, mul_one, hab]
        · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    · rintro x ⟨w, hw, hw1, hwx⟩
      exact mem_convexHull_of_exists_fintype w v hw hw1 (fun i => mem_range_self i) hwx

def negative {n : ℕ} (p : Inequality n) : Inequality n :=
  ⟨fun i => -p.coefficient i, -p.bound⟩

theorem negative_value {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) :
    (negative p).value x = -p.value x := by
  first
  | simp [negative, Inequality.value, Finset.sum_neg_distrib]

def equality {n : ℕ} (a : Fin n → ℚ) (b : ℚ) : List (Inequality n) :=
  [⟨a, b⟩, negative ⟨a, b⟩]

theorem satisfies_equality {n : ℕ} (a : Fin n → ℚ) (b : ℚ) (x : Fin n → ℝ) :
    Satisfies (equality a b) x ↔ (∑ i, (a i : ℝ) * x i) = (b : ℝ) := by
  first
  | constructor
    · intro h
      have hu : (∑ i, (a i : ℝ) * x i) ≤ (b : ℝ) :=
        h (Inequality.mk a b) (by simp [equality])
      have hl := h (negative (Inequality.mk a b)) (by simp [equality])
      change (negative (Inequality.mk a b)).value x ≤
        ((negative (Inequality.mk a b)).bound : ℝ) at hl
      rw [negative_value] at hl
      have hl' : -(∑ i, (a i : ℝ) * x i) ≤ -(b : ℝ) := by
        simpa only [negative, Inequality.value, Rat.cast_neg] using hl
      exact le_antisymm hu (neg_le_neg_iff.mp hl')
    · intro h p hp
      have hp' : p = Inequality.mk a b ∨ p = negative (Inequality.mk a b) := by
        simpa [equality] using hp
      rcases hp' with rfl | rfl
      · exact h.le
      · change (negative (Inequality.mk a b)).value x ≤
          ((negative (Inequality.mk a b)).bound : ℝ)
        rw [negative_value]
        simpa only [negative, Inequality.value, Rat.cast_neg] using neg_le_neg h.ge

theorem satisfies_append {n : ℕ} (A B : List (Inequality n)) (x : Fin n → ℝ) :
    Satisfies (A ++ B) x ↔ Satisfies A x ∧ Satisfies B x := by
  first
  | constructor
    · intro h
      exact ⟨fun p hp => h p (List.mem_append.mpr (Or.inl hp)),
        fun p hp => h p (List.mem_append.mpr (Or.inr hp))⟩
    · rintro ⟨hA, hB⟩ p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hA p hp
      · exact hB p hp

theorem satisfies_ofFn {n m : ℕ} (p : Fin m → Inequality n) (x : Fin n → ℝ) :
    Satisfies (List.ofFn p) x ↔ ∀ j, (p j).Holds x := by
  first
  | simp [Satisfies, List.mem_ofFn]

theorem satisfies_flatten_ofFn {n m : ℕ} (p : Fin m → List (Inequality n))
    (x : Fin n → ℝ) :
    Satisfies (List.ofFn p).flatten x ↔ ∀ j, Satisfies (p j) x := by
  first
  | constructor
    · intro h j q hq
      exact h q (List.mem_flatten.mpr ⟨p j, List.mem_ofFn.mpr ⟨j, rfl⟩, hq⟩)
    · intro h q hq
      obtain ⟨L, hL, hqL⟩ := List.mem_flatten.mp hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
      exact h j q hqL

theorem value_append {n m : ℕ} (a : Fin n → ℚ) (b : Fin m → ℚ)
    (c : ℚ) (x : Fin n → ℝ) (w : Fin m → ℝ) :
    (Inequality.mk (Fin.append a b) c).value (Fin.append x w) =
      (∑ i, (a i : ℝ) * x i) + ∑ j, (b j : ℝ) * w j := by
  first
  | rw [Inequality.value, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

def nonnegativeConstraint (n : ℕ) {m : ℕ} (j : Fin m) : Inequality (n + m) :=
  ⟨Fin.append (fun _ => 0) (fun k => if k = j then -1 else 0), 0⟩

theorem nonnegativeConstraint_holds (n : ℕ) {m : ℕ} (j : Fin m)
    (x : Fin n → ℝ) (w : Fin m → ℝ) :
    (nonnegativeConstraint n j).Holds (Fin.append x w) ↔ 0 ≤ w j := by
  first
  | simp only [Inequality.Holds, nonnegativeConstraint, value_append]
    simp [apply_ite, ite_mul]

def barycentricSystem {n m : ℕ} (v : Fin m → Fin n → ℚ) : List (Inequality (n + m)) :=
  List.ofFn (nonnegativeConstraint n) ++
    equality (Fin.append (fun _ : Fin n => 0) (fun _ : Fin m => 1)) 1 ++
    (List.ofFn fun i : Fin n =>
      equality (Fin.append (fun k => if k = i then 1 else 0) (fun j => -v j i)) 0).flatten

theorem barycentricSystem_correct {n m : ℕ} (v : Fin m → Fin n → ℚ)
    (x : Fin n → ℝ) (w : Fin m → ℝ) :
    Satisfies (barycentricSystem v) (Fin.append x w) ↔
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        ∑ j, w j • (fun i => (v j i : ℝ)) = x := by
  first
  | rw [barycentricSystem, satisfies_append, satisfies_append, satisfies_ofFn,
      satisfies_equality, satisfies_flatten_ofFn]
    simp only [nonnegativeConstraint_holds]
    have hsum : (∑ k : Fin (n + m),
        ((Fin.append (fun _ : Fin n => (0 : ℚ)) (fun _ : Fin m => 1)) k : ℝ) *
          Fin.append x w k) = ∑ j, w j := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Rat.cast_zero, Rat.cast_one,
        zero_mul, one_mul, Finset.sum_const_zero, zero_add]
    rw [hsum]
    have hcoord : (∀ i : Fin n,
        Satisfies (equality (Fin.append (fun k => if k = i then 1 else 0)
          (fun j => -v j i)) 0) (Fin.append x w)) ↔
        ∑ j, w j • (fun i => (v j i : ℝ)) = x := by
      simp only [satisfies_equality]
      have heval : ∀ i : Fin n,
          (∑ k : Fin (n + m),
            ((Fin.append (fun k => if k = i then (1 : ℚ) else 0) (fun j => -v j i)) k : ℝ) *
              Fin.append x w k) = x i - ∑ j, (v j i : ℝ) * w j := by
        intro i
        rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right, apply_ite, ite_mul,
          Finset.sum_neg_distrib, sub_eq_add_neg]
      simp only [heval, Rat.cast_zero, sub_eq_zero]
      constructor
      · intro h
        funext i
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using (h i).symm
      · intro h i
        have hi := congrFun h i
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi.symm
    rw [hcoord]
    simp only [Rat.cast_one, and_assoc]

/-- A finite executable rational halfspace representation of the hull. -/
def hullHalfspaces {n m : ℕ} (v : Fin m → Fin n → ℚ) : List (Inequality n) :=
  eliminateSuffix n m (barycentricSystem v)

/-- The computed halfspaces describe the literal real convex hull. -/
theorem hullHalfspaces_correct {n m : ℕ} (v : Fin m → Fin n → ℚ) (x : Fin n → ℝ) :
    Satisfies (hullHalfspaces v) x ↔
      x ∈ convexHull ℝ (range (fun j => fun i => (v j i : ℝ))) := by
  first
  | rw [hullHalfspaces, eliminateSuffix_correct, convexHull_range_finiteWeights]
    simp only [Set.mem_setOf_eq, barycentricSystem_correct]

end VolumePolynomials.RationalElimination
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_polytope_representation.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_box_volume.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Certified rational volume approximation

Closed rational halfspaces are tested on the extremal vertices of rational
grid boxes. The inner and outer counts are rational bounds on actual Lebesgue
volume. Their difference tends to zero, including for empty or degenerate
polytopes, because a convex set has null frontier. Searching the decidable
rational gap test therefore gives a terminating executable approximation.
-/

open Set Filter Metric MeasureTheory
open scoped BigOperators Topology

namespace VolumePolynomials.RationalElimination

namespace Inequality

def rationalValue {n : ℕ} (p : Inequality n) (x : Fin n → ℚ) : ℚ :=
  ∑ i, p.coefficient i * x i

theorem value_cast {n : ℕ} (p : Inequality n) (x : Fin n → ℚ) :
    p.value (fun i => (x i : ℝ)) = (p.rationalValue x : ℝ) := by
  first
  | simp [value, rationalValue]

theorem continuous_value {n : ℕ} (p : Inequality n) : Continuous p.value := by
  first
  | change Continuous (fun x : Fin n → ℝ => ∑ i, (p.coefficient i : ℝ) * x i)
    fun_prop

def upperCorner {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) : Fin n → ℚ :=
  fun i => if 0 ≤ p.coefficient i then ((ν i : ℚ) + 1) / (k + 1) else (ν i : ℚ) / (k + 1)

def lowerCorner {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) : Fin n → ℚ :=
  (negative p).upperCorner k ν

end Inequality

noncomputable abbrev cell {n : ℕ} (k : ℕ) (ν : Fin n → ℤ) : BoxIntegral.Box (Fin n) :=
  BoxIntegral.unitPartition.box (k + 1) ν

noncomputable def ambientBox (n R : ℕ) : BoxIntegral.Box (Fin n) :=
  ⟨fun _ => -((R : ℝ) + 1), fun _ => (R : ℝ) + 1,
    fun _ => by linarith [Nat.cast_nonneg (α := ℝ) R]⟩

theorem ambientBox_integral (n R : ℕ) : BoxIntegral.hasIntegralVertices (ambientBox n R) := by
  first
  | exact ⟨fun _ => -((R : ℤ) + 1), fun _ => (R : ℤ) + 1,
      fun _ => by simp [ambientBox], fun _ => by simp [ambientBox]⟩

/-- The explicit finite integer index set; no real-set membership is computed. -/
def gridIndices (n R k : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Ico (-((R : ℤ) + 1) * ((k : ℤ) + 1))
    (((R : ℤ) + 1) * ((k : ℤ) + 1)))

theorem mem_gridIndices_iff {n R k : ℕ} (ν : Fin n → ℤ) :
    ν ∈ gridIndices n R k ↔ cell k ν ≤ ambientBox n R := by
  first
  | have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [gridIndices, Fintype.mem_piFinset, BoxIntegral.Box.le_iff_bounds]
    simp only [Finset.mem_Ico, Pi.le_def, ambientBox, cell,
      BoxIntegral.unitPartition.box_lower, BoxIntegral.unitPartition.box_upper, Nat.cast_add,
      Nat.cast_one]
    constructor
    · intro h
      constructor
      · intro i
        apply (le_div_iff₀ hk).mpr
        exact_mod_cast (h i).1
      · intro i
        apply (div_le_iff₀ hk).mpr
        exact_mod_cast (Int.add_one_le_iff.mpr (h i).2)
    · rintro ⟨hl, hu⟩ i
      constructor
      · exact_mod_cast (le_div_iff₀ hk).mp (hl i)
      · apply Int.add_one_le_iff.mp
        exact_mod_cast (div_le_iff₀ hk).mp (hu i)

theorem index_mem_gridIndices {n R k : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ ambientBox n R) :
    BoxIntegral.unitPartition.index (k + 1) x ∈ gridIndices n R k := by
  first
  | rw [mem_gridIndices_iff]
    exact BoxIntegral.unitPartition.mem_admissibleIndex_iff.mp
      (BoxIntegral.unitPartition.mem_admissibleIndex_of_mem_box (k + 1)
        (ambientBox_integral n R) hx)

theorem upperCorner_mem {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) :
    (fun i => (p.upperCorner k ν i : ℝ)) ∈ BoxIntegral.Box.Icc (cell k ν) := by
  first
  | have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [BoxIntegral.Box.Icc_eq_pi]
    intro i _
    simp only [Inequality.upperCorner, cell, BoxIntegral.unitPartition.box_lower,
      BoxIntegral.unitPartition.box_upper, Set.mem_Icc, Nat.cast_add, Nat.cast_one]
    split_ifs <;> push_cast <;> constructor <;> first | rfl | gcongr <;> linarith

theorem lowerCorner_mem {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) :
    (fun i => (p.lowerCorner k ν i : ℝ)) ∈ BoxIntegral.Box.Icc (cell k ν) :=
  upperCorner_mem (negative p) k ν

theorem value_le_upperCorner {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ)
    {x : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc (cell k ν)) :
    p.value x ≤ (p.rationalValue (p.upperCorner k ν) : ℝ) := by
  first
  | rw [← p.value_cast]
    apply Finset.sum_le_sum
    intro i hi
    have hxi : (cell k ν).lower i ≤ x i ∧ x i ≤ (cell k ν).upper i :=
      ⟨hx.1 i, hx.2 i⟩
    by_cases ha : 0 ≤ p.coefficient i
    · have ha' : 0 ≤ (p.coefficient i : ℝ) := by exact_mod_cast ha
      simpa only [Inequality.upperCorner, if_pos ha, Rat.cast_div, Rat.cast_add,
        Rat.cast_intCast, Rat.cast_natCast, Rat.cast_one, cell,
        BoxIntegral.unitPartition.box_upper, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_left hxi.2 ha'
    · have ha' : (p.coefficient i : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge ha))
      simpa only [Inequality.upperCorner, if_neg ha, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_natCast, Rat.cast_add, Rat.cast_one, cell,
        BoxIntegral.unitPartition.box_lower, Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonpos_left hxi.1 ha'

theorem lowerCorner_le_value {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ)
    {x : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc (cell k ν)) :
    (p.rationalValue (p.lowerCorner k ν) : ℝ) ≤ p.value x := by
  first
  | have h := value_le_upperCorner (negative p) k ν hx
    rw [← Inequality.value_cast, negative_value, negative_value] at h
    rw [← p.value_cast]
    exact neg_le_neg_iff.mp h

def solutionSet {n : ℕ} (S : List (Inequality n)) : Set (Fin n → ℝ) :=
  {x | Satisfies S x}

theorem isClosed_solutionSet {n : ℕ} (S : List (Inequality n)) :
    IsClosed (solutionSet S) := by
  first
  | have heq : solutionSet S =
        ⋂ p : Inequality n, ⋂ (_ : p ∈ S), {x | p.value x ≤ (p.bound : ℝ)} := by
      first
      | ext x
        simp only [solutionSet, Set.mem_setOf_eq, Satisfies, Inequality.Holds, Set.mem_iInter]
    rw [heq]
    exact isClosed_iInter fun p => isClosed_iInter fun _ : p ∈ S =>
      isClosed_le p.continuous_value (continuous_const : Continuous (fun _ : Fin n → ℝ => (p.bound : ℝ)))

theorem convex_solutionSet {n : ℕ} (S : List (Inequality n)) :
    Convex ℝ (solutionSet S) := by
  first
  | intro x hx y hy a b ha hb hab p hp
    have hpX := hx p hp
    have hpY := hy p hp
    have heq : p.value (a • x + b • y) = a * p.value x + b * p.value y := by
      first
      | simp only [Inequality.value, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    change p.value (a • x + b • y) ≤ (p.bound : ℝ)
    rw [heq]
    calc
      _ ≤ a * (p.bound : ℝ) + b * (p.bound : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hpX ha) (mul_le_mul_of_nonneg_left hpY hb)
      _ = (p.bound : ℝ) := by rw [← add_mul, hab, one_mul]

def innerTest {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) : Prop :=
  ∀ p ∈ S, p.rationalValue (p.upperCorner k ν) ≤ p.bound

def outerTest {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) : Prop :=
  ∀ p ∈ S, p.rationalValue (p.lowerCorner k ν) ≤ p.bound

instance innerTest_decidable {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) :
    Decidable (innerTest S k ν) := by unfold innerTest; infer_instance

instance outerTest_decidable {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) :
    Decidable (outerTest S k ν) := by unfold outerTest; infer_instance

theorem innerTest_iff {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) :
    innerTest S k ν ↔ BoxIntegral.Box.Icc (cell k ν) ⊆ solutionSet S := by
  first
  | constructor
    · intro h x hx p hp
      apply (value_le_upperCorner p k ν hx).trans
      exact_mod_cast h p hp
    · intro h p hp
      have hv := h (upperCorner_mem p k ν) p hp
      rw [Inequality.Holds, Inequality.value_cast] at hv
      exact_mod_cast hv

theorem outerTest_of_mem {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ)
    {x : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc (cell k ν)) (hs : x ∈ solutionSet S) :
    outerTest S k ν := by
  first
  | intro p hp
    have h := (lowerCorner_le_value p k ν hx).trans (hs p hp)
    exact_mod_cast h

def innerIndices {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : Finset (Fin n → ℤ) :=
  (gridIndices n R k).filter (innerTest S k)

def outerIndices {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : Finset (Fin n → ℤ) :=
  (gridIndices n R k).filter (outerTest S k)

noncomputable def gridUnion {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  ⋃ ν ∈ A, (cell k ν : Set (Fin n → ℝ))

theorem measurableSet_gridUnion {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) :
    MeasurableSet (gridUnion k A) := by
  first
  | exact Finset.measurableSet_biUnion A (fun ν _ => (cell k ν).measurableSet_coe)

theorem mem_gridUnion_iff {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) (x : Fin n → ℝ) :
    x ∈ gridUnion k A ↔ BoxIntegral.unitPartition.index (k + 1) x ∈ A := by
  first
  | simp only [gridUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨ν, hν, hx⟩
      have heq := BoxIntegral.unitPartition.mem_box_iff_index.mp hx
      rw [heq]
      exact hν
    · intro h
      exact ⟨_, h, BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl⟩

theorem gridUnion_subset_ambient {n R k : ℕ} {A : Finset (Fin n → ℤ)}
    (hA : A ⊆ gridIndices n R k) : gridUnion k A ⊆ ambientBox n R := by
  first
  | intro x hx
    simp only [gridUnion, Set.mem_iUnion] at hx
    obtain ⟨ν, hν, hx⟩ := hx
    exact (mem_gridIndices_iff ν).mp (hA hν) hx

theorem volume_gridUnion {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) :
    volume.real (gridUnion k A) = (A.card : ℝ) / ((k : ℝ) + 1) ^ n := by
  first
  | rw [gridUnion, measureReal_biUnion_finset
      (h := fun ν _ ↦ (cell k ν).isBounded.measure_lt_top.ne)]
    · simp [measureReal_def, cell, BoxIntegral.unitPartition.volume_box,
        div_eq_mul_inv, ENNReal.toReal_add]
    · intro ν hν ν' hν' hne
      exact BoxIntegral.unitPartition.disjoint.mp hne
    · intro ν hν
      exact (cell k ν).measurableSet_coe

def lowerVolume {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : ℚ :=
  ((innerIndices S R k).card : ℚ) / ((k : ℚ) + 1) ^ n

def upperVolume {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : ℚ :=
  ((outerIndices S R k).card : ℚ) / ((k : ℚ) + 1) ^ n

theorem lowerVolume_eq {n : ℕ} (S : List (Inequality n)) (R k : ℕ) :
    (lowerVolume S R k : ℝ) = volume.real (gridUnion k (innerIndices S R k)) := by
  first
  | rw [volume_gridUnion]
    simp [lowerVolume]

theorem upperVolume_eq {n : ℕ} (S : List (Inequality n)) (R k : ℕ) :
    (upperVolume S R k : ℝ) = volume.real (gridUnion k (outerIndices S R k)) := by
  first
  | rw [volume_gridUnion]
    simp [upperVolume]

theorem innerUnion_subset {n : ℕ} (S : List (Inequality n)) (R k : ℕ) :
    gridUnion k (innerIndices S R k) ⊆ solutionSet S := by
  first
  | intro x hx
    simp only [gridUnion, Set.mem_iUnion] at hx
    obtain ⟨ν, hν, hx⟩ := hx
    exact (innerTest_iff S k ν).mp (Finset.mem_filter.mp hν).2
      (BoxIntegral.Box.coe_subset_Icc hx)

theorem subset_outerUnion {n : ℕ} (S : List (Inequality n)) (R k : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) :
    solutionSet S ⊆ gridUnion k (outerIndices S R k) := by
  first
  | intro x hx
    rw [mem_gridUnion_iff]
    exact Finset.mem_filter.mpr ⟨index_mem_gridIndices (hbound hx),
      outerTest_of_mem S k _ (BoxIntegral.Box.coe_subset_Icc
        (BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl)) hx⟩

theorem volume_bounds {n : ℕ} (S : List (Inequality n)) (R k : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) :
    (lowerVolume S R k : ℝ) ≤ volume.real (solutionSet S) ∧
      volume.real (solutionSet S) ≤ (upperVolume S R k : ℝ) := by
  first
  | rw [lowerVolume_eq, upperVolume_eq]
    constructor
    · exact measureReal_mono (innerUnion_subset S R k)
        ((ambientBox n R).isBounded.subset hbound).measure_lt_top.ne
    · exact measureReal_mono (subset_outerUnion S R k hbound)
        ((ambientBox n R).isBounded.subset
          (gridUnion_subset_ambient (Finset.filter_subset _ _))).measure_lt_top.ne

theorem eventually_mem_innerUnion {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) {x : Fin n → ℝ}
    (hx : x ∈ interior (solutionSet S)) :
    ∀ᶠ k in atTop, x ∈ gridUnion k (innerIndices S R k) := by
  first
  | obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hevent := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)
    filter_upwards [hevent] with k hk
    rw [mem_gridUnion_iff]
    refine Finset.mem_filter.mpr ⟨index_mem_gridIndices (hbound (interior_subset hx)), ?_⟩
    rw [innerTest_iff]
    intro y hy
    apply interior_subset (hball ?_)
    apply (dist_le_diam_of_mem (BoxIntegral.Box.isBounded_Icc _) hy
      (BoxIntegral.Box.coe_subset_Icc
        (BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl))).trans_lt
    exact (BoxIntegral.unitPartition.diam_boxIcc (k + 1) _).trans_lt (by simpa using hk)

theorem lowerCorner_index_tendsto {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) :
    Tendsto (fun k => fun i =>
      (p.lowerCorner k (BoxIntegral.unitPartition.index (k + 1) x) i : ℝ)) atTop (𝓝 x) := by
  first
  | apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨N, fun k hk => ?_⟩
    apply (dist_le_diam_of_mem (BoxIntegral.Box.isBounded_Icc _) (lowerCorner_mem p k _)
      (BoxIntegral.Box.coe_subset_Icc
        (BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl))).trans_lt
    exact (BoxIntegral.unitPartition.diam_boxIcc (k + 1) _).trans_lt (by simpa using hN k hk)

theorem eventually_notMem_outerUnion {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    {x : Fin n → ℝ} (hx : x ∉ solutionSet S) :
    ∀ᶠ k in atTop, x ∉ gridUnion k (outerIndices S R k) := by
  first
  | obtain ⟨p, hp, hpx⟩ : ∃ p ∈ S, (p.bound : ℝ) < p.value x := by
      first
      | simpa only [solutionSet, Set.mem_setOf_eq, Satisfies, Inequality.Holds,
          not_forall, not_le, exists_prop] using hx
    have hevent := (p.continuous_value.tendsto x |>.comp (lowerCorner_index_tendsto p x)).eventually
      (lt_mem_nhds hpx)
    filter_upwards [hevent] with k hk hxk
    rw [mem_gridUnion_iff] at hxk
    have htest := (Finset.mem_filter.mp hxk).2 p hp
    dsimp only [Function.comp_def] at hk
    rw [Inequality.value_cast] at hk
    exact (not_lt_of_ge (by exact_mod_cast htest)) hk

theorem tendsto_volume_bounds {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) :
    Tendsto (fun k => (lowerVolume S R k : ℝ)) atTop (𝓝 (volume.real (solutionSet S))) ∧
    Tendsto (fun k => (upperVolume S R k : ℝ)) atTop (𝓝 (volume.real (solutionSet S))) := by
  first
  | have hfinite : volume (solutionSet S) ≠ ⊤ :=
      ((ambientBox n R).isBounded.subset hbound).measure_lt_top.ne
    have hnull := (convex_solutionSet S).addHaar_frontier volume
    have hae : ∀ᵐ x ∂volume, x ∉ frontier (solutionSet S) :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    have hinner : Tendsto (fun k => volume (gridUnion k (innerIndices S R k)))
        atTop (𝓝 (volume (solutionSet S))) := by
      first
      | apply tendsto_measure_of_ae_tendsto_indicator atTop (isClosed_solutionSet S).measurableSet
          (fun k => measurableSet_gridUnion k _) (ambientBox n R).measurableSet_coe
          (ambientBox n R).isBounded.measure_lt_top.ne
        · exact Eventually.of_forall (fun k => gridUnion_subset_ambient (Finset.filter_subset _ _))
        · filter_upwards [hae] with x hx
          by_cases hxS : x ∈ solutionSet S
          · have hxi := (mem_interior_iff_notMem_frontier hxS).mpr hx
            filter_upwards [eventually_mem_innerUnion S R hbound hxi] with k hk
            exact iff_of_true hk hxS
          · exact Eventually.of_forall (fun k => iff_of_false
              (fun h => hxS (innerUnion_subset S R k h)) hxS)
    have houter : Tendsto (fun k => volume (gridUnion k (outerIndices S R k)))
        atTop (𝓝 (volume (solutionSet S))) := by
      first
      | apply tendsto_measure_of_ae_tendsto_indicator atTop (isClosed_solutionSet S).measurableSet
          (fun k => measurableSet_gridUnion k _) (ambientBox n R).measurableSet_coe
          (ambientBox n R).isBounded.measure_lt_top.ne
        · exact Eventually.of_forall (fun k => gridUnion_subset_ambient (Finset.filter_subset _ _))
        · filter_upwards [hae] with x hx
          by_cases hxS : x ∈ solutionSet S
          · exact Eventually.of_forall (fun k => iff_of_true (subset_outerUnion S R k hbound hxS) hxS)
          · filter_upwards [eventually_notMem_outerUnion S R hxS] with k hk
            exact iff_of_false hk hxS
    constructor
    · simpa only [Function.comp_def, lowerVolume_eq, measureReal_def] using
        (ENNReal.tendsto_toReal hfinite).comp hinner
    · simpa only [Function.comp_def, upperVolume_eq, measureReal_def] using
        (ENNReal.tendsto_toReal hfinite).comp houter

theorem exists_gap_lt {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) (ε : ℚ) (hε : 0 < ε) :
    ∃ k, upperVolume S R k - lowerVolume S R k < ε := by
  first
  | have he : 0 < (ε : ℝ) := by exact_mod_cast hε
    have h := (tendsto_volume_bounds S R hbound).2.sub (tendsto_volume_bounds S R hbound).1
    rw [sub_self] at h
    obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds he)).exists
    exact ⟨k, by exact_mod_cast hk⟩

/-- A terminating rational-arithmetic search, using only the proved existence
of an accepted index as its termination certificate. -/
def approximateVolume {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) (ε : ℚ) (hε : 0 < ε) : ℚ :=
  lowerVolume S R (Nat.find (exists_gap_lt S R hbound ε hε))

theorem approximateVolume_correct {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) (ε : ℚ) (hε : 0 < ε) :
    |(approximateVolume S R hbound ε hε : ℝ) - volume.real (solutionSet S)| < (ε : ℝ) := by
  first
  | let k := Nat.find (exists_gap_lt S R hbound ε hε)
    have hk := Nat.find_spec (exists_gap_lt S R hbound ε hε)
    have hb := volume_bounds S R k hbound
    have hg : (upperVolume S R k : ℝ) - (lowerVolume S R k : ℝ) < (ε : ℝ) := by
      first
      | exact_mod_cast hk
    change |(lowerVolume S R k : ℝ) - volume.real (solutionSet S)| < (ε : ℝ)
    rw [abs_of_nonpos (sub_nonpos.mpr hb.1)]
    linarith

end VolumePolynomials.RationalElimination
end -- closes the original EOF section from source line 13
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_box_volume.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_interpolation.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# Explicit rational extraction of every coefficient

Substitution `tᵢ = z^((d+2)^i)` sends distinct degree-`d` monomials to distinct
powers of `z`, all below `(d+2)^n`. Ordinary univariate Lagrange interpolation
at the positive integers then extracts every coefficient by a fixed rational
linear combination of volume evaluations. The larger sampling set avoids
any unproved multivariate interpolation theorem.
-/

open Finset Polynomial
open scoped BigOperators

namespace VolumePolynomials

def coefficientCode {n d : ℕ} (α : MultiIndex n d) : ℕ :=
  Nat.ofDigits (d + 2) (List.ofFn fun i => (α.1 i : ℕ))

def interpolationSize (n d : ℕ) : ℕ := (d + 2) ^ n

theorem coefficientCode_lt {n d : ℕ} (α : MultiIndex n d) :
    coefficientCode α < interpolationSize n d := by
  first
  | have h := Nat.ofDigits_lt_base_pow_length (b := d + 2) (by omega)
      (l := List.ofFn fun i => (α.1 i : ℕ)) (by
        intro k hk
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
        exact (α.1 i).isLt.trans (by omega))
    simpa only [coefficientCode, interpolationSize, List.length_ofFn] using h

theorem coefficientCode_injective (n d : ℕ) :
    Function.Injective (coefficientCode (n := n) (d := d)) := by
  first
  | intro α β h
    have hlist := Nat.ofDigits_inj_of_len_eq (b := d + 2) (by omega)
      (by simp : (List.ofFn fun i => (α.1 i : ℕ)).length =
        (List.ofFn fun i => (β.1 i : ℕ)).length)
      (by
        intro k hk
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
        exact (α.1 i).isLt.trans (by omega))
      (by
        intro k hk
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
        exact (β.1 i).isLt.trans (by omega)) h
    have hfun := List.ofFn_injective hlist
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun hfun i)

theorem coefficientCode_eq_sum {n d : ℕ} (α : MultiIndex n d) :
    coefficientCode α = ∑ i : Fin n, (α.1 i : ℕ) * (d + 2) ^ (i : ℕ) := by
  first
  | have hmap : (List.ofFn fun i => (α.1 i : ℕ)).mapIdx
        (fun i a => a * (d + 2) ^ i) =
        List.ofFn (fun i : Fin n => (α.1 i : ℕ) * (d + 2) ^ (i : ℕ)) := by
      apply List.ext_getElem
      · simp
      · intro i hi hi'
        simp
    rw [coefficientCode, Nat.ofDigits_eq_sum_mapIdx, hmap, List.sum_ofFn]

def interpolationNode {n d : ℕ} (j : Fin (interpolationSize n d)) : ℚ :=
  (j.val : ℚ) + 1

def interpolationWeight {n d : ℕ} (j : Fin (interpolationSize n d)) (i : Fin n) : ℚ :=
  interpolationNode j ^ ((d + 2) ^ (i : ℕ))

/-- Coefficients of the product of the normalized linear factors
`(X-a)/(x-a)`. This recursion uses only executable rational arithmetic. -/
def lagrangeCoefficient (x : ℚ) : List ℚ → ℕ → ℚ
  | [], m => if m = 0 then 1 else 0
  | a :: l, 0 => (x - a)⁻¹ * (-(a * lagrangeCoefficient x l 0))
  | a :: l, m + 1 =>
      (x - a)⁻¹ * (lagrangeCoefficient x l m - a * lagrangeCoefficient x l (m + 1))

theorem lagrangeCoefficient_eq (x : ℚ) (l : List ℚ) (m : ℕ) :
    lagrangeCoefficient x l m =
      ((l.map (Lagrange.basisDivisor x)).prod).coeff m := by
  first
  | induction l generalizing m with
    | nil => simp [lagrangeCoefficient, Polynomial.coeff_one]
    | cons a l ih =>
        cases m with
        | zero =>
            simp only [lagrangeCoefficient, List.map_cons, List.prod_cons,
              Lagrange.basisDivisor, mul_assoc, sub_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub, ih]
        | succ m =>
            simp only [lagrangeCoefficient, List.map_cons, List.prod_cons,
              Lagrange.basisDivisor, mul_assoc, sub_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_sub, Polynomial.coeff_X_mul, ih]

/-- Every arithmetic entry is rational, with a finite, executable formula.
The definition does not call Mathlib's noncomputable polynomial operations. -/
def coefficientExtractionWeight {n d : ℕ} (α : MultiIndex n d)
    (j : Fin (interpolationSize n d)) : ℚ :=
  lagrangeCoefficient (interpolationNode j)
    (((List.finRange (interpolationSize n d)).filter (fun k => decide (k ≠ j))).map
      interpolationNode) (coefficientCode α)

/-- The executable recursion computes the exact Lagrange coefficient. -/
theorem coefficientExtractionWeight_eq {n d : ℕ} (α : MultiIndex n d)
    (j : Fin (interpolationSize n d)) :
    coefficientExtractionWeight α j =
      (Lagrange.basis Finset.univ (interpolationNode (n := n) (d := d)) j).coeff
        (coefficientCode α) := by
  first
  | let l := (List.finRange (interpolationSize n d)).filter (fun k => decide (k ≠ j))
    have hl : l.Nodup := (List.nodup_finRange _).filter _
    have hs : l.toFinset = (Finset.univ : Finset (Fin (interpolationSize n d))).erase j := by
      ext k
      simp [l, and_comm]
    unfold coefficientExtractionWeight
    rw [lagrangeCoefficient_eq]
    simp only [List.map_map]
    rw [← List.prod_toFinset _ hl, hs]
    rfl

theorem interpolationNode_pos {n d : ℕ} (j : Fin (interpolationSize n d)) :
    0 < interpolationNode j := by
  first
  | dsimp [interpolationNode]
    positivity

theorem interpolationWeight_pos {n d : ℕ} (j : Fin (interpolationSize n d)) (i : Fin n) :
    0 < interpolationWeight j i := pow_pos (interpolationNode_pos j) _

noncomputable def codedPolynomial {n d : ℕ} (c : Coefficients n d) : Polynomial ℝ :=
  ∑ α, Polynomial.monomial (coefficientCode α) (c α)

theorem codedPolynomial_coeff {n d : ℕ} (c : Coefficients n d) (α : MultiIndex n d) :
    (codedPolynomial c).coeff (coefficientCode α) = c α := by
  first
  | classical
    simp only [codedPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      (coefficientCode_injective n d).eq_iff]
    simp

theorem codedPolynomial_degree_lt {n d : ℕ} (c : Coefficients n d) :
    (codedPolynomial c).degree < interpolationSize n d := by
  first
  | classical
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [codedPolynomial, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro α _
    exact Polynomial.coeff_monomial_of_ne (c α)
      (ne_of_gt ((coefficientCode_lt α).trans_le hm))

theorem codedPolynomial_eval {n d : ℕ} (c : Coefficients n d) (z : ℝ) :
    (codedPolynomial c).eval z = evaluate c (fun i => z ^ ((d + 2) ^ (i : ℕ))) := by
  first
  | classical
    simp only [codedPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial, evaluate]
    apply Finset.sum_congr rfl
    intro α _
    rw [coefficientCode_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, Nat.mul_comm]

theorem map_rational_lagrange_basis {n d : ℕ}
    (j : Fin (interpolationSize n d)) :
    Polynomial.map (algebraMap ℚ ℝ)
      (Lagrange.basis Finset.univ (interpolationNode (n := n) (d := d)) j) =
      Lagrange.basis Finset.univ (fun k : Fin (interpolationSize n d) =>
        (interpolationNode k : ℝ)) j := by
  first
  | classical
    simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod,
      Polynomial.map_mul, Polynomial.map_sub]

/-- Exact coefficient recovery from a fixed finite list of strictly positive
integer weight vectors. There is no coefficient omission or bounded parameter
restriction in this statement. -/
theorem coefficient_eq_rational_samples {n d : ℕ} (c : Coefficients n d)
    (α : MultiIndex n d) :
    c α = ∑ j : Fin (interpolationSize n d),
      (coefficientExtractionWeight α j : ℝ) *
        evaluate c (fun i => (interpolationWeight j i : ℝ)) := by
  first
  | classical
    have hnode : Set.InjOn (fun j : Fin (interpolationSize n d) =>
        (interpolationNode j : ℝ))
        (↑(Finset.univ : Finset (Fin (interpolationSize n d))) : Set _) := by
      intro i _ j _ hij
      apply Fin.ext
      have hrat : interpolationNode i = interpolationNode j := Rat.cast_injective hij
      have hval : (i.val : ℚ) = (j.val : ℚ) := add_right_cancel hrat
      exact Nat.cast_injective hval
    have hdeg : (codedPolynomial c).degree <
        (Finset.univ : Finset (Fin (interpolationSize n d))).card := by
      simpa using codedPolynomial_degree_lt c
    have hp := Lagrange.eq_interpolate (f := codedPolynomial c) hnode hdeg
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (coefficientCode α)) hp
    rw [codedPolynomial_coeff, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
    refine hcoeff.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Polynomial.coeff_C_mul, codedPolynomial_eval]
    have hw : (Lagrange.basis Finset.univ
        (fun k : Fin (interpolationSize n d) => (interpolationNode k : ℝ)) j).coeff
          (coefficientCode α) = (coefficientExtractionWeight α j : ℝ) := by
      rw [← map_rational_lagrange_basis, Polynomial.coeff_map]
      exact congrArg (fun q : ℚ => (q : ℝ)) (coefficientExtractionWeight_eq α j).symm
    rw [hw, mul_comm]
    simp only [interpolationWeight, Rat.cast_pow]

def coefficientExtractionBound (n d : ℕ) : ℚ :=
  ∑ α : MultiIndex n d, ∑ j : Fin (interpolationSize n d),
    |coefficientExtractionWeight α j|

theorem coefficientExtractionBound_nonneg (n d : ℕ) :
    0 ≤ coefficientExtractionBound n d :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

/-- The interpolation formula supplies an explicit rational modulus for
coefficient error from uniformly bounded sample-evaluation errors. -/
theorem abs_coefficient_sub_le_of_samples {n d : ℕ} (c c' : Coefficients n d)
    {η : ℝ} (hη : 0 ≤ η)
    (hsample : ∀ j : Fin (interpolationSize n d),
      |evaluate c (fun i => (interpolationWeight j i : ℝ)) -
        evaluate c' (fun i => (interpolationWeight j i : ℝ))| ≤ η)
    (α : MultiIndex n d) :
    |c α - c' α| ≤ (coefficientExtractionBound n d : ℝ) * η := by
  first
  | classical
    rw [coefficient_eq_rational_samples c α, coefficient_eq_rational_samples c' α,
      ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin (interpolationSize n d),
          |(coefficientExtractionWeight α j : ℝ)| * η := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hsample j) (abs_nonneg _)
      _ = (∑ j : Fin (interpolationSize n d),
          |(coefficientExtractionWeight α j : ℝ)|) * η := (Finset.sum_mul _ _ _).symm
      _ ≤ (coefficientExtractionBound n d : ℝ) * η := by
        apply mul_le_mul_of_nonneg_right _ hη
        simp only [coefficientExtractionBound, Rat.cast_sum, Rat.cast_abs]
        exact Finset.single_le_sum
          (fun β _ => Finset.sum_nonneg (fun j _ =>
            abs_nonneg (coefficientExtractionWeight β j : ℝ)))
          (Finset.mem_univ α)

end VolumePolynomials
end -- closes the original EOF section from source line 12
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_interpolation.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_hull_sampling.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Executable samples for rational vertex lists

All lists used in the algorithm have explicit order. In particular no
noncomputable conversion from a finset to a list is used. Actual finite
Minkowski sums are represented by all finite choices of one listed vertex
from each summand; their volume samples are computed with the certified
box-counting search.
-/

open Set Finset MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.RationalHulls

abbrev RationalPoint (d : ℕ) := Fin d → ℚ

def realPoint {d : ℕ} (x : RationalPoint d) : Space d := fun i => (x i : ℝ)

theorem realPoint_zero (d : ℕ) : realPoint (0 : RationalPoint d) = (0 : Space d) := by
  first
  | funext i
    change ((0 : ℚ) : ℝ) = 0
    exact Rat.cast_zero

def vertices {d : ℕ} (L : List (RationalPoint d)) : Set (Space d) :=
  realPoint '' {x | x ∈ L}

def hull {d : ℕ} (L : List (RationalPoint d)) : Set (Space d) := convexHull ℝ (vertices L)

theorem vertices_finite {d : ℕ} (L : List (RationalPoint d)) : (vertices L).Finite := by
  first
  | simpa only [vertices, List.coe_toFinset] using L.toFinset.finite_toSet.image realPoint

theorem vertices_eq_range {d : ℕ} (L : List (RationalPoint d)) :
    vertices L = range (fun i : Fin L.length => realPoint (L.get i)) := by
  first
  | ext x
    simp only [vertices, Set.mem_image, Set.mem_setOf_eq, List.mem_iff_get, Set.mem_range]
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨L.get i, ⟨i, rfl⟩, rfl⟩

noncomputable def body {d : ℕ} (L : List (RationalPoint d)) (hL : 0 ∈ L) : Body d where
  carrier := hull L
  convex' := convex_convexHull ℝ _
  isCompact' := (vertices_finite L).isCompact_convexHull ℝ
  nonempty' := ⟨(0 : Space d),
    subset_convexHull ℝ _ ⟨(0 : RationalPoint d), hL, realPoint_zero d⟩⟩

theorem zero_mem_body {d : ℕ} (L : List (RationalPoint d)) (hL : 0 ∈ L) :
    (0 : Space d) ∈ body L hL :=
  subset_convexHull ℝ _ ⟨(0 : RationalPoint d), hL, realPoint_zero d⟩

theorem body_subset_box {d : ℕ} (L : List (RationalPoint d)) (hL : 0 ∈ L)
    (R : ℚ) (hbox : ∀ v ∈ L, ∀ i, |v i| ≤ R) :
    (body L hL : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)) := by
  first
  | apply convexHull_min _ (convex_Icc _ _)
    rintro x ⟨v, hv, rfl⟩
    constructor
    · intro i
      have h := (abs_le.mp (hbox v hv i)).1
      change -(R : ℝ) ≤ (v i : ℝ)
      exact_mod_cast h
    · intro i
      have h := (abs_le.mp (hbox v hv i)).2
      change (v i : ℝ) ≤ (R : ℝ)
      exact_mod_cast h

def radiusBound {d : ℕ} (L : List (RationalPoint d)) : ℚ :=
  (L.map (fun v => ∑ i, |v i|)).sum

def integerRadius {d : ℕ} (L : List (RationalPoint d)) : ℕ := ⌈radiusBound L⌉₊

theorem abs_le_radiusBound {d : ℕ} (L : List (RationalPoint d))
    {v : RationalPoint d} (hv : v ∈ L) (i : Fin d) : |v i| ≤ radiusBound L := by
  first
  | apply (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)).trans
    exact List.single_le_sum (by
      intro q hq
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
      exact Finset.sum_nonneg (fun j _ => abs_nonneg (w j))) _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

theorem hull_subset_ambient {d : ℕ} (L : List (RationalPoint d)) :
    hull L ⊆ RationalElimination.ambientBox d (integerRadius L) := by
  first
  | have hclosed : hull L ⊆ Icc (fun _ : Fin d => -(integerRadius L : ℝ))
        (fun _ => (integerRadius L : ℝ)) := by
      apply convexHull_min _ (convex_Icc _ _)
      rintro x ⟨v, hv, rfl⟩
      have hcoord (i : Fin d) : |realPoint v i| ≤ (integerRadius L : ℝ) := by
        have h := (abs_le_radiusBound L hv i).trans (Nat.le_ceil (radiusBound L))
        change |(v i : ℝ)| ≤ (integerRadius L : ℝ)
        rw [← Rat.cast_abs]
        exact_mod_cast h
      exact ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩
    intro x hx i
    have h := hclosed hx
    exact ⟨by change -((integerRadius L : ℝ) + 1) < x i; linarith [h.1 i],
      by change x i ≤ (integerRadius L : ℝ) + 1; linarith [h.2 i]⟩

theorem halfspaces_solution_eq_hull {d : ℕ} (L : List (RationalPoint d)) :
    RationalElimination.solutionSet (RationalElimination.hullHalfspaces L.get) = hull L := by
  first
  | ext x
    rw [RationalElimination.solutionSet, Set.mem_setOf_eq,
      RationalElimination.hullHalfspaces_correct, hull, vertices_eq_range]
    rfl

/-- The radius and every halfspace are computed from the given finite list. -/
def approximateHullVolume {d : ℕ} (L : List (RationalPoint d)) (ε : ℚ) (hε : 0 < ε) : ℚ :=
  RationalElimination.approximateVolume (RationalElimination.hullHalfspaces L.get)
    (integerRadius L) (by rw [halfspaces_solution_eq_hull]; exact hull_subset_ambient L) ε hε

theorem approximateHullVolume_correct {d : ℕ} (L : List (RationalPoint d))
    (ε : ℚ) (hε : 0 < ε) :
    |(approximateHullVolume L ε hε : ℝ) - volume.real (hull L)| < (ε : ℝ) := by
  first
  | unfold approximateHullVolume
    simpa only [halfspaces_solution_eq_hull] using
      RationalElimination.approximateVolume_correct
        (RationalElimination.hullHalfspaces L.get) (integerRadius L)
        (by rw [halfspaces_solution_eq_hull]; exact hull_subset_ambient L) ε hε

/-- Ordered finite Cartesian products. -/
def selections {α : Type*} : {n : ℕ} → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | n + 1, L => (L 0).flatMap (fun a => (selections (Fin.tail L)).map (Fin.cons a))

theorem mem_selections {α : Type*} {n : ℕ} (L : Fin n → List α) (f : Fin n → α) :
    f ∈ selections L ↔ ∀ i, f i ∈ L i := by
  first
  | induction n with
    | zero =>
        simp only [selections, List.mem_singleton]
        constructor
        · intro _ i
          exact Fin.elim0 i
        · intro _
          funext i
          exact Fin.elim0 i
    | succ n ih =>
        simp only [selections, List.mem_flatMap, List.mem_map]
        constructor
        · rintro ⟨a, ha, g, hg, rfl⟩ i
          cases i using Fin.cases with
          | zero => exact ha
          | succ i => exact (ih (Fin.tail L) g).mp hg i
        · intro h
          exact ⟨f 0, h 0, Fin.tail f, (ih (Fin.tail L) (Fin.tail f)).mpr (fun i => h i.succ),
            Fin.cons_self_tail f⟩

def weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) : List (RationalPoint d) :=
  (selections L).map (fun f => ∑ i, t i • f i)

theorem mem_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) (v : RationalPoint d) :
    v ∈ weightedVertices L t ↔ ∃ f : Fin n → RationalPoint d,
      (∀ i, f i ∈ L i) ∧ ∑ i, t i • f i = v := by
  first
  | simp only [weightedVertices, List.mem_map, mem_selections]

theorem zero_mem_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (hL : ∀ i, 0 ∈ L i) (t : Fin n → ℚ) : 0 ∈ weightedVertices L t := by
  first
  | exact Iff.mpr (mem_weightedVertices L t 0) ⟨fun _ => 0, hL, by simp⟩

theorem vertices_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) :
    vertices (weightedVertices L t) = ∑ i, (t i : ℝ) • vertices (L i) := by
  first
  | classical
    ext x
    rw [Set.mem_fintype_sum]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨f, hf, rfl⟩ := Iff.mp (mem_weightedVertices L t v) hv
      refine ⟨fun i => (t i : ℝ) • realPoint (f i), ?_, ?_⟩
      · intro i
        exact ⟨realPoint (f i), ⟨f i, hf i, rfl⟩, rfl⟩
      · ext j
        simp [realPoint]
    · rintro ⟨a, ha, rfl⟩
      have hpoints : ∀ i, ∃ q ∈ L i, (t i : ℝ) • realPoint q = a i := by
        intro i
        obtain ⟨y, ⟨q, hq, rfl⟩, hqy⟩ := ha i
        exact ⟨q, hq, hqy⟩
      choose q hq hqa using hpoints
      refine ⟨∑ i, t i • q i, Iff.mpr (mem_weightedVertices L t _) ⟨q, hq, rfl⟩, ?_⟩
      rw [show (∑ i, a i) = ∑ i, (t i : ℝ) • realPoint (q i) by simp only [hqa]]
      ext j
      simp [realPoint]

theorem hull_weightedVertices {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (t : Fin n → ℚ) :
    hull (weightedVertices L t) = ∑ i, (t i : ℝ) • hull (L i) := by
  first
  | rw [hull, vertices_weightedVertices, convexHull_sum]
    simp only [convexHull_smul, hull]

theorem weightedSum_body {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (hL : ∀ i, 0 ∈ L i) (t : Fin n → ℚ) :
    (weightedSum (fun i => body (L i) (hL i)) (fun i => (t i : ℝ)) : Set (Space d)) =
      hull (weightedVertices L t) := by
  first
  | rw [weightedSum, coe_sum_body, hull_weightedVertices]
    rfl

/-- Pure rational approximate coefficient vector recovered from all prescribed
positive rational samples. -/
def approximateCoefficients {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (ε : ℚ) (hε : 0 < ε) : MultiIndex n d → ℚ :=
  fun α => ∑ j : Fin (interpolationSize n d), coefficientExtractionWeight α j *
    approximateHullVolume (weightedVertices L (interpolationWeight j)) ε hε

theorem approximateCoefficients_correct {n d : ℕ} (L : Fin n → List (RationalPoint d))
    (hL : ∀ i, 0 ∈ L i) {c : Coefficients n d}
    (hc : Realizes (fun i => body (L i) (hL i)) c) (ε : ℚ) (hε : 0 < ε)
    (α : MultiIndex n d) :
    |(approximateCoefficients L ε hε α : ℝ) - c α| ≤
      (coefficientExtractionBound n d : ℝ) * (ε : ℝ) := by
  first
  | rw [coefficient_eq_rational_samples c α]
    simp only [approximateCoefficients, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j : Fin (interpolationSize n d),
          |(coefficientExtractionWeight α j : ℝ)| * (ε : ℝ) := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, abs_mul, hc _ (fun i => by exact_mod_cast (interpolationWeight_pos j i).le)]
        change |(coefficientExtractionWeight α j : ℝ)| *
          |(approximateHullVolume _ ε hε : ℝ) - volume.real
            (weightedSum (fun i => body (L i) (hL i))
              (fun i => (interpolationWeight j i : ℝ)) : Set (Space d))| ≤ _
        rw [weightedSum_body]
        exact mul_le_mul_of_nonneg_left (approximateHullVolume_correct _ ε hε).le (abs_nonneg _)
      _ = (∑ j : Fin (interpolationSize n d), |(coefficientExtractionWeight α j : ℝ)|) * (ε : ℝ) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (coefficientExtractionBound n d : ℝ) * (ε : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast hε.le)
        simp only [coefficientExtractionBound, Rat.cast_sum, Rat.cast_abs]
        exact Finset.single_le_sum
          (fun β _ => Finset.sum_nonneg (fun j _ => abs_nonneg (coefficientExtractionWeight β j : ℝ)))
          (Finset.mem_univ α)

end VolumePolynomials.RationalHulls
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_hull_sampling.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_grid_bodies.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Finite rational grids for every bounded convex body

The enumerable objects are ordered sublists of a finite rational grid,
containing the origin. Every compact convex body in the prescribed box and
containing the origin has a listed convex hull at Hausdorff distance at most
`1/(k+1)`. The approximation theorem covers all dimensions and degenerate bodies.
-/

open Set Metric
open scoped BigOperators Pointwise

namespace VolumePolynomials.RationalHulls

def coordinateGrid (R k : ℕ) : List ℚ :=
  List.ofFn (fun i : Fin (2 * R * (k + 1) + 1) =>
    ((i.val : ℚ) - (R : ℚ) * (k + 1)) / (k + 1))

theorem zero_mem_coordinateGrid (R k : ℕ) : (0 : ℚ) ∈ coordinateGrid R k := by
  first
  | apply List.mem_ofFn.mpr
    refine ⟨⟨R * (k + 1),
      Nat.lt_succ_of_le (Nat.mul_le_mul_right (k + 1) (by omega))⟩, ?_⟩
    simp

theorem abs_le_of_mem_coordinateGrid {R k : ℕ} {q : ℚ}
    (hq : q ∈ coordinateGrid R k) : |q| ≤ (R : ℚ) := by
  first
  | obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    have hk : 0 < (k : ℚ) + 1 := by positivity
    have hi : (i.val : ℚ) ≤ 2 * (R : ℚ) * ((k : ℚ) + 1) := by
      exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have hi0 : 0 ≤ (i.val : ℚ) := by positivity
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ hk).mpr
      nlinarith
    · apply (div_le_iff₀ hk).mpr
      nlinarith

theorem exists_coordinateGrid_near {R k : ℕ} {x : ℝ}
    (hx : -(R : ℝ) ≤ x ∧ x ≤ (R : ℝ)) :
    ∃ q ∈ coordinateGrid R k, |x - (q : ℝ)| ≤ 1 / ((k : ℝ) + 1) := by
  first
  | let a : ℝ := ((k : ℝ) + 1) * (x + (R : ℝ))
    have ha : 0 ≤ a := mul_nonneg (by positivity) (by linarith)
    have hb : a ≤ (2 * R * (k + 1) : ℕ) := by
      dsimp [a]
      push_cast
      nlinarith
    let i : Fin (2 * R * (k + 1) + 1) :=
      ⟨⌊a⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hb)⟩
    let q : ℚ := ((i.val : ℚ) - (R : ℚ) * (k + 1)) / (k + 1)
    refine ⟨q, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hlo := Nat.floor_le ha
    have hhi := Nat.lt_floor_add_one a
    have hq : (q : ℝ) * ((k : ℝ) + 1) = (⌊a⌋₊ : ℝ) - (R : ℝ) * ((k : ℝ) + 1) := by
      dsimp [q, i]
      push_cast
      exact div_mul_cancel₀ _ hk.ne'
    have hnonneg : 0 ≤ x - (q : ℝ) := by
      apply (mul_nonneg_iff_of_pos_right hk).mp
      dsimp [a] at hlo
      nlinarith
    rw [abs_of_nonneg hnonneg]
    apply (le_div_iff₀ hk).mpr
    dsimp [a] at hhi
    nlinarith

def vertexGrid (d R k : ℕ) : List (RationalPoint d) :=
  selections (fun _ : Fin d => coordinateGrid R k)

theorem mem_vertexGrid {d R k : ℕ} (v : RationalPoint d) :
    v ∈ vertexGrid d R k ↔ ∀ i, v i ∈ coordinateGrid R k := mem_selections _ _

theorem zero_mem_vertexGrid (d R k : ℕ) : (0 : RationalPoint d) ∈ vertexGrid d R k :=
  Iff.mpr (mem_vertexGrid 0) (fun _ => zero_mem_coordinateGrid R k)

theorem vertexGrid_bounded {d R k : ℕ} {v : RationalPoint d}
    (hv : v ∈ vertexGrid d R k) (i : Fin d) : |v i| ≤ (R : ℚ) :=
  abs_le_of_mem_coordinateGrid (Iff.mp (mem_vertexGrid v) hv i)

theorem exists_vertexGrid_near {d R k : ℕ} {x : Space d}
    (hx : x ∈ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))) :
    ∃ v ∈ vertexGrid d R k, dist x (realPoint v) ≤ 1 / ((k : ℝ) + 1) := by
  first
  | choose v hv hdist using fun i => exists_coordinateGrid_near (R := R) (k := k)
      (x := x i) ⟨hx.1 i, hx.2 i⟩
    refine ⟨v, Iff.mpr (mem_vertexGrid v) hv, ?_⟩
    exact (dist_pi_le_iff (by positivity)).mpr
      (fun i => by simpa only [Real.dist_eq, realPoint] using hdist i)

/-- All finite vertex-list candidates. Membership is an executable rational
list predicate, and every candidate is a nonempty actual body. -/
def candidates (d R k : ℕ) : List (List (RationalPoint d)) :=
  (vertexGrid d R k).sublists.filter (fun L => 0 ∈ L)

theorem mem_candidates {d R k : ℕ} (L : List (RationalPoint d)) :
    L ∈ candidates d R k ↔ L.Sublist (vertexGrid d R k) ∧ 0 ∈ L := by
  first
  | simp [candidates, List.mem_sublists]

theorem candidate_bounded {d R k : ℕ} (L : List (RationalPoint d))
    (hL : L ∈ candidates d R k) :
    (body L (Iff.mp (mem_candidates L) hL).2 : Set (Space d)) ⊆
      Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)) := by
  first
  | apply body_subset_box L _ (R : ℚ)
    intro v hv i
    exact vertexGrid_bounded ((Iff.mp (mem_candidates L) hL).1.subset hv) i

/-- Quantitative completeness of the finite rational body enumeration. -/
theorem exists_candidate_near {d R k : ℕ} (K : Body d)
    (h0 : (0 : Space d) ∈ K)
    (hbox : (K : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))) :
    ∃ L, ∃ hL : L ∈ candidates d R k,
      dist K (body L (Iff.mp (mem_candidates L) hL).2) ≤ 1 / ((k : ℝ) + 1) := by
  first
  | classical
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 ≤ ε := by positivity
    let P : RationalPoint d → Prop := fun v => ∃ x ∈ K, dist (realPoint v) x ≤ ε
    let L : List (RationalPoint d) := (vertexGrid d R k).filter (fun v => P v)
    have hL0 : (0 : RationalPoint d) ∈ L := by
      apply List.mem_filter.mpr
      refine ⟨zero_mem_vertexGrid d R k, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨0, h0, by simpa only [realPoint_zero, dist_self] using hε⟩
    have hL : L ∈ candidates d R k :=
      Iff.mpr (mem_candidates L) ⟨List.filter_sublist, hL0⟩
    let Q := body L hL0
    have hQ : (Q : Set (Space d)) ⊆ (K : Set (Space d)) + closedBall 0 ε := by
      apply convexHull_min _ (K.convex.add (convex_closedBall _ _))
      rintro y ⟨v, hv, rfl⟩
      have hv' : v ∈ vertexGrid d R k ∧ P v := by
        simpa only [L, List.mem_filter, decide_eq_true_eq, Set.mem_setOf_eq] using hv
      obtain ⟨x, hx, hdist⟩ := hv'.2
      refine ⟨x, hx, realPoint v - x, ?_, by abel⟩
      simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hdist
    refine ⟨L, hL, ?_⟩
    change hausdorffDist (K : Set (Space d)) (Q : Set (Space d)) ≤ ε
    apply hausdorffDist_le_of_mem_dist hε
    · intro x hx
      obtain ⟨v, hv, hdist⟩ := exists_vertexGrid_near (hbox hx)
      have hvm : v ∈ L := by
        apply List.mem_filter.mpr
        refine ⟨hv, ?_⟩
        simp only [decide_eq_true_eq]
        exact ⟨x, hx, by rwa [dist_comm]⟩
      exact ⟨realPoint v, subset_convexHull ℝ _ ⟨v, hvm, rfl⟩, hdist⟩
    · intro y hy
      obtain ⟨x, hx, z, hz, rfl⟩ := hQ hy
      refine ⟨x, hx, ?_⟩
      simpa only [mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_left] using hz

/-- All candidate tuples, generated by the same finite-list product algorithm. -/
def candidateTuples (n d R k : ℕ) : List (Fin n → List (RationalPoint d)) :=
  selections (fun _ : Fin n => candidates d R k)

theorem mem_candidateTuples {n d R k : ℕ} (L : Fin n → List (RationalPoint d)) :
    L ∈ candidateTuples n d R k ↔ ∀ i, L i ∈ candidates d R k := mem_selections _ _

end VolumePolynomials.RationalHulls
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_grid_bodies.lean -/

/- BEGIN SOURCE: volume_polynomials/volume_lipschitz.lean -/
section

@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# An explicit volume modulus on a bounded box

Coefficient nonnegativity bounds the volume added by a small Minkowski summand.
Hausdorff distance in `Space d` is the supremum norm, so its unit ball is a cube.
Combining these facts gives a rational uniform modulus for the effective nets.
This follows polynomiality; the qualitative continuity used to prove
polynomiality was established independently by dominated convergence.
-/

open Set MeasureTheory Finset Metric
open scoped Pointwise BigOperators

namespace VolumePolynomials

def coordinateCube (d : ℕ) : Body d where
  carrier := Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))
  convex' := convex_Icc _ _
  isCompact' := isCompact_Icc
  nonempty' := ⟨0, ⟨fun _ => neg_nonpos.mpr zero_le_one, fun _ => zero_le_one⟩⟩

/-- Every nonconstant power of a number in `[0,1]` is bounded by that number. -/
theorem bodyVolume_add_smul_sub_le {d : ℕ} (K L : Body d) {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    bodyVolume (K + h • L) - bodyVolume K ≤ h * bodyVolume (K + L) := by
  first
  | obtain ⟨c, hc, hr⟩ := exists_nonnegative_volume_polynomial ![K, L]
    have heval (s : ℝ) (hs : 0 ≤ s) :
        (∑ α : MultiIndex 2 d, c α * s ^ (α.1 1 : ℕ)) = bodyVolume (K + s • L) := by
      first
      | have hnonneg : ∀ i : Fin 2, 0 ≤ (![1, s] : Fin 2 → ℝ) i := by
          intro i
          fin_cases i <;> simp [hs]
        simpa [evaluate, volumeFunction, weightedSum, Fin.sum_univ_two,
          Fin.prod_univ_two] using hr ![1, s] hnonneg
    have heval0 : (∑ α : MultiIndex 2 d, c α * (0 : ℝ) ^ (α.1 1 : ℕ)) = bodyVolume K := by
      first
      | simpa only [body_zero_smul, add_zero] using heval 0 le_rfl
    have heval1 : (∑ α : MultiIndex 2 d, c α) = bodyVolume (K + L) := by
      first
      | simpa only [one_pow, mul_one, one_smul] using heval 1 zero_le_one
    rw [← heval h hh0, ← heval0, ← heval1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro α _
    by_cases hk : (α.1 1 : ℕ) = 0
    · simpa only [hk, pow_zero, mul_one, sub_self] using mul_nonneg hh0 (hc α)
    · simp only [zero_pow hk, mul_zero, sub_zero]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (pow_le_of_le_one hh0 hh1 hk) (hc α)

/-- Hausdorff control gives literal Minkowski containment in the coordinate cube. -/
theorem body_le_add_coordinateCube_of_dist_le {d : ℕ} (K L : Body d)
    {h : ℝ} (hh : 0 ≤ h) (hKL : dist K L ≤ h) : K ≤ L + h • coordinateCube d := by
  first
  | rcases hh.eq_or_lt with heq | hpos
    · have hz : h = 0 := heq.symm
      rw [hz] at hKL ⊢
      have hsame : K = L := dist_le_zero.mp hKL
      rw [hsame, body_zero_smul, add_zero]
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
      have hnorm : ‖x - y‖ ≤ h := by
        first
        | rw [← dist_eq_norm, ← hxy]
          exact (infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top).trans hKL
      let u : Space d := h⁻¹ • (x - y)
      have hu : u ∈ coordinateCube d := by
        first
        | have habs : ∀ i, |u i| ≤ 1 := by
            intro i
            have hi : |(x - y) i| ≤ h := by
              calc
                |(x - y) i| = ‖(x - y) i‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
                _ ≤ h := hnorm
            change |h⁻¹ * (x - y) i| ≤ 1
            rw [abs_mul, abs_inv, abs_of_pos hpos]
            calc
              h⁻¹ * |(x - y) i| ≤ h⁻¹ * h :=
                mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hpos.le)
              _ = 1 := inv_mul_cancel₀ hpos.ne'
          exact ⟨fun i => (abs_le.mp (habs i)).1, fun i => (abs_le.mp (habs i)).2⟩
      have hscaled : h • u = x - y := by
        first
        | simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      exact Set.mem_add.mpr ⟨y, hy, x - y, ⟨u, hu, hscaled⟩, by abel⟩

theorem bodyVolume_add_coordinateCube_le {d : ℕ} (K : Body d) {R : ℝ}
    (hR : 0 ≤ R) (hK : (K : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R)) :
    bodyVolume (K + coordinateCube d) ≤ (2 * R + 2) ^ d := by
  first
  | have hsub : ((K + coordinateCube d : Body d) : Set (Space d)) ⊆
        Icc (fun _ => -(R + 1)) (fun _ => R + 1) := by
      first
      | rintro _ ⟨x, hx, y, hy, rfl⟩
        have hx' := hK hx
        change y ∈ Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => (1 : ℝ)) at hy
        constructor
        · intro i
          change -(R + 1) ≤ x i + y i
          linarith [hx'.1 i, hy.1 i]
        · intro i
          change x i + y i ≤ R + 1
          linarith [hx'.2 i, hy.2 i]
    have hbound := measureReal_mono hsub
      (show volume (Icc (fun _ : Fin d => -(R + 1)) (fun _ => R + 1)) ≠ ⊤ from
        isCompact_Icc.measure_lt_top.ne)
    have hbox : volume.real (Icc (fun _ : Fin d => -(R + 1)) (fun _ => R + 1)) =
        (2 * R + 2) ^ d := by
      first
      | rw [measureReal_def, Real.volume_Icc_pi_toReal
          (show (fun _ : Fin d => -(R + 1)) ≤ (fun _ => R + 1) from
            fun _ => by linarith)]
        simp only [show R + 1 - -(R + 1) = 2 * R + 2 by ring,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hbound.trans_eq hbox

/-- Explicit uniform continuity of volume on all convex bodies in the box,
including arbitrarily thin and lower-dimensional ones. -/
theorem abs_bodyVolume_sub_le_of_dist_le {d : ℕ} (K L : Body d) {R h : ℝ}
    (hR : 0 ≤ R) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hK : (K : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R))
    (hL : (L : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R))
    (hKL : dist K L ≤ h) :
    |bodyVolume K - bodyVolume L| ≤ h * (2 * R + 2) ^ d := by
  first
  | have hforward : bodyVolume K - bodyVolume L ≤ h * (2 * R + 2) ^ d := by
      first
      | calc
          _ ≤ bodyVolume (L + h • coordinateCube d) - bodyVolume L :=
            sub_le_sub_right (bodyVolume_mono (body_le_add_coordinateCube_of_dist_le K L hh0 hKL)) _
          _ ≤ h * bodyVolume (L + coordinateCube d) := bodyVolume_add_smul_sub_le L _ hh0 hh1
          _ ≤ h * (2 * R + 2) ^ d :=
            mul_le_mul_of_nonneg_left (bodyVolume_add_coordinateCube_le L hR hL) hh0
    have hreverse : bodyVolume L - bodyVolume K ≤ h * (2 * R + 2) ^ d := by
      first
      | calc
          _ ≤ bodyVolume (K + h • coordinateCube d) - bodyVolume K :=
            sub_le_sub_right (bodyVolume_mono (body_le_add_coordinateCube_of_dist_le L K hh0
              (by rwa [dist_comm]))) _
          _ ≤ h * bodyVolume (K + coordinateCube d) := bodyVolume_add_smul_sub_le K _ hh0 hh1
          _ ≤ h * (2 * R + 2) ^ d :=
            mul_le_mul_of_nonneg_left (bodyVolume_add_coordinateCube_le K hR hK) hh0
    exact abs_le.mpr ⟨by linarith, hforward⟩

end VolumePolynomials
end -- closes the original EOF section from source line 12
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/volume_lipschitz.lean -/

/- BEGIN SOURCE: volume_polynomials/coefficient_modulus.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# A rational modulus for all ordinary coefficients

The coefficient map is controlled by the literal Hausdorff distances of the
input bodies. The constants are explicit rational expressions in the dimension,
number of bodies, box radius, and rational interpolation data. No effective
modulus is inferred merely from qualitative compactness or continuity.
-/

open Set Finset MeasureTheory Metric
open scoped Pointwise BigOperators

namespace VolumePolynomials

section Geometry

theorem exists_near_weightedSum {n d : ℕ} (K L : Fin n → Body d)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {ε : ℝ}
    (hKL : ∀ i, dist (K i) (L i) ≤ ε) {x : Space d}
    (hx : x ∈ weightedSum K t) :
    ∃ y ∈ weightedSum L t, dist x y ≤ ε * ∑ i, t i := by
  first
  | classical
    obtain ⟨a, ha, hax⟩ := (mem_sum_body (fun i => t i • K i) x).mp hx
    have hpoints : ∀ i, ∃ p ∈ K i, t i • p = a i := by
      first
      | intro i
        exact Set.mem_smul_set.mp (ha i)
    choose p hp hpa using hpoints
    choose q hq hdist using fun i =>
      (L i).isCompact.exists_infDist_eq_dist (L i).nonempty (p i)
    have hpq : ∀ i, dist (p i) (q i) ≤ ε := by
      first
      | intro i
        rw [← hdist i]
        exact (infDist_le_hausdorffDist_of_mem (hp i)
          ConvexBody.hausdorffEDist_ne_top).trans (hKL i)
    have hpx : ∑ i, t i • p i = x := by
      first
      | simpa only [hpa] using hax
    refine ⟨∑ i, t i • q i, (mem_sum_body _ _).mpr
      ⟨fun i => t i • q i, fun i => ⟨q i, hq i, rfl⟩, rfl⟩, ?_⟩
    rw [← hpx, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, ‖t i • p i - t i • q i‖ := norm_sum_le _ _
      _ = ∑ i, t i * dist (p i) (q i) := by
        first
        | apply Finset.sum_congr rfl
          intro i _
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ht i), dist_eq_norm]
      _ ≤ ∑ i, t i * ε := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hpq i) (ht i)
      _ = ε * ∑ i, t i := by rw [← Finset.sum_mul, mul_comm]

theorem dist_weightedSum_le {n d : ℕ} (K L : Fin n → Body d)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {ε : ℝ} (hε : 0 ≤ ε)
    (hKL : ∀ i, dist (K i) (L i) ≤ ε) :
    dist (weightedSum K t) (weightedSum L t) ≤ ε * ∑ i, t i := by
  first
  | change hausdorffDist (weightedSum K t : Set (Space d))
      (weightedSum L t : Set (Space d)) ≤ _
    exact hausdorffDist_le_of_mem_dist (mul_nonneg hε (Finset.sum_nonneg fun i _ => ht i))
      (fun _ hx => exists_near_weightedSum K L t ht hKL hx)
      (fun _ hy => exists_near_weightedSum L K t ht
        (fun i => by simpa only [dist_comm] using hKL i) hy)

theorem weightedSum_subset_box {n d : ℕ} (K : Fin n → Body d)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {R : ℝ}
    (hK : ∀ i, (K i : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R)) :
    (weightedSum K t : Set (Space d)) ⊆
      Icc (fun _ => -(R * ∑ i, t i)) (fun _ => R * ∑ i, t i) := by
  first
  | intro x hx
    obtain ⟨a, ha, rfl⟩ := (mem_sum_body (fun i => t i • K i) x).mp hx
    have hpoints : ∀ i, ∃ p ∈ K i, t i • p = a i := by
      first
      | intro i
        exact Set.mem_smul_set.mp (ha i)
    choose p hp hpa using hpoints
    have hupper (j : Fin d) : (∑ i, a i) j ≤ R * ∑ i, t i := by
      first
      | simp only [Finset.sum_apply, ← hpa, Pi.smul_apply, smul_eq_mul]
        calc
          _ ≤ ∑ i, t i * R := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ((hK i (hp i)).2 j) (ht i)
          _ = R * ∑ i, t i := by rw [← Finset.sum_mul, mul_comm]
    have hlower (j : Fin d) : -(R * ∑ i, t i) ≤ (∑ i, a i) j := by
      first
      | simp only [Finset.sum_apply, ← hpa, Pi.smul_apply, smul_eq_mul]
        calc
          _ = ∑ i, t i * -R := by rw [← Finset.sum_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ((hK i (hp i)).1 j) (ht i)
    exact ⟨hlower, hupper⟩

end Geometry

/-- One strict rational bound for the sum of every interpolation weight vector. -/
def interpolationWeightBound (n d : ℕ) : ℚ :=
  1 + ∑ j : Fin (interpolationSize n d), ∑ i : Fin n, interpolationWeight j i

theorem interpolationWeightBound_pos (n d : ℕ) : 0 < interpolationWeightBound n d := by
  first
  | exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
        (interpolationWeight_pos j i).le)

theorem interpolationWeight_sum_le {n d : ℕ} (j : Fin (interpolationSize n d)) :
    (∑ i : Fin n, interpolationWeight j i) ≤ interpolationWeightBound n d := by
  first
  | apply (Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun i _ => (interpolationWeight_pos k i).le)
      (Finset.mem_univ j)).trans
    exact le_add_of_nonneg_left zero_le_one

/-- Entirely rational coefficient-modulus constant for bodies in `[-R,R]^d`. -/
def coefficientModulus (n d : ℕ) (R : ℚ) : ℚ :=
  coefficientExtractionBound n d * interpolationWeightBound n d *
    (2 * R * interpolationWeightBound n d + 2) ^ d

/-- Uniform coefficient control, including lower-dimensional bodies. The only
smallness restriction is on the approximation error, not on the geometry. -/
theorem Realizes.coefficient_sub_le_of_dist_le {n d : ℕ}
    {K L : Fin n → Body d} {c c' : Coefficients n d}
    (hc : Realizes K c) (hc' : Realizes L c') (R : ℚ) (hR : 0 ≤ R)
    (hK : ∀ i, (K i : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)))
    (hL : ∀ i, (L i : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε * (interpolationWeightBound n d : ℝ) ≤ 1)
    (hKL : ∀ i, dist (K i) (L i) ≤ ε) (α : MultiIndex n d) :
    |c α - c' α| ≤ ε * (coefficientModulus n d R : ℝ) := by
  first
  | let T : ℝ := interpolationWeightBound n d
    have hT : 0 < T := by
      first
      | dsimp [T]
        exact_mod_cast interpolationWeightBound_pos n d
    have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
    have hη : 0 ≤ ε * T * (2 * (R : ℝ) * T + 2) ^ d := by positivity
    have hsamples : ∀ j : Fin (interpolationSize n d),
        |evaluate c (fun i => (interpolationWeight j i : ℝ)) -
          evaluate c' (fun i => (interpolationWeight j i : ℝ))| ≤
            ε * T * (2 * (R : ℝ) * T + 2) ^ d := by
      first
      | intro j
        let t : Fin n → ℝ := fun i => interpolationWeight j i
        have ht : ∀ i, 0 ≤ t i := by
          intro i
          dsimp [t]
          exact_mod_cast (interpolationWeight_pos j i).le
        have hsum : ∑ i, t i ≤ T := by
          dsimp [t, T]
          exact_mod_cast interpolationWeight_sum_le j
        have hbox : ∀ P : Fin n → Body d,
            (∀ i, (P i : Set (Space d)) ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))) →
            (weightedSum P t : Set (Space d)) ⊆
              Icc (fun _ => -((R : ℝ) * T)) (fun _ => (R : ℝ) * T) := by
          intro P hP x hx
          obtain ⟨hlo, hhi⟩ := weightedSum_subset_box P t ht hP hx
          have hbound := mul_le_mul_of_nonneg_left hsum hR'
          exact ⟨fun k => (neg_le_neg hbound).trans (hlo k),
            fun k => (hhi k).trans hbound⟩
        rw [hc _ ht, hc' _ ht]
        simpa only [volumeFunction, mul_assoc] using
          abs_bodyVolume_sub_le_of_dist_le (weightedSum K t) (weightedSum L t)
          (mul_nonneg hR' hT.le) (mul_nonneg hε hT.le) hsmall
          (hbox K hK) (hbox L hL)
          ((dist_weightedSum_le K L t ht hε hKL).trans
            (mul_le_mul_of_nonneg_left hsum hε))
    have h := abs_coefficient_sub_le_of_samples c c' hη hsamples α
    convert h using 1
    simp only [coefficientModulus, Rat.cast_mul, Rat.cast_pow, Rat.cast_add,
      Rat.cast_ofNat]
    dsimp [T]
    ring

end VolumePolynomials
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/coefficient_modulus.lean -/

/- BEGIN SOURCE: volume_polynomials/quadratic_separation.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Rational quadratic separation from certified finite rational nets

This file verifies the abstract separation step used in Section 8 of
`Volume polynomials and the Heine–Shephard problem`.

It does **not** assume or assert that a particular set is a volume-polynomial
locus. Its interface records every geometric input needed to apply the result:
a closed target, finite rational approximations to that target, and certified
vanishing errors in both directions. The centers need not lie exactly in the
target. Proving these inputs for convex bodies is a separate obligation.
-/

open scoped BigOperators Topology
open Filter Metric

namespace VolumePolynomials.QuadraticSeparation

variable {ι : Type*} [Fintype ι]

abbrev Space (ι : Type*) := PiLp 2 (fun _ : ι => ℝ)

/-- A vector with rational coordinates, regarded as a Euclidean vector. -/
def ofRat (a : ι → ℚ) : Space ι := WithLp.toLp 2 (fun i => (a i : ℝ))

theorem real_norm_sq_eq (x : Space ι) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  first
  | simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℝ) x)

@[simp] theorem ofRat_apply (a : ι → ℚ) (i : ι) : ofRat a i = (a i : ℝ) := rfl

theorem denseRange_ofRat : DenseRange (ofRat (ι := ι)) := by
  first
  | have h : DenseRange (fun a : ι → ℚ => fun i => (a i : ℝ)) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    exact (PiLp.homeomorph 2 (fun _ : ι => ℝ)).symm.surjective.denseRange.comp h
      (PiLp.continuous_toLp 2 (fun _ : ι => ℝ))

/-- Squared distances between rational vectors can be tested using only rationals. -/
theorem dist_ofRat_sq (a b : ι → ℚ) :
    dist (ofRat a) (ofRat b) ^ 2 = ((∑ i, (a i - b i) ^ 2 : ℚ) : ℝ) := by
  first
  | rw [dist_eq_norm, real_norm_sq_eq]
    simp [ofRat, Rat.cast_sum]

/-- The precise interface supplied by the finite-net construction in Section 8.1. -/
structure Model (ι : Type*) [Fintype ι] where
  target : Set (Space ι)
  closed : IsClosed target
  net : ℕ → Finset (ι → ℚ)
  error : ℕ → ℚ
  error_nonneg : ∀ m, 0 ≤ error m
  error_tendsto : Tendsto (fun m => (error m : ℝ)) atTop (𝓝 0)
  net_near : ∀ m q, q ∈ net m →
    ∃ y ∈ target, dist (ofRat q) y ≤ (error m : ℝ)
  covers : ∀ m x, x ∈ target → ∃ q ∈ net m, dist x (ofRat q) ≤ (error m : ℝ)

namespace Model

variable (M : Model ι)

/-- The finite rational admission test (8.4), with the net's certified radius. -/
def Admitted (a : ι → ℚ) (r : ℚ) (m : ℕ) : Prop :=
  0 < r ∧ ∀ q ∈ M.net m, (r + M.error m) ^ 2 < ∑ i, (a i - q i) ^ 2

instance admittedDecidable (a : ι → ℚ) (r : ℚ) (m : ℕ) :
    Decidable (M.Admitted a r m) := by
  first
  | unfold Admitted
    infer_instance

/-- An admitted rational ball is disjoint from the target, with strict separation. -/
theorem admitted_separates {a : ι → ℚ} {r : ℚ} {m : ℕ}
    (ha : M.Admitted a r m) {x : Space ι} (hx : x ∈ M.target) :
    (r : ℝ) < dist x (ofRat a) := by
  first
  | obtain ⟨q, hq, hdist⟩ := M.covers m x hx
    have hr : 0 < (r : ℝ) := by exact_mod_cast ha.1
    have he : 0 ≤ (M.error m : ℝ) := by exact_mod_cast M.error_nonneg m
    have hsq : ((r : ℝ) + (M.error m : ℝ)) ^ 2 < dist (ofRat a) (ofRat q) ^ 2 := by
      first
      | rw [dist_ofRat_sq]
        exact_mod_cast ha.2 q hq
    have hlt : (r : ℝ) + (M.error m : ℝ) < dist (ofRat a) (ofRat q) :=
      (sq_lt_sq₀ (by positivity) dist_nonneg).mp hsq
    have htri := dist_triangle (ofRat a) x (ofRat q)
    rw [dist_comm (ofRat a) x] at htri
    linarith

/-- Every point outside the closed target belongs to an admitted rational ball. -/
theorem exists_admitted_of_not_mem {x : Space ι} (hx : x ∉ M.target) :
    ∃ a : ι → ℚ, ∃ r : ℚ, ∃ m : ℕ,
      M.Admitted a r m ∧ dist x (ofRat a) < (r : ℝ) := by
  first
  | obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp M.closed.isOpen_compl x hx
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp denseRange_ofRat x (δ / 8) (by positivity)
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
    have hevent : ∀ᶠ m in atTop, (M.error m : ℝ) < δ / 8 :=
      M.error_tendsto.eventually (gt_mem_nhds (by positivity))
    obtain ⟨m, hm⟩ := hevent.exists
    have hr : 0 < (r : ℝ) := by linarith
    refine ⟨a, r, m, ⟨?_, ?_⟩, ?_⟩
    · exact_mod_cast hr
    · intro q hq
      obtain ⟨y, hy, hqy⟩ := M.net_near m q hq
      have hδy : δ ≤ dist x y := by
        first
        | by_contra! h
          exact hball (by simpa [Metric.mem_ball, dist_comm] using h) hy
      have hxy := dist_triangle x (ofRat q) y
      have htri := dist_triangle x (ofRat a) (ofRat q)
      have hlt : (r : ℝ) + (M.error m : ℝ) < dist (ofRat a) (ofRat q) := by
        first
        | linarith
      have he : 0 ≤ (M.error m : ℝ) := by exact_mod_cast M.error_nonneg m
      have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ (r : ℝ) + (M.error m : ℝ))
        dist_nonneg).mpr hlt
      rw [dist_ofRat_sq] at hsq
      exact_mod_cast hsq
    · linarith

/-- The exact rational-ball characterization before homogenizing (8.5). -/
theorem mem_iff_admitted_balls (x : Space ι) :
    x ∈ M.target ↔
      ∀ (a : ι → ℚ) (r : ℚ) (m : ℕ), M.Admitted a r m →
        (r : ℝ) ^ 2 ≤ dist x (ofRat a) ^ 2 := by
  first
  | constructor
    · intro hx a r m ha
      have hr : 0 ≤ (r : ℝ) := by exact_mod_cast ha.1.le
      exact (sq_le_sq₀ hr dist_nonneg).mpr (M.admitted_separates ha hx).le
    · intro h
      by_contra hx
      obtain ⟨a, r, m, hadm, hdist⟩ := M.exists_admitted_of_not_mem hx
      have hr : 0 ≤ (r : ℝ) := by exact_mod_cast hadm.1.le
      have hlt := (sq_lt_sq₀ dist_nonneg hr).mpr hdist
      exact (not_lt_of_ge (h a r m hadm)) hlt

/-- The finite tests at every scale characterize membership in the closed target. -/
theorem mem_iff_all_finite_tests (x : Space ι) :
    x ∈ M.target ↔ ∀ m, ∃ q ∈ M.net m, dist x (ofRat q) ≤ (M.error m : ℝ) := by
  first
  | refine ⟨fun hx m => M.covers m x hx, ?_⟩
    intro h
    by_contra hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp M.closed.isOpen_compl x hx
    obtain ⟨m, hm⟩ :=
      (M.error_tendsto.eventually (gt_mem_nhds (by positivity : 0 < δ / 2))).exists
    obtain ⟨q, hq, hdist⟩ := h m
    obtain ⟨y, hy, hqy⟩ := M.net_near m q hq
    have hxy : dist x y < δ := by
      first
      | have htri := dist_triangle x (ofRat q) y
        linarith
    exact hball (by simpa [Metric.mem_ball, dist_comm] using hxy) hy

end Model

/-- The paper's exact rational nets are a special case of the certified
approximate-net interface. This constructor makes the equivalence explicit. -/
def Model.ofExact (target : Set (Space ι)) (closed : IsClosed target)
    (net : ℕ → Finset (ι → ℚ)) (error : ℕ → ℚ)
    (error_nonneg : ∀ m, 0 ≤ error m)
    (error_tendsto : Tendsto (fun m => (error m : ℝ)) atTop (𝓝 0))
    (net_mem : ∀ m q, q ∈ net m → ofRat q ∈ target)
    (covers : ∀ m x, x ∈ target → ∃ q ∈ net m, dist x (ofRat q) ≤ (error m : ℝ)) :
    Model ι where
  target := target
  closed := closed
  net := net
  error := error
  error_nonneg := error_nonneg
  error_tendsto := error_tendsto
  net_near := by
    first
    | intro m q hq
      refine ⟨ofRat q, net_mem m q hq, ?_⟩
      have hm : 0 ≤ (error m : ℝ) := by exact_mod_cast error_nonneg m
      simpa only [dist_self] using hm
  covers := covers

/-- Sum of the ordinary coefficients. -/
def total (c : Space ι) : ℝ := ∑ i, c i

/-- Division by the coefficient sum, used only with a proved nonzero sum. -/
noncomputable def normalize (c : Space ι) : Space ι := (total c)⁻¹ • c

/-- The real quadratic form in (8.5), written intrinsically in Euclidean space. -/
noncomputable def quadratic (a : ι → ℚ) (r : ℚ) (c : Space ι) : ℝ :=
  ‖c - total c • ofRat a‖ ^ 2 - (r : ℝ) ^ 2 * total c ^ 2

theorem quadratic_eq_sum (a : ι → ℚ) (r : ℚ) (c : Space ι) :
    quadratic a r c = ∑ i, (c i - total c * (a i : ℝ)) ^ 2 -
      (r : ℝ) ^ 2 * total c ^ 2 := by
  first
  | rw [quadratic, real_norm_sq_eq]
    rfl

@[simp] theorem total_zero : total (0 : Space ι) = 0 := by simp [total]

@[simp] theorem total_smul (t : ℝ) (c : Space ι) : total (t • c) = t * total c := by
  first
  | simp [total, Finset.mul_sum]

@[simp] theorem quadratic_zero (a : ι → ℚ) (r : ℚ) :
    quadratic a r (0 : Space ι) = 0 := by simp [quadratic]

/-- Exact homogeneity: each admitted inequality is a homogeneous quadratic. -/
theorem quadratic_smul (a : ι → ℚ) (r : ℚ) (t : ℝ) (c : Space ι) :
    quadratic a r (t • c) = t ^ 2 * quadratic a r c := by
  first
  | simp only [quadratic, total_smul, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
    ring

theorem quadratic_eq_normalized (a : ι → ℚ) (r : ℚ) (c : Space ι)
    (hc : total c ≠ 0) :
    quadratic a r c = total c ^ 2 *
      (dist (normalize c) (ofRat a) ^ 2 - (r : ℝ) ^ 2) := by
  first
  | have heq : c - total c • ofRat a = total c • (normalize c - ofRat a) := by
      first
      | simp [normalize, smul_sub, smul_smul, hc]
    rw [quadratic, heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, dist_eq_norm]
    ring

/-- Rational polynomial representing exactly the real quadratic form. -/
noncomputable def rationalForm (a : ι → ℚ) (r : ℚ) : MvPolynomial ι ℚ :=
  ∑ i, (MvPolynomial.X i - (∑ j, MvPolynomial.X j) * MvPolynomial.C (a i)) ^ 2 -
    MvPolynomial.C (r ^ 2) * (∑ j, MvPolynomial.X j) ^ 2

theorem eval_rationalForm (a : ι → ℚ) (r : ℚ) (c : Space ι) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => c i) (rationalForm a r) =
      quadratic a r c := by
  first
  | rw [quadratic_eq_sum]
    simp [rationalForm, total, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_mul]

/-- The polynomial form, not merely its evaluation, is homogeneous of degree two. -/
theorem rationalForm_isHomogeneous (a : ι → ℚ) (r : ℚ) :
    (rationalForm a r).IsHomogeneous 2 := by
  first
  | have hsum : (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℚ)).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_X _ i)
    unfold rationalForm
    apply MvPolynomial.IsHomogeneous.sub
    · apply MvPolynomial.IsHomogeneous.sum
      intro i _
      have hlin : (MvPolynomial.X i - (∑ j, MvPolynomial.X j) *
          MvPolynomial.C (a i) : MvPolynomial ι ℚ).IsHomogeneous 1 := by
        first
        | apply (MvPolynomial.isHomogeneous_X _ i).sub
          simpa [mul_comm] using hsum.C_mul (a i)
      simpa using hlin.pow 2
    · exact (hsum.pow 2).C_mul (r ^ 2)

/-- A computable index type for the rational centers, radii, and net scales. -/
abbrev CertificateIndex (ι : Type*) := (ι → ℚ) × ℚ × ℕ

/-- Computable enumeration of the admitted descriptors, relative to the rational net data. -/
def enumeratedCertificate [Encodable ι] (M : Model ι) (k : ℕ) : Option (CertificateIndex ι) :=
  match Encodable.decode (α := CertificateIndex ι) k with
  | none => none
  | some (a, r, m) => if M.Admitted a r m then some (a, r, m) else none

/-- Every admitted descriptor is returned at its explicit natural-number code. -/
theorem enumeratedCertificate_encode [Encodable ι] (M : Model ι)
    (a : ι → ℚ) (r : ℚ) (m : ℕ) (h : M.Admitted a r m) :
    enumeratedCertificate M (Encodable.encode (a, r, m)) = some (a, r, m) := by
  first
  | simp [enumeratedCertificate, h]

/-- An explicitly computable rational matrix of coefficients for (8.5). -/
def rationalMatrix [DecidableEq ι] (a : ι → ℚ) (r : ℚ) (i j : ι) : ℚ :=
  (if i = j then 1 else 0) - a i - a j + (∑ k, a k ^ 2) - r ^ 2

theorem quadratic_expansion (a : ι → ℚ) (r : ℚ) (c : Space ι) :
    quadratic a r c = (∑ i, c i ^ 2) -
      2 * total c * (∑ i, (a i : ℝ) * c i) +
      total c ^ 2 * ((∑ i, (a i : ℝ) ^ 2) - (r : ℝ) ^ 2) := by
  first
  | rw [quadratic_eq_sum]
    have h : (∑ i, (c i - total c * (a i : ℝ)) ^ 2) =
        (∑ i, c i ^ 2) - 2 * total c * (∑ i, (a i : ℝ) * c i) +
          total c ^ 2 * (∑ i, (a i : ℝ) ^ 2) := by
      first
      | calc
          _ = ∑ i, (c i ^ 2 - 2 * total c * ((a i : ℝ) * c i) +
              total c ^ 2 * (a i : ℝ) ^ 2) := by
            first
            | apply Finset.sum_congr rfl
              intro i _
              ring
          _ = _ := by
            first
            | simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h]
    ring

/-- The computable rational matrix evaluates to exactly (8.5), with every coefficient checked. -/
theorem quadratic_eq_matrix [DecidableEq ι] (a : ι → ℚ) (r : ℚ) (c : Space ι) :
    quadratic a r c = ∑ i, ∑ j, (rationalMatrix a r i j : ℝ) * c i * c j := by
  first
  | rw [quadratic_expansion]
    have hdiag : (∑ i, ∑ j, ((if i = j then 1 else 0 : ℝ) * c i * c j)) =
        ∑ i, c i ^ 2 := by
      first
      | simp [sq, ite_mul]
    have hleft : (∑ i, ∑ j, (a i : ℝ) * c i * c j) =
        (∑ i, (a i : ℝ) * c i) * total c := by
      first
      | calc
          _ = ∑ i, ((a i : ℝ) * c i) * total c := by
            first
            | apply Finset.sum_congr rfl
              intro i _
              rw [total, Finset.mul_sum]
          _ = _ := (Finset.sum_mul _ _ _).symm
    have hright : (∑ i, ∑ j, (a j : ℝ) * c i * c j) =
        total c * (∑ i, (a i : ℝ) * c i) := by
      first
      | calc
          _ = ∑ i, c i * (∑ j, (a j : ℝ) * c j) := by
            first
            | apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
          _ = _ := (Finset.sum_mul _ _ _).symm
    have hconst (t : ℝ) : (∑ i, ∑ j, t * c i * c j) = t * total c ^ 2 := by
      first
      | simp only [total, sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    have hexpand : (∑ i, ∑ j, (rationalMatrix a r i j : ℝ) * c i * c j) =
        (∑ i, ∑ j, ((if i = j then 1 else 0 : ℝ) * c i * c j)) -
        (∑ i, ∑ j, (a i : ℝ) * c i * c j) -
        (∑ i, ∑ j, (a j : ℝ) * c i * c j) +
        (∑ i, ∑ j, ((∑ k, (a k : ℝ) ^ 2) - (r : ℝ) ^ 2) * c i * c j) := by
      first
      | simp only [rationalMatrix, Rat.cast_sub, Rat.cast_add, Rat.cast_sum, Rat.cast_pow,
          apply_ite, Rat.cast_one, Rat.cast_zero]
        simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
    rw [hexpand, hdiag, hleft, hright, hconst]
    ring

/--
An explicit countable sequence of rational forms. Nonadmitted indices and unused
natural-number codes produce the zero form. Its rational descriptors are computed
by `enumeratedCertificate`; the `MvPolynomial` representation uses Mathlib's
noncomputable polynomial implementation.
-/
noncomputable def enumeratedForm [Encodable ι] (M : Model ι) (k : ℕ) : MvPolynomial ι ℚ :=
  match Encodable.decode (α := CertificateIndex ι) k with
  | none => 0
  | some (a, r, m) => if M.Admitted a r m then rationalForm a r else 0

theorem enumeratedForm_isHomogeneous [Encodable ι] (M : Model ι) (k : ℕ) :
    (enumeratedForm M k).IsHomogeneous 2 := by
  first
  | unfold enumeratedForm
    split
    · exact MvPolynomial.isHomogeneous_zero (σ := ι) (R := ℚ) 2
    · split
      · exact rationalForm_isHomogeneous _ _
      · exact MvPolynomial.isHomogeneous_zero (σ := ι) (R := ℚ) 2

/-- Enumerating all natural-number codes loses no admitted inequality. -/
theorem forall_enumerated_iff [Encodable ι] (M : Model ι) (c : Space ι) :
    (∀ k, 0 ≤ MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => c i) (enumeratedForm M k)) ↔
      ∀ (a : ι → ℚ) (r : ℚ) (m : ℕ), M.Admitted a r m → 0 ≤ quadratic a r c := by
  first
  | constructor
    · intro h a r m ha
      have hk := h (Encodable.encode (a, r, m))
      simpa [enumeratedForm, Encodable.encodek, ha, eval_rationalForm] using hk
    · intro h k
      unfold enumeratedForm
      split
      · simp
      · split
        · rw [eval_rationalForm]
          exact h _ _ _ ‹_›
        · simp

/-- A nonzero nonnegative coefficient vector has a strictly positive total. -/
theorem total_pos {c : Space ι} (hn : ∀ i, 0 ≤ c i) (hc : c ≠ 0) : 0 < total c := by
  first
  | have hnonneg : 0 ≤ total c := Finset.sum_nonneg (fun i _ => hn i)
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    apply hc
    ext i
    have hzero : ∀ i, c i = 0 := by
      first
      | simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp heq.symm
    exact hzero i

/--
The full abstract homogenized characterization.

The four hypotheses explicitly connect the target set to the intended coefficient
locus; none is silently treated as an axiom about convex geometry.
-/
theorem coefficient_characterization (M : Model ι) (V : Set (Space ι))
    (hzero : (0 : Space ι) ∈ V)
    (hnonneg : ∀ c ∈ V, ∀ i, 0 ≤ c i)
    (hnormalize : ∀ c ∈ V, c ≠ 0 → normalize c ∈ M.target)
    (hrealize : ∀ c, 0 < total c → normalize c ∈ M.target → c ∈ V)
    (c : Space ι) :
    c ∈ V ↔ (∀ i, 0 ≤ c i) ∧
      ∀ (a : ι → ℚ) (r : ℚ) (m : ℕ), M.Admitted a r m → 0 ≤ quadratic a r c := by
  first
  | constructor
    · intro hc
      refine ⟨hnonneg c hc, ?_⟩
      intro a r m ha
      by_cases hz : c = 0
      · simp [hz]
      have hs := total_pos (hnonneg c hc) hz
      rw [quadratic_eq_normalized _ _ _ hs.ne']
      apply mul_nonneg (sq_nonneg _)
      exact sub_nonneg.mpr ((M.mem_iff_admitted_balls _).mp (hnormalize c hc hz) a r m ha)
    · rintro ⟨hn, hq⟩
      by_cases hz : c = 0
      · simpa [hz] using hzero
      have hs := total_pos hn hz
      apply hrealize c hs
      apply (M.mem_iff_admitted_balls _).mpr
      intro a r m ha
      have hquad := hq a r m ha
      rw [quadratic_eq_normalized _ _ _ hs.ne'] at hquad
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sq_pos_of_pos hs)).mp hquad)

/-- Countably indexed rational homogeneous quadratic forms give the same exact criterion. -/
theorem countable_coefficient_characterization [Encodable ι]
    (M : Model ι) (V : Set (Space ι))
    (hzero : (0 : Space ι) ∈ V)
    (hnonneg : ∀ c ∈ V, ∀ i, 0 ≤ c i)
    (hnormalize : ∀ c ∈ V, c ≠ 0 → normalize c ∈ M.target)
    (hrealize : ∀ c, 0 < total c → normalize c ∈ M.target → c ∈ V)
    (c : Space ι) :
    c ∈ V ↔ (∀ i, 0 ≤ c i) ∧
      ∀ k, 0 ≤ MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => c i) (enumeratedForm M k) := by
  first
  | rw [forall_enumerated_iff]
    exact coefficient_characterization M V hzero hnonneg hnormalize hrealize c

/-- Every vector outside the intended locus has one strictly violated finite certificate. -/
theorem exists_strict_certificate [Encodable ι]
    (M : Model ι) (V : Set (Space ι))
    (hzero : (0 : Space ι) ∈ V)
    (hnonneg : ∀ c ∈ V, ∀ i, 0 ≤ c i)
    (hnormalize : ∀ c ∈ V, c ≠ 0 → normalize c ∈ M.target)
    (hrealize : ∀ c, 0 < total c → normalize c ∈ M.target → c ∈ V)
    (c : Space ι) (hc : c ∉ V) :
    (∃ i, c i < 0) ∨ ∃ k,
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => c i) (enumeratedForm M k) < 0 := by
  first
  | have h := (countable_coefficient_characterization M V hzero hnonneg hnormalize hrealize c).not.mp hc
    push_neg at h
    by_cases hn : ∀ i, 0 ≤ c i
    · exact Or.inr (h hn)
    · exact Or.inl (by simpa only [not_forall, not_le] using hn)

end VolumePolynomials.QuadraticSeparation
end -- closes the original EOF section from source line 13
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/quadratic_separation.lean -/

/- BEGIN SOURCE: volume_polynomials/rational_coefficient_nets.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Certified computable finite nets of actual volume-polynomial coefficients

The finite list of rational hull tuples is evaluated by the terminating
rational box-volume algorithm. Exact interpolation gives rational coefficient
centers. The explicit Hausdorff coefficient modulus supplies the uniform
covering bound, while every center is close to an actual bounded realization.
This constructs the geometric/computational Model required by Section 8.
-/

open Set Filter Metric
open scoped BigOperators Topology

namespace VolumePolynomials.RationalCoefficientNets

open RationalHulls

def samplingTolerance (k : ℕ) : ℚ := 1 / ((k : ℚ) + 1)

theorem samplingTolerance_pos (k : ℕ) : 0 < samplingTolerance k := by
  first
  | unfold samplingTolerance
    positivity

def gridMultiplier (n d : ℕ) : ℕ := ⌈interpolationWeightBound n d⌉₊ + 1

def resolution (n d k : ℕ) : ℕ := gridMultiplier n d * (k + 1)

theorem gridMultiplier_pos (n d : ℕ) : 0 < gridMultiplier n d := by
  first
  | unfold gridMultiplier
    omega

theorem weightBound_le_gridMultiplier (n d : ℕ) :
    interpolationWeightBound n d ≤ (gridMultiplier n d : ℚ) := by
  first
  | exact (Nat.le_ceil _).trans (by simp [gridMultiplier])

theorem resolution_bounds (n d k : ℕ) :
    1 / ((resolution n d k : ℝ) + 1) ≤ (samplingTolerance k : ℝ) ∧
      (1 / ((resolution n d k : ℝ) + 1)) * (interpolationWeightBound n d : ℝ) ≤ 1 := by
  first
  | have hA : (1 : ℝ) ≤ gridMultiplier n d := by exact_mod_cast gridMultiplier_pos n d
    have hT : (interpolationWeightBound n d : ℝ) ≤ gridMultiplier n d := by
      exact_mod_cast weightBound_le_gridMultiplier n d
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    have hres : (resolution n d k : ℝ) + 1 =
        (gridMultiplier n d : ℝ) * ((k : ℝ) + 1) + 1 := by simp [resolution]
    have hd : 0 < (resolution n d k : ℝ) + 1 := by positivity
    constructor
    · simp only [samplingTolerance, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
      apply one_div_le_one_div_of_le (by positivity)
      rw [hres]
      nlinarith
    · rw [one_div, inv_mul_eq_div, div_le_one hd]
      rw [hres]
      nlinarith

def coordinateBudget (n d R : ℕ) : ℚ :=
  coefficientExtractionBound n d + coefficientModulus n d (R : ℚ) + 1

theorem coefficientModulus_nonneg (n d R : ℕ) : 0 ≤ coefficientModulus n d (R : ℚ) := by
  first
  | have hT : 0 ≤ interpolationWeightBound n d := (interpolationWeightBound_pos n d).le
    unfold coefficientModulus
    exact mul_nonneg (mul_nonneg (coefficientExtractionBound_nonneg n d)
      (interpolationWeightBound_pos n d).le) (by positivity)

theorem coordinateBudget_pos (n d R : ℕ) : 0 < coordinateBudget n d R := by
  first
  | have hE := coefficientExtractionBound_nonneg n d
    have hC := coefficientModulus_nonneg n d R
    unfold coordinateBudget
    linarith

def netError (n d R k : ℕ) : ℚ :=
  (Fintype.card (MultiIndex n d) + 1) * coordinateBudget n d R * samplingTolerance k

def coefficientNet (n d R k : ℕ) : Finset (MultiIndex n d → ℚ) :=
  ((candidateTuples n d R (resolution n d k)).map
    (fun L => approximateCoefficients L (samplingTolerance k) (samplingTolerance_pos k))).toFinset

def boundedTarget (n d R : ℕ) : Set (QuadraticSeparation.Space (MultiIndex n d)) :=
  WithLp.toLp 2 '' boundedVolumeLocus n d
    (Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)))

theorem isCompact_boundedTarget (n d R : ℕ) : IsCompact (boundedTarget n d R) := by
  first
  | apply (isCompact_boundedVolumeLocus n d isCompact_Icc).image
    exact PiLp.continuous_toLp 2 _

theorem norm_le_sum_abs {ι : Type*} [Fintype ι] (x : QuadraticSeparation.Space ι) :
    ‖x‖ ≤ ∑ i, |x i| := by
  first
  | apply (sq_le_sq₀ (norm_nonneg x) (Finset.sum_nonneg fun i _ => abs_nonneg (x i))).mp
    rw [QuadraticSeparation.real_norm_sq_eq]
    simpa only [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
        (fun i _ => abs_nonneg (x i)))

theorem dist_le_card_mul {ι : Type*} [Fintype ι] (x y : QuadraticSeparation.Space ι)
    {δ : ℝ} (h : ∀ i, |x i - y i| ≤ δ) : dist x y ≤ Fintype.card ι * δ := by
  first
  | rw [dist_eq_norm]
    apply (norm_le_sum_abs (x - y)).trans
    calc
      _ ≤ ∑ _i : ι, δ := Finset.sum_le_sum (fun i _ => h i)
      _ = Fintype.card ι * δ := by simp

theorem budget_to_netError {n d R k : ℕ}
    {x y : QuadraticSeparation.Space (MultiIndex n d)}
    (h : ∀ α, |x α - y α| ≤ (coordinateBudget n d R : ℝ) * (samplingTolerance k : ℝ)) :
    dist x y ≤ (netError n d R k : ℝ) := by
  first
  | apply (dist_le_card_mul x y h).trans
    simp only [netError, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    have hB : 0 ≤ (coordinateBudget n d R : ℝ) := by
      exact_mod_cast (coordinateBudget_pos n d R).le
    have he : 0 ≤ (samplingTolerance k : ℝ) := by exact_mod_cast (samplingTolerance_pos k).le
    nlinarith

theorem coefficientNet_near (n d R k : ℕ) (q : MultiIndex n d → ℚ)
    (hq : q ∈ coefficientNet n d R k) :
    ∃ c ∈ boundedTarget n d R,
      dist (QuadraticSeparation.ofRat q) c ≤ (netError n d R k : ℝ) := by
  first
  | obtain ⟨L, hL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    have hLi := (mem_candidateTuples L).mp hL
    have hL0 : ∀ i, 0 ∈ L i := fun i => ((mem_candidates (L i)).mp (hLi i)).2
    let K : Fin n → Body d := fun i => body (L i) (hL0 i)
    obtain ⟨c, hc⟩ := exists_volume_polynomial K
    refine ⟨WithLp.toLp 2 c, ⟨c, ⟨K, ?_, hc⟩, rfl⟩, ?_⟩
    · intro i
      exact ⟨zero_mem_body (L i) (hL0 i), candidate_bounded (L i) (hLi i)⟩
    · apply budget_to_netError
      intro α
      have ha := approximateCoefficients_correct L hL0 hc (samplingTolerance k)
        (samplingTolerance_pos k) α
      apply ha.trans
      apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast (samplingTolerance_pos k).le)
      have hC : 0 ≤ (coefficientModulus n d (R : ℚ) : ℝ) := by
        exact_mod_cast coefficientModulus_nonneg n d R
      simp only [coordinateBudget, Rat.cast_add, Rat.cast_one]
      linarith

theorem coefficientNet_covers (n d R k : ℕ)
    (c : QuadraticSeparation.Space (MultiIndex n d)) (hc : c ∈ boundedTarget n d R) :
    ∃ q ∈ coefficientNet n d R k, dist c (QuadraticSeparation.ofRat q) ≤ (netError n d R k : ℝ) := by
  first
  | classical
    obtain ⟨c', ⟨K, hK, hc'⟩, rfl⟩ := hc
    choose L hL hdist using fun i => exists_candidate_near (R := R)
      (k := resolution n d k) (K i) (hK i).1 (hK i).2
    have hL0 : ∀ i, 0 ∈ L i := fun i => ((mem_candidates (L i)).mp (hL i)).2
    let P : Fin n → Body d := fun i => body (L i) (hL0 i)
    obtain ⟨cP, hcP⟩ := exists_volume_polynomial P
    let q := approximateCoefficients L (samplingTolerance k) (samplingTolerance_pos k)
    refine ⟨q, List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨L, (mem_candidateTuples L).mpr hL, rfl⟩), ?_⟩
    apply budget_to_netError
    intro α
    have hgeom := hc'.coefficient_sub_le_of_dist_le hcP (R : ℚ) (by positivity)
      (fun i => (hK i).2) (fun i => candidate_bounded (L i) (hL i))
      (by positivity : 0 ≤ 1 / ((resolution n d k : ℝ) + 1))
      (resolution_bounds n d k).2 hdist α
    have happ := approximateCoefficients_correct L hL0 hcP (samplingTolerance k)
      (samplingTolerance_pos k) α
    have hC : 0 ≤ (coefficientModulus n d (R : ℚ) : ℝ) := by
      exact_mod_cast coefficientModulus_nonneg n d R
    have hgeom' : |c' α - cP α| ≤
        (samplingTolerance k : ℝ) * (coefficientModulus n d (R : ℚ) : ℝ) :=
      hgeom.trans (mul_le_mul_of_nonneg_right (resolution_bounds n d k).1 hC)
    have htri := abs_sub_le (c' α) (cP α) (q α : ℝ)
    rw [abs_sub_comm (cP α) (q α : ℝ)] at htri
    change |c' α - (q α : ℝ)| ≤ _
    have he : 0 ≤ (samplingTolerance k : ℝ) := by exact_mod_cast (samplingTolerance_pos k).le
    simp only [coordinateBudget, Rat.cast_add, Rat.cast_one]
    dsimp [q] at htri ⊢
    nlinarith

/-- The complete finite-net input, with its rational data executable and its
geometric meaning proved for actual compact convex bodies. -/
def model (n d R : ℕ) : QuadraticSeparation.Model (MultiIndex n d) where
  target := boundedTarget n d R
  closed := (isCompact_boundedTarget n d R).isClosed
  net := coefficientNet n d R
  error := netError n d R
  error_nonneg := by
    first
    | intro k
      exact mul_nonneg (mul_nonneg (by positivity) (coordinateBudget_pos n d R).le)
        (samplingTolerance_pos k).le
  error_tendsto := by
    first
    | have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (((Fintype.card (MultiIndex n d) : ℝ) + 1) * (coordinateBudget n d R : ℝ))
      simpa only [netError, samplingTolerance, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_one, mul_zero] using h
  net_near := coefficientNet_near n d R
  covers := coefficientNet_covers n d R

end VolumePolynomials.RationalCoefficientNets
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/rational_coefficient_nets.lean -/

/- BEGIN SOURCE: volume_polynomials/enumerated_quadratic_matrices.lean -/
section

@[expose] public section

set_option autoImplicit false

/-!
# Executable coefficients of the enumerated quadratic forms

The enumerator returns a rational matrix, using only rational arithmetic and
the finite rational admission test. Its specification is proved equal to the
semantic polynomial enumerator. Thus no polynomial implementation is needed
to compute the actual coefficients of the certificates.
-/

open scoped BigOperators

namespace VolumePolynomials.QuadraticSeparation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Encodable ι]

def enumeratedRationalMatrix (M : Model ι) (k : ℕ) : ι → ι → ℚ :=
  match enumeratedCertificate M k with
  | none => fun _ _ => 0
  | some (a, r, _) => rationalMatrix a r

/-- Exact agreement of the executable rational coefficients and the
homogeneous polynomial used in the mathematical characterization. -/
theorem enumeratedRationalMatrix_eval (M : Model ι) (k : ℕ) (c : Space ι) :
    (∑ i, ∑ j, (enumeratedRationalMatrix M k i j : ℝ) * c i * c j) =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => c i) (enumeratedForm M k) := by
  first
  | cases hd : Encodable.decode (α := CertificateIndex ι) k with
    | none => simp [enumeratedRationalMatrix, enumeratedCertificate, enumeratedForm, hd]
    | some z =>
        obtain ⟨a, r, m⟩ := z
        by_cases ha : M.Admitted a r m
        · simp only [enumeratedRationalMatrix, enumeratedCertificate, enumeratedForm,
            hd, if_pos ha, eval_rationalForm]
          exact (quadratic_eq_matrix a r c).symm
        · simp [enumeratedRationalMatrix, enumeratedCertificate, enumeratedForm, hd, ha]

theorem enumeratedRationalMatrix_encode (M : Model ι)
    (a : ι → ℚ) (r : ℚ) (m : ℕ) (h : M.Admitted a r m) :
    enumeratedRationalMatrix M (Encodable.encode (a, r, m)) = rationalMatrix a r := by
  first
  | rw [enumeratedRationalMatrix, enumeratedCertificate_encode M a r m h]

/-- The complete abstract criterion with a literally executable rational
matrix at every natural-number index. Geometry must supply the model and the
four stated identifications before this is applied to a volume locus. -/
theorem countable_matrix_characterization
    (M : Model ι) (V : Set (Space ι))
    (hzero : (0 : Space ι) ∈ V)
    (hnonneg : ∀ c ∈ V, ∀ i, 0 ≤ c i)
    (hnormalize : ∀ c ∈ V, c ≠ 0 → normalize c ∈ M.target)
    (hrealize : ∀ c, 0 < total c → normalize c ∈ M.target → c ∈ V)
    (c : Space ι) :
    c ∈ V ↔ (∀ i, 0 ≤ c i) ∧ ∀ k : ℕ,
      0 ≤ ∑ i, ∑ j, (enumeratedRationalMatrix M k i j : ℝ) * c i * c j := by
  first
  | simp only [enumeratedRationalMatrix_eval]
    exact countable_coefficient_characterization M V hzero hnonneg hnormalize hrealize c

end VolumePolynomials.QuadraticSeparation
end -- closes the original EOF section from source line 4
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/enumerated_quadratic_matrices.lean -/

/- BEGIN SOURCE: volume_polynomials/main_quadratic_characterization.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# The rational quadratic characterization

This file connects the certified executable finite nets to the literal
volume-polynomial realization locus. The normalization is the proved affine
normalization of actual convex bodies, and nonnegativity comes from the full
volume-polynomial existence theorem. No geometric or computational premise
is added to the final characterization.
-/

open Set
open scoped BigOperators Pointwise

namespace VolumePolynomials

theorem normalized_mem_explicit_boundedLocus {n d : ℕ} (hd : 0 < d)
    {c : Coefficients n d} (hc : c ∈ VolumeLocus n d) (hs : 0 < ∑ α, c α) :
    (∑ α, c α)⁻¹ • c ∈ boundedVolumeLocus n d
      (Icc (fun _ => -(d : ℝ)) (fun _ => (d : ℝ))) := by
  first
  | have hn := smul_mem_volumeLocus hd hc (inv_nonneg.mpr hs.le)
    obtain ⟨K, hK⟩ := hn
    have hsum : ∑ α, ((∑ β, c β)⁻¹ • c) α = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    have hvol : bodyVolume (∑ i, K i) = 1 := hK.sum_coefficients.symm.trans hsum
    obtain ⟨g, p, hg, hp, h0, hbox⟩ := explicit_normalization hd K hvol
    let L : Fin n → Body d := fun i => mapBody g (translateBody (-p i) (K i))
    have hL : Realizes L ((∑ α, c α)⁻¹ • c) :=
      (hK.translate (fun i => -p i)).map_of_abs_det_one g hg
    refine ⟨L, ?_, hL⟩
    intro i
    exact ⟨h0 i, fun x hx => hbox (body_le_sum_of_zero_mem L h0 i hx)⟩

namespace Main

open QuadraticSeparation

/-- At every natural-number index this returns the actual rational
coefficients of a homogeneous quadratic form. -/
def volumeInequalityMatrix (n d k : ℕ) : MultiIndex n d → MultiIndex n d → ℚ :=
  enumeratedRationalMatrix (RationalCoefficientNets.model n d d) k

/-- The equivalent semantic multivariate polynomial. Its matrix coefficients
are given by the executable definition above. -/
noncomputable def volumeInequalityPolynomial (n d k : ℕ) : MvPolynomial (MultiIndex n d) ℚ :=
  enumeratedForm (RationalCoefficientNets.model n d d) k

theorem volumeInequalityPolynomial_homogeneous (n d k : ℕ) :
    (volumeInequalityPolynomial n d k).IsHomogeneous 2 :=
  enumeratedForm_isHomogeneous _ _

theorem volumeInequalityMatrix_eval (n d k : ℕ) (c : Coefficients n d) :
    (∑ α, ∑ β, (volumeInequalityMatrix n d k α β : ℝ) * c α * c β) =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) c (volumeInequalityPolynomial n d k) :=
  enumeratedRationalMatrix_eval _ _ (WithLp.toLp 2 c)

/-- Theorem 1.3, in executable rational-matrix form, for every number of
bodies and every positive ambient dimension. Every coefficient, every real
nonnegative Minkowski weight, and every realization is retained. -/
theorem volumeLocus_iff_countableQuadratics (n d : ℕ) (hd : 0 < d)
    (c : Coefficients n d) :
    c ∈ VolumeLocus n d ↔
      (∀ α, 0 ≤ c α) ∧ ∀ k : ℕ,
        0 ≤ ∑ α, ∑ β, (volumeInequalityMatrix n d k α β : ℝ) * c α * c β := by
  first
  | let V : Set (QuadraticSeparation.Space (MultiIndex n d)) :=
      {x | WithLp.ofLp x ∈ VolumeLocus n d}
    have hzero : (0 : QuadraticSeparation.Space (MultiIndex n d)) ∈ V :=
      zero_mem_volumeLocus hd
    have hnonneg : ∀ x ∈ V, ∀ α, 0 ≤ x α := by
      intro x hx α
      obtain ⟨K, hK⟩ := hx
      exact hK.coefficients_nonnegative α
    have hnormalize : ∀ x ∈ V, x ≠ 0 →
        normalize x ∈ (RationalCoefficientNets.model n d d).target := by
      intro x hx hx0
      have hs : 0 < total x := total_pos (hnonneg x hx) hx0
      have h := normalized_mem_explicit_boundedLocus hd hx hs
      exact ⟨(total x)⁻¹ • WithLp.ofLp x, h, rfl⟩
    have hrealize : ∀ x, 0 < total x →
        normalize x ∈ (RationalCoefficientNets.model n d d).target → x ∈ V := by
      intro x hs hx
      obtain ⟨y, hy, hyeq⟩ := hx
      have hnorm : WithLp.ofLp (normalize x) ∈ VolumeLocus n d := by
        rw [← hyeq]
        exact boundedVolumeLocus_subset n d _ hy
      have h := smul_mem_volumeLocus hd hnorm hs.le
      change (total x) • ((total x)⁻¹ • WithLp.ofLp x) ∈ VolumeLocus n d at h
      change WithLp.ofLp x ∈ VolumeLocus n d
      simpa only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] using h
    exact countable_matrix_characterization (RationalCoefficientNets.model n d d)
      V hzero hnonneg hnormalize hrealize (WithLp.toLp 2 c)

/-- The original polynomial formulation of the same exact characterization. -/
theorem volumeLocus_iff_enumeratedPolynomials (n d : ℕ) (hd : 0 < d)
    (c : Coefficients n d) :
    c ∈ VolumeLocus n d ↔
      (∀ α, 0 ≤ c α) ∧ ∀ k : ℕ,
        0 ≤ MvPolynomial.eval₂ (algebraMap ℚ ℝ) c (volumeInequalityPolynomial n d k) := by
  first
  | rw [volumeLocus_iff_countableQuadratics n d hd]
    simp only [volumeInequalityMatrix_eval]

/-- The complete countable homogeneous rational quadratic family in Theorem 1.3.
Its actual rational coefficients are computed by `volumeInequalityMatrix`. -/
theorem countable_characterization (n d : ℕ) (hd : 0 < d) :
    (∀ k, (volumeInequalityPolynomial n d k).IsHomogeneous 2) ∧
      ∀ c : Coefficients n d, c ∈ VolumeLocus n d ↔
        (∀ α, 0 ≤ c α) ∧ ∀ k : ℕ,
          0 ≤ MvPolynomial.eval₂ (algebraMap ℚ ℝ) c (volumeInequalityPolynomial n d k) :=
  ⟨volumeInequalityPolynomial_homogeneous n d,
    volumeLocus_iff_enumeratedPolynomials n d hd⟩

end Main
end VolumePolynomials
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: volume_polynomials/main_quadratic_characterization.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/core.lean -/
section


@[expose] public section

/-!
# The compact section of geometric mixed-volume rays

The imported volume-polynomial development defines `Realizes K c` by equality with
Lebesgue volume of the weighted Minkowski sum, for all nonnegative real weights.
Here the coordinates of the section are the mixed entries, before multinomial factors.
-/

open Set
open scoped BigOperators

namespace Diagonal.Geometry

open VolumePolynomials

/-- Number of ordered lists of labels with the multiplicities prescribed by `α`. -/
def multiplicity {n d : ℕ} (α : MultiIndex n d) : ℕ :=
  Nat.multinomial Finset.univ (fun i => (α.val i : ℕ))

theorem multiplicity_pos {n d : ℕ} (α : MultiIndex n d) :
    0 < multiplicity α := Nat.multinomial_pos _ _

/-- Turn raw mixed volumes into ordinary monomial coefficients. -/
def ordinary {n d : ℕ} (v : Coefficients n d) : Coefficients n d :=
  fun α => (multiplicity α : ℝ) * v α

@[simp] theorem ordinary_zero (n d : ℕ) : ordinary (0 : Coefficients n d) = 0 := by
  funext α
  simp [ordinary]

def mixedLocus (n d : ℕ) : Set (Coefficients n d) :=
  ordinary ⁻¹' VolumeLocus n d

theorem mem_mixedLocus {n d : ℕ} {v : Coefficients n d} :
    v ∈ mixedLocus n d ↔ ∃ K : Fin n → Body d, Realizes K (ordinary v) :=
  Iff.rfl

theorem mixedLocus_nonneg {n d : ℕ} {v : Coefficients n d} (hv : v ∈ mixedLocus n d)
    (α : MultiIndex n d) : 0 ≤ v α := by
  have h := volumeLocus_coefficients_nonnegative hv α
  have hp : (0 : ℝ) < multiplicity α := by exact_mod_cast multiplicity_pos α
  exact nonneg_of_mul_nonneg_right h hp

theorem isClosed_mixedLocus (n d : ℕ) (hd : 0 < d) : IsClosed (mixedLocus n d) :=
  (isClosed_volumeLocus n d hd).preimage (by unfold ordinary; fun_prop)

theorem zero_mem_mixedLocus (n d : ℕ) (hd : 0 < d) : 0 ∈ mixedLocus n d := by
  change ordinary (0 : Coefficients n d) ∈ VolumeLocus n d
  rw [ordinary_zero]
  exact zero_mem_volumeLocus hd

theorem ordinary_smul {n d : ℕ} (a : ℝ) (v : Coefficients n d) :
    ordinary (a • v) = a • ordinary v := by
  funext α
  simp only [ordinary, Pi.smul_apply, smul_eq_mul]
  ring

theorem smul_mem_mixedLocus {n d : ℕ} (hd : 0 < d) {v : Coefficients n d}
    (hv : v ∈ mixedLocus n d) {a : ℝ} (ha : 0 ≤ a) : a • v ∈ mixedLocus n d := by
  change ordinary (a • v) ∈ VolumeLocus n d
  rw [ordinary_smul]
  exact smul_mem_volumeLocus hd hv ha

/-- The projective section obtained by taking the sum of *mixed* entries to be one. -/
def mixedSlice (n d : ℕ) : Set (Coefficients n d) :=
  {v | v ∈ mixedLocus n d ∧ ∑ α, v α = 1}

theorem mixedSlice_nonneg {n d : ℕ} {v : Coefficients n d} (hv : v ∈ mixedSlice n d)
    (α : MultiIndex n d) : 0 ≤ v α := mixedLocus_nonneg hv.1 α

theorem mixedSlice_sum {n d : ℕ} {v : Coefficients n d} (hv : v ∈ mixedSlice n d) :
    ∑ α, v α = 1 := hv.2

theorem isCompact_mixedSlice (n d : ℕ) (hd : 0 < d) : IsCompact (mixedSlice n d) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : Coefficients n d) 1) isCompact_Icc
  · exact (isClosed_mixedLocus n d hd).inter
      (isClosed_eq (continuous_coefficientSum n d) continuous_const)
  · intro v hv
    refine ⟨fun α => mixedSlice_nonneg hv α, fun α => ?_⟩
    change v α ≤ 1
    rw [← mixedSlice_sum hv]
    exact Finset.single_le_sum (f := v) (fun i _ => mixedSlice_nonneg hv i) (Finset.mem_univ α)

theorem sum_pos_of_nonzero {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hn : ∀ i, 0 ≤ v i) (hv : v ≠ 0) : 0 < ∑ i, v i := by
  classical
  by_contra! h
  have he := le_antisymm h (Finset.sum_nonneg fun i _ => hn i)
  apply hv
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp he i (Finset.mem_univ _)

theorem normalized_mem_mixedSlice {n d : ℕ} (hd : 0 < d) {v : Coefficients n d}
    (hv : v ∈ mixedLocus n d) (hs : 0 < ∑ α, v α) :
    (∑ α, v α)⁻¹ • v ∈ mixedSlice n d := by
  refine ⟨smul_mem_mixedLocus hd hv (inv_nonneg.mpr hs.le), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']

theorem mixedSlice_nonempty (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (mixedSlice n d).Nonempty := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let K : Fin n → Body d := fun j => if i = j then unitCube d else 0
  obtain ⟨c, hc⟩ := exists_volume_polynomial K
  have hsum : ∑ α, c α = 1 := by
    rw [hc.sum_coefficients]
    simp [K]
  let v : Coefficients n d := fun α => c α / (multiplicity α : ℝ)
  have he : ordinary v = c := by
    funext α
    have hp : (multiplicity α : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos α).ne'
    change (multiplicity α : ℝ) * (c α / (multiplicity α : ℝ)) = c α
    field_simp
  have hv : v ∈ mixedLocus n d := by
    change ordinary v ∈ VolumeLocus n d
    rw [he]
    exact ⟨K, hc⟩
  have hv0 : v ≠ 0 := by
    intro hz
    have hcz : c = 0 := by simpa [hz] using he.symm
    simp [hcz] at hsum
  exact ⟨_, normalized_mem_mixedSlice hd hv (sum_pos_of_nonzero (mixedLocus_nonneg hv) hv0)⟩

end Diagonal.Geometry
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/core.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/separation.lean -/
section


@[expose] public section

/-! # Diagonal separation on a normalized coefficient cone

On the slice where the coordinates sum to one, a rank-one-over-diagonal
Rayleigh quotient with full numerator is the reciprocal of its diagonal
energy. Rational positive diagonal energies detect every point outside a
compact normalized locus, including points with some zero coordinates. -/

namespace Diagonal.Separation

variable {ι : Type*} [Fintype ι]

/-- The diagonal quadratic form with the indicated real weights. -/
def energy (w x : ι → ℝ) : ℝ := ∑ i, w i * (x i)^2

/-- Each positive rational diagonal energy is at least its infimum on the
locus. For a compact nonempty locus the infimum is attained. -/
def passes (S : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  ∀ w : ι → ℚ, (∀ i, 0 < w i) →
    ∃ y ∈ S, energy (fun i => (w i : ℝ)) y ≤ energy (fun i => (w i : ℝ)) x

private def sqError (x y : ι → ℝ) : ℝ := ∑ i, (y i - x i)^2

private lemma sqError_pos {x y : ι → ℝ} (h : y ≠ x) : 0 < sqError x y := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
    by_contra! h'
    exact h (funext h')
  have hle : (y i - x i)^2 ≤ sqError x y :=
    Finset.single_le_sum (f := fun j => (y j - x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)) hle

private lemma reciprocal_identity (b z : ι → ℝ) (hb : ∀ i, 0 < b i) :
    (∑ i, (z i - b i)^2 / b i) =
      energy (fun i => (b i)⁻¹) z - 2 * (∑ i, z i) + ∑ i, b i := by
  unfold energy
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [ne_of_gt (hb i)]
  ring

/-- A point passing every rational test can be approximated in squared
Euclidean distance at any prescribed tolerance. Upper rational rounding
keeps all reciprocal weights finite at zero coordinates. -/
private lemma approximate_of_passes {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (hp : passes S x) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ y ∈ S, sqError x y ≤ 6 * (Fintype.card ι : ℝ) * η := by
  classical
  have hchoice (i : ι) : ∃ q : ℚ, x i < (q : ℝ) ∧ (q : ℝ) < x i + η :=
    exists_rat_btwn (lt_add_of_pos_right _ hη)
  choose q hlo hhi using hchoice
  let b : ι → ℝ := fun i => (q i : ℝ)
  have hlo' (i) : x i ≤ b i := (hlo i).le
  have hhi' (i) : b i ≤ x i + η := (hhi i).le
  have hb (i) : 0 < b i := lt_of_le_of_lt (hx_nonneg i) (hlo i)
  have hx₁ (i) : x i ≤ 1 := by
    rw [← hx_sum]
    exact Finset.single_le_sum (f := x) (fun j _ => hx_nonneg j) (Finset.mem_univ i)
  have hb₂ (i) : b i ≤ 2 := by linarith [hhi' i, hx₁ i]
  obtain ⟨y, hy, henergy⟩ := hp (fun i => (q i)⁻¹) (by
    intro i
    apply inv_pos.mpr
    have h : (0 : ℝ) < (q i : ℝ) := hb i
    exact_mod_cast h)
  have henergy' : energy (fun i => (b i)⁻¹) y ≤ energy (fun i => (b i)⁻¹) x := by
    simpa [b] using henergy
  have hcompare : (∑ i, (y i - b i)^2 / b i) ≤ ∑ i, (x i - b i)^2 / b i := by
    rw [reciprocal_identity b y hb, reciprocal_identity b x hb, hS_sum y hy, hx_sum]
    linarith
  have hweight (i) : (x i - b i)^2 / b i ≤ η := by
    apply le_trans _ (show b i - x i ≤ η by linarith [hhi' i])
    apply (div_le_iff₀ (hb i)).2
    nlinarith [mul_nonneg (hx_nonneg i) (sub_nonneg.mpr (hlo' i))]
  have hbound : (∑ i, (y i - b i)^2 / b i) ≤ (Fintype.card ι : ℝ) * η := by
    calc
      _ ≤ ∑ i, (x i - b i)^2 / b i := hcompare
      _ ≤ ∑ _i : ι, η := Finset.sum_le_sum (fun i _ => hweight i)
      _ = _ := by simp
  have hxerr (i) : (x i - b i)^2 ≤ η := by
    have h₀ : 0 ≤ b i - x i := sub_nonneg.mpr (hlo' i)
    have h₁ : b i - x i ≤ η := by linarith [hhi' i]
    nlinarith [mul_nonneg h₀ (show 0 ≤ 1 - (b i - x i) by linarith)]
  have hyerr (i) : (y i - b i)^2 ≤ 2 * ((y i - b i)^2 / b i) := by
    have h₀ : 0 ≤ (y i - b i)^2 / b i := div_nonneg (sq_nonneg _) (hb i).le
    calc
      _ = ((y i - b i)^2 / b i) * b i := (div_mul_cancel₀ _ (ne_of_gt (hb i))).symm
      _ ≤ ((y i - b i)^2 / b i) * 2 := mul_le_mul_of_nonneg_left (hb₂ i) h₀
      _ = _ := mul_comm _ _
  refine ⟨y, hy, ?_⟩
  calc
    sqError x y ≤ ∑ i, (4 * ((y i - b i)^2 / b i) + 2 * η) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (y i - b i + (x i - b i)), hxerr i, hyerr i]
    _ = 4 * (∑ i, (y i - b i)^2 / b i) + (Fintype.card ι : ℝ) * (2 * η) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ _ := by linarith

/-- Rational diagonal energies characterize any compact locus of normalized
nonnegative arrays. The full numerator equals one on this slice. -/
theorem mem_iff_passes {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hcompact : IsCompact S) (_hS_nonneg : ∀ y ∈ S, ∀ i, 0 ≤ y i)
    (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    x ∈ S ↔ passes S x := by
  classical
  constructor
  · intro hx w _
    exact ⟨x, hx, le_rfl⟩
  · intro hp
    obtain ⟨y, hy, _⟩ := hp (fun _ => 1) (fun _ => by decide)
    have hcont : Continuous (sqError x) := by
      unfold sqError
      fun_prop
    obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn ⟨y, hy⟩ hcont.continuousOn
    by_contra hnot
    have hδ : 0 < sqError x z := sqError_pos (fun h => hnot (h ▸ hz))
    let N : ℝ := Fintype.card ι
    let η := min 1 (sqError x z / (12 * (N + 1)))
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hden : 0 < 12 * (N + 1) := by linarith
    have hη : 0 < η := lt_min (by norm_num) (div_pos hδ hden)
    have hη₁ : η ≤ 1 := min_le_left _ _
    have hsmall : η * (12 * (N + 1)) ≤ sqError x z :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    obtain ⟨v, hv, hdist⟩ := approximate_of_passes hS_sum hx_nonneg hx_sum hp hη hη₁
    have hlower : sqError x z ≤ sqError x v := hmin hv
    change sqError x v ≤ 6 * N * η at hdist
    nlinarith [mul_nonneg hN hη.le]

/-- A nonmember violates a homogeneous diagonal quadratic with positive
rational weights and coefficient. The inequality is valid on the entire
compact locus. -/
theorem exists_rational_diagonal_separator {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hcompact : IsCompact S) (hne : S.Nonempty)
    (hS_nonneg : ∀ y ∈ S, ∀ i, 0 ≤ y i) (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) (hout : x ∉ S) :
    ∃ (w : ι → ℚ) (c : ℚ), (∀ i, 0 < w i) ∧ 0 < c ∧
      (∀ y ∈ S, (∑ i, y i)^2 ≤ (c : ℝ) * energy (fun i => (w i : ℝ)) y) ∧
      (c : ℝ) * energy (fun i => (w i : ℝ)) x < (∑ i, x i)^2 := by
  classical
  have hn := (mem_iff_passes hcompact hS_nonneg hS_sum hx_nonneg hx_sum).not.mp hout
  unfold passes at hn
  push Not at hn
  obtain ⟨w, hw, hgap⟩ := hn
  let W : ι → ℝ := fun i => (w i : ℝ)
  have hc : Continuous (energy W) := by unfold energy; fun_prop
  obtain ⟨z, hz, hzmin⟩ := hcompact.exists_isMinOn hne hc.continuousOn
  obtain ⟨r, hrx, hrz⟩ : ∃ r : ℚ, energy W x < (r : ℝ) ∧ (r : ℝ) < energy W z :=
    exists_rat_btwn (hgap z hz)
  have hnonneg : 0 ≤ energy W x := by
    unfold energy
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (show 0 ≤ W i by dsimp [W]; exact_mod_cast (hw i).le) (sq_nonneg _)
  have hr : (0 : ℝ) < r := lt_of_le_of_lt hnonneg hrx
  have hrq : 0 < r := by exact_mod_cast hr
  refine ⟨w, r⁻¹, hw, inv_pos.mpr hrq, ?_, ?_⟩
  · intro y hy
    rw [hS_sum y hy, one_pow, Rat.cast_inv, inv_mul_eq_div]
    exact (one_le_div hr).mpr (hrz.le.trans (hzmin hy))
  · rw [hx_sum, one_pow, Rat.cast_inv, inv_mul_eq_div]
    exact (div_lt_one hr).mpr hrx

/-- On the nonnegative unit-sum slice, positive rational full-numerator
diagonal inequalities valid throughout a compact nonempty set cut out that
set exactly. -/
theorem mem_iff_diagonal_inequalities {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hcompact : IsCompact S) (hne : S.Nonempty)
    (hS_nonneg : ∀ y ∈ S, ∀ i, 0 ≤ y i) (hS_sum : ∀ y ∈ S, ∑ i, y i = 1)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    x ∈ S ↔ ∀ (w : ι → ℚ) (c : ℚ), (∀ i, 0 < w i) → 0 < c →
      (∀ y ∈ S, (∑ i, y i)^2 ≤ (c : ℝ) * energy (fun i => (w i : ℝ)) y) →
      (∑ i, x i)^2 ≤ (c : ℝ) * energy (fun i => (w i : ℝ)) x := by
  constructor
  · exact fun hx _ _ _ _ h => h x hx
  · intro h
    by_contra hout
    obtain ⟨w, c, hw, hc, hvalid, hfail⟩ :=
      exists_rational_diagonal_separator hcompact hne hS_nonneg hS_sum hx_nonneg hx_sum hout
    exact hfail.not_ge (h w c hw hc hvalid)

end Diagonal.Separation
end -- closes the original EOF section from source line 12
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/separation.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry.lean -/
section


@[expose] public section

/-!
# Sharp quadratic inequalities for the mixed volumes of actual convex bodies

The constant is an extremum over the section of the geometric realization cone.
The proof of sufficiency uses only the full numerator, via rational diagonal
separation. The arbitrary numerators give the remaining sharp inequalities.
-/

open Set VolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

open Diagonal.Separation (energy)

/-- The selected numerator is written in raw mixed entries, without multinomial factors. -/
def ratio {ι : Type*} [Fintype ι] (J : Finset ι) (w v : ι → ℝ) : ℝ :=
  (∑ i ∈ J, v i)^2 / energy w v

def sharpConstant (n d : ℕ) (J : Finset (MultiIndex n d)) (w : Coefficients n d) : ℝ :=
  sSup (ratio J w '' mixedSlice n d)

theorem energy_pos {ι : Type*} [Fintype ι] {w v : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hv : v ≠ 0) : 0 < energy w v := by
  classical
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

theorem ne_zero_of_sum_one {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hs : ∑ i, x i = 1) : x ≠ 0 := by
  rintro rfl
  simp at hs

theorem continuousOn_ratio {n d : ℕ} (J : Finset (MultiIndex n d)) {w : Coefficients n d}
    (hw : ∀ α, 0 < w α) : ContinuousOn (ratio J w) (mixedSlice n d) := by
  apply ContinuousOn.div
  · exact (show Continuous (fun v : Coefficients n d => (∑ i ∈ J, v i)^2) by
      fun_prop).continuousOn
  · exact (show Continuous (energy w) by unfold energy; fun_prop).continuousOn
  · intro y hy
    exact (energy_pos hw (ne_zero_of_sum_one (mixedSlice_sum hy))).ne'

/-- The supremum defining every sharp constant is realized by a geometric array. -/
theorem sharpConstant_attained (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ α, 0 < w α) :
    ∃ z ∈ mixedSlice n d, sharpConstant n d J w = ratio J w z ∧
      ∀ y ∈ mixedSlice n d, ratio J w y ≤ ratio J w z :=
  (isCompact_mixedSlice n d hd).exists_sSup_image_eq_and_ge
    (mixedSlice_nonempty n d hn hd) (continuousOn_ratio J hw)

theorem energy_smul {ι : Type*} [Fintype ι] (w v : ι → ℝ) (a : ℝ) :
    energy w (a • v) = a^2 * energy w v := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem ratio_smul {ι : Type*} [Fintype ι] (J : Finset ι) (w v : ι → ℝ)
    {a : ℝ} (ha : a ≠ 0) : ratio J w (a • v) = ratio J w v := by
  simp only [ratio, energy_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ha)

/-- For strictly positive weights the genuine geometric arrays satisfy the sharp inequality. -/
theorem sharp_inequality {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {v : Coefficients n d} (hv : v ∈ mixedLocus n d) (J : Finset (MultiIndex n d))
    {w : Coefficients n d} (hw : ∀ α, 0 < w α) :
    (∑ α ∈ J, v α)^2 ≤ sharpConstant n d J w * energy w v := by
  by_cases hv0 : v = 0
  · simp [hv0, energy]
  have hs := sum_pos_of_nonzero (mixedLocus_nonneg hv) hv0
  have hnorm := normalized_mem_mixedSlice hd hv hs
  obtain ⟨z, _, hval, hmax⟩ := sharpConstant_attained n d hn hd J hw
  have hle := hmax _ hnorm
  rw [ratio_smul J w v (inv_ne_zero hs.ne'), ← hval] at hle
  exact (div_le_iff₀ (energy_pos hw hv0)).mp hle

private theorem normalized_passes_of_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {v : Coefficients n d} (hv : v ≠ 0) (hs : 0 < ∑ α, v α)
    (h : ∀ w : MultiIndex n d → ℚ, (∀ α, 0 < w α) →
      (∑ α, v α)^2 ≤ sharpConstant n d Finset.univ (fun α => (w α : ℝ)) *
        energy (fun α => (w α : ℝ)) v) :
    Diagonal.Separation.passes (mixedSlice n d) ((∑ α, v α)⁻¹ • v) := by
  intro w hw
  let W : Coefficients n d := fun α => (w α : ℝ)
  have hW (α) : 0 < W α := by
    change (0 : ℝ) < (w α : ℝ)
    exact_mod_cast hw α
  let x := (∑ α, v α)⁻¹ • v
  have hxsum : ∑ α, x α = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
  have hxpos := energy_pos hW (ne_zero_of_sum_one hxsum)
  obtain ⟨z, hz, hval, _⟩ := sharpConstant_attained n d hn hd Finset.univ hW
  have hzsum := mixedSlice_sum hz
  have hzpos := energy_pos hW (ne_zero_of_sum_one hzsum)
  have hle : ratio Finset.univ W v ≤ sharpConstant n d Finset.univ W :=
    (div_le_iff₀ (energy_pos hW hv)).mpr (h w hw)
  have hratio : ratio Finset.univ W x ≤ ratio Finset.univ W z := by
    rw [show ratio Finset.univ W x = ratio Finset.univ W v from
      ratio_smul _ _ _ (inv_ne_zero hs.ne'), ← hval]
    exact hle
  simp only [ratio, hxsum, hzsum, one_pow] at hratio
  exact ⟨z, hz, (one_div_le_one_div hxpos hzpos).mp hratio⟩

/-- The full numerator alone suffices. This statement includes arrays on every coordinate
face and the zero array, with its point-body realization. -/
theorem mixedLocus_iff_full_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    v ∈ mixedLocus n d ↔ (∀ α, 0 ≤ v α) ∧
      ∀ w : MultiIndex n d → ℚ, (∀ α, 0 < w α) →
        (∑ α, v α)^2 ≤ sharpConstant n d Finset.univ (fun α => (w α : ℝ)) *
          energy (fun α => (w α : ℝ)) v := by
  constructor
  · intro hv
    exact ⟨mixedLocus_nonneg hv, fun w hw =>
      sharp_inequality hn hd hv Finset.univ (fun α => by exact_mod_cast hw α)⟩
  · rintro ⟨hpos, hall⟩
    by_cases hz : v = 0
    · simpa [hz] using zero_mem_mixedLocus n d hd
    have hs := sum_pos_of_nonzero hpos hz
    have hp := normalized_passes_of_sharp hn hd hz hs hall
    have HX : (∑ α, v α)⁻¹ • v ∈ mixedSlice n d := by
      apply (Diagonal.Separation.mem_iff_passes (isCompact_mixedSlice n d hd)
        (fun _ hy => mixedSlice_nonneg hy) (fun _ hy => mixedSlice_sum hy) ?_ ?_).mpr hp
      · intro α
        exact mul_nonneg (inv_nonneg.mpr hs.le) (hpos α)
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    have hv := smul_mem_mixedLocus hd HX.1 hs.le
    simpa only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] using hv

/-- Finite subsets and positive rational diagonal weights characterize the literal volume
polynomial of a common tuple of compact convex bodies, in every positive dimension. -/
theorem realizes_iff_sharp_diagonals {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    (∃ K : Fin n → Body d, Realizes K (ordinary v)) ↔ (∀ α, 0 ≤ v α) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ α, 0 < w α) →
        (∑ α ∈ J, v α)^2 ≤ sharpConstant n d J (fun α => (w α : ℝ)) *
          energy (fun α => (w α : ℝ)) v := by
  change v ∈ mixedLocus n d ↔ _
  constructor
  · intro hv
    exact ⟨mixedLocus_nonneg hv, fun J w hw =>
      sharp_inequality hn hd hv J (fun α => by exact_mod_cast hw α)⟩
  · rintro ⟨hpos, h⟩
    exact (mixedLocus_iff_full_sharp hn hd v).mpr ⟨hpos, h Finset.univ⟩

end Diagonal.Geometry
end -- closes the original EOF section from source line 19
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/grid_bounds.lean -/
section


@[expose] public section

/-! # Multiplicative errors for diagonal Rayleigh quotients on lattice grids -/

open Filter
open scoped Topology

namespace Diagonal.GridBounds
open Diagonal.Separation (energy)

variable {ι : Type*} [Fintype ι]

/-- Selection and multinomial normalization are both absorbed into $\ell$. -/
def linearValue (ℓ p : ι → ℝ) : ℝ := ∑ i, ℓ i * p i

noncomputable def ratio (h ℓ p : ι → ℝ) : ℝ := (linearValue ℓ p)^2 / energy h p

noncomputable def maxWeight [Nonempty ι] (h : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h

/-- The ceiling permits rational upper bounds when the input weights are rational. -/
noncomputable def errorCoefficient [Nonempty ι] (h : ι → ℝ) : ℕ :=
  ⌈Real.sqrt (maxWeight h * ∑ i, (h i)⁻¹)⌉₊

private lemma energy_nonneg (h p : ι → ℝ) (hh : ∀ i, 0 ≤ h i) : 0 ≤ energy h p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (sq_nonneg _)

private lemma sum_one_energy {h p : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hs : ∑ i, p i = 1) : 1 ≤ (∑ i, (h i)⁻¹) * energy h p := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := p) (f := fun i => (h i)⁻¹) (g := fun i => h i * (p i)^2) Finset.univ
    (fun i _ => (inv_pos.mpr (hh i)).le) (fun i _ => mul_nonneg (hh i).le (sq_nonneg _))
    (fun i _ => by rw [← mul_assoc, inv_mul_cancel₀ (hh i).ne', one_mul])
  simpa [hs, energy] using hc

private lemma energy_pos {h p : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hs : ∑ i, p i = 1) : 0 < energy h p := by
  have hc := sum_one_energy hh hs
  have he := energy_nonneg h p fun i => (hh i).le
  by_contra! hle
  rw [le_antisymm hle he, mul_zero] at hc
  norm_num at hc

private lemma length_add_le (h p e : ι → ℝ) (hh : ∀ i, 0 ≤ h i) :
    Real.sqrt (energy h (fun i => p i + e i)) ≤
      Real.sqrt (energy h p) + Real.sqrt (energy h e) := by
  let c : ℝ := ∑ i, h i * p i * e i
  have hcs : c ^ 2 ≤ energy h p * energy h e := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => mul_nonneg (hh i) (sq_nonneg _)
    · exact fun i _ => mul_nonneg (hh i) (sq_nonneg _)
    · intro i _
      exact le_of_eq (by ring)
  have he₁ := energy_nonneg h p hh
  have he₂ := energy_nonneg h e hh
  have hc : c ≤ Real.sqrt (energy h p) * Real.sqrt (energy h e) := by
    rw [← Real.sqrt_mul he₁]
    exact Real.le_sqrt_of_sq_le hcs
  have hex : energy h (fun i => p i + e i) = energy h p + 2*c + energy h e := by
    unfold energy c
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [hex]
  nlinarith [Real.sq_sqrt he₁, Real.sq_sqrt he₂]

private lemma max_le_coeff_sq_energy [Nonempty ι] {h p : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hs : ∑ i, p i = 1) :
    maxWeight h ≤ (errorCoefficient h : ℝ)^2 * energy h p := by
  have hmax (i : ι) : h i ≤ maxWeight h := Finset.le_sup' h (Finset.mem_univ i)
  have hm := (hh (Classical.arbitrary ι)).le.trans (hmax _)
  have hceil : Real.sqrt (maxWeight h * ∑ i, (h i)⁻¹) ≤ (errorCoefficient h : ℝ) :=
    Nat.le_ceil _
  have hc := (Real.sqrt_le_iff.mp hceil).2
  calc
    maxWeight h = maxWeight h * 1 := (mul_one _).symm
    _ ≤ maxWeight h * ((∑ i, (h i)⁻¹) * energy h p) :=
      mul_le_mul_of_nonneg_left (sum_one_energy hh hs) hm
    _ = (maxWeight h * ∑ i, (h i)⁻¹) * energy h p := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (energy_pos hh hs).le

/-- The comparison underlying the rational upper mesh bound. Both arrays are
ordinary coefficient probabilities. A one-sided comparison in every
coordinate suffices, including when some of the coordinates vanish. -/
theorem ratio_le_of_dominated [Nonempty ι] {h ℓ p q : ι → ℝ} {ρ : ℝ}
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (ht : ∑ i, q i = 1)
    (hρ : 1 ≤ ρ) (hdom : ∀ i, p i ≤ ρ * q i) :
    ratio h ℓ p ≤ (1 + (errorCoefficient h : ℝ) * (ρ - 1))^2 * ratio h ℓ q := by
  classical
  let e := fun i => ρ * q i - p i
  let H : ℝ := errorCoefficient h
  let f : ℝ := 1 + H * (ρ - 1)
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have hd : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have he (i) : 0 ≤ e i := sub_nonneg.mpr (hdom i)
  have hes : ∑ i, e i = ρ - 1 := by
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, ht, mul_one]
  have hmax (i : ι) : h i ≤ maxWeight h := Finset.le_sup' h (Finset.mem_univ i)
  have hm := (hh (Classical.arbitrary ι)).le.trans (hmax _)
  have hemax : energy h e ≤ maxWeight h * (ρ - 1)^2 := by
    calc
      energy h e ≤ ∑ i, maxWeight h * (e i)^2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _))
      _ = maxWeight h * ∑ i, (e i)^2 := (Finset.mul_sum ..).symm
      _ ≤ maxWeight h * (∑ i, e i)^2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => he i)) hm
      _ = _ := by rw [hes]
  have hep := energy_pos hh hs
  have heq := energy_pos hh ht
  have hen : Real.sqrt (energy h e) ≤ H * (ρ - 1) * Real.sqrt (energy h p) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc energy h e ≤ maxWeight h * (ρ - 1)^2 := hemax
         _ ≤ (H^2 * energy h p) * (ρ - 1)^2 :=
           mul_le_mul_of_nonneg_right (max_le_coeff_sq_energy hh hs) (sq_nonneg _)
         _ = _ := by simp only [mul_pow, Real.sq_sqrt hep.le]; ring
  have hl := length_add_le h p e (fun i => (hh i).le)
  have heid : energy h (fun i => p i + e i) = ρ^2 * energy h q := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [e]
    ring
  rw [heid] at hl
  have hg : Real.sqrt (ρ^2 * energy h q) ≤ f * Real.sqrt (energy h p) := by
    dsimp [f]
    linarith
  have hsq : ρ^2 * energy h q ≤ f^2 * energy h p := by
    have := (Real.sqrt_le_iff.mp hg).2
    simpa only [mul_pow, Real.sq_sqrt hep.le] using this
  have hlin : linearValue ℓ p ≤ ρ * linearValue ℓ q := by
    unfold linearValue
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hdom i) (hℓ i)
  have hln : 0 ≤ linearValue ℓ p := Finset.sum_nonneg fun i _ => mul_nonneg (hℓ i) (hp i)
  have hn : (linearValue ℓ p)^2 ≤ ρ^2 * (linearValue ℓ q)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hln hlin _
  have hfinish : (linearValue ℓ p)^2 * energy h q ≤
      (f^2 * (linearValue ℓ q)^2) * energy h p := by
    calc
      _ ≤ (ρ^2 * (linearValue ℓ q)^2) * energy h q :=
        mul_le_mul_of_nonneg_right hn heq.le
      _ = (linearValue ℓ q)^2 * (ρ^2 * energy h q) := by ring
      _ ≤ (linearValue ℓ q)^2 * (f^2 * energy h p) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by ring
  change (linearValue ℓ p)^2 / energy h p ≤ f^2 * ((linearValue ℓ q)^2 / energy h q)
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ hep heq).mpr hfinish

/-- Supremum of the quotient over a set of normalized coefficient vectors. -/
noncomputable def best (h ℓ : ι → ℝ) (S : Set (ι → ℝ)) : ℝ :=
  sSup (ratio h ℓ '' S)

theorem best_isGreatest {S : Set (ι → ℝ)} {h ℓ : ι → ℝ} (hK : IsCompact S)
    (hne : S.Nonempty) (hh : ∀ i, 0 < h i) (hs : ∀ p ∈ S, ∑ i, p i = 1) :
    IsGreatest (ratio h ℓ '' S) (best h ℓ S) := by
  have hc : ContinuousOn (ratio h ℓ) S := by
    unfold ratio
    apply ContinuousOn.div
    · exact (show Continuous (fun p => (linearValue ℓ p)^2) by unfold linearValue; fun_prop).continuousOn
    · exact (show Continuous (energy h) by unfold energy; fun_prop).continuousOn
    · exact fun p hp => (energy_pos hh (hs p hp)).ne'
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne hc
  have hg : IsGreatest (ratio h ℓ '' S) (ratio h ℓ p) :=
    ⟨⟨p, hp, rfl⟩, fun _ ⟨y, hy, heq⟩ => heq ▸ hmax hy⟩
  rwa [best, hg.csSup_eq]

/-- Bracketing the actual two maxima using one-sided rounding into a finite
grid. All the extrema here are defined on the indicated arrays. -/
theorem best_bracket [Nonempty ι] {S G : Set (ι → ℝ)} {h ℓ : ι → ℝ} {ρ : ℝ}
    (hK : IsCompact S) (hne : S.Nonempty) (hG : G.Finite) (hsub : G ⊆ S)
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hp : ∀ p ∈ S, ∀ i, 0 ≤ p i) (hs : ∀ p ∈ S, ∑ i, p i = 1) (hρ : 1 ≤ ρ)
    (hround : ∀ p ∈ S, ∃ q ∈ G, ∀ i, p i ≤ ρ * q i) :
    best h ℓ G ≤ best h ℓ S ∧
      best h ℓ S ≤ (1 + (errorCoefficient h : ℝ) * (ρ - 1))^2 * best h ℓ G := by
  have hC := best_isGreatest (ℓ := ℓ) hK hne hh hs
  obtain ⟨p, pS, hpC⟩ := hC.1
  obtain ⟨q, qG, hdom⟩ := hround p pS
  have hB := best_isGreatest (ℓ := ℓ) hG.isCompact ⟨q, qG⟩ hh (fun y hy => hs y (hsub hy))
  constructor
  · obtain ⟨b, bG, hb⟩ := hB.1
    exact hC.2 ⟨b, hsub bG, hb⟩
  · rw [← hpC]
    exact (ratio_le_of_dominated hh hℓ (hp p pS) (hs p pS) (hs q (hsub qG)) hρ hdom).trans
      (mul_le_mul_of_nonneg_left (hB.2 ⟨q, qG, rfl⟩) (sq_nonneg _))

/-- The factor tends to one and both ends of a multiplicative bracket converge
to the sharp value. No monotonicity of the grids is required. -/
theorem tendsto_of_bracket {B ρ : ℕ → ℝ} {C H : ℝ} (hH : 0 ≤ H)
    (hρ : ∀ m, 1 ≤ ρ m) (hlim : Tendsto ρ atTop (𝓝 1))
    (hbound : ∀ m, B m ≤ C ∧ C ≤ (1 + H * (ρ m - 1))^2 * B m) :
    Tendsto B atTop (𝓝 C) ∧ Tendsto (fun m => (1 + H * (ρ m - 1))^2 * B m) atTop (𝓝 C) := by
  let f := fun m => (1 + H * (ρ m - 1))^2
  have hf : Tendsto f atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hl := (hc.add ((tendsto_const_nhds (x := H)).mul (hlim.sub hc))).pow 2
    simpa [f] using hl
  have hpos (m) : 0 < f m := by
    have hd := sub_nonneg.mpr (hρ m)
    dsimp [f]
    positivity
  have hC : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
  have hlo : Tendsto (fun m => C / f m) atTop (𝓝 C) := by
    change Tendsto ((fun _ : ℕ => C) / f) atTop (𝓝 C)
    simpa using hC.div hf one_ne_zero
  have hB := tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hC
    (fun m => (div_le_iff₀ (hpos m)).mpr (by simpa only [mul_comm] using (hbound m).2))
    (fun m => (hbound m).1)
  exact ⟨hB, by simpa [f] using hf.mul hB⟩

/-- Mesh $1/(m+1)$; the index starts at zero in order to avoid a zero denominator. -/
noncomputable def meshInflation (n d m : ℕ) : ℝ :=
  (1 + (2 * (d : ℝ) * (n : ℝ)) / ((m : ℝ) + 1))^d

theorem meshInflation_ge_one (n d m : ℕ) : 1 ≤ meshInflation n d m := by
  apply one_le_pow₀
  have : 0 ≤ (2 * (d : ℝ) * (n : ℝ)) / ((m : ℝ) + 1) := by positivity
  linarith

theorem tendsto_meshInflation (n d : ℕ) : Tendsto (meshInflation n d) atTop (𝓝 1) := by
  change Tendsto (fun m : ℕ => (1 + (2 * (d : ℝ) * (n : ℝ)) / ((m : ℝ) + 1))^d)
    atTop (𝓝 1)
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (2 * (d : ℝ) * (n : ℝ))).comp
    (tendsto_add_atTop_nat 1)
  simpa [meshInflation, Function.comp_def] using (hc.add hl).pow d

/-- The full grid convergence theorem, for any compact normalized locus and any
finite grids satisfying the coordinatewise outer-rounding estimate. -/
theorem tendsto_grid_bounds [Nonempty ι] {S : Set (ι → ℝ)} {G : ℕ → Set (ι → ℝ)}
    {h ℓ : ι → ℝ} (n d : ℕ) (hK : IsCompact S) (hne : S.Nonempty)
    (hG : ∀ m, (G m).Finite) (hsub : ∀ m, G m ⊆ S)
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hp : ∀ p ∈ S, ∀ i, 0 ≤ p i) (hs : ∀ p ∈ S, ∑ i, p i = 1)
    (hround : ∀ m, ∀ p ∈ S, ∃ q ∈ G m, ∀ i, p i ≤ meshInflation n d m * q i) :
    Tendsto (fun m => best h ℓ (G m)) atTop (𝓝 (best h ℓ S)) ∧
    Tendsto (fun m => (1 + (errorCoefficient h : ℝ) * (meshInflation n d m - 1))^2 *
      best h ℓ (G m)) atTop (𝓝 (best h ℓ S)) := by
  apply tendsto_of_bracket (Nat.cast_nonneg _) (meshInflation_ge_one n d) (tendsto_meshInflation n d)
  intro m
  exact best_bracket hK hne (hG m) (hsub m) hh hℓ hp hs (meshInflation_ge_one n d m) (hround m)

end Diagonal.GridBounds
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/grid_bounds.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/grid_coordinates.lean -/
section


@[expose] public section

/-! # The multiplicities in the mesh comparison

Grid dominance controls ordinary coefficients. The numerator and diagonal energy
both transform exactly, including on faces where entries vanish.
-/

open Set VolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def fromOrdinary {n d : ℕ} (p : Coefficients n d) : Coefficients n d :=
  fun i => p i / (multiplicity i : ℝ)

theorem ordinary_fromOrdinary {n d : ℕ} (p : Coefficients n d) :
    ordinary (fromOrdinary p) = p := by
  funext i
  have hm : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
  unfold ordinary fromOrdinary
  field_simp

def meshWeight {n d : ℕ} (w : Coefficients n d) : Coefficients n d :=
  fun i => w i / (multiplicity i : ℝ)^2

def meshNumerator {n d : ℕ} (J : Finset (MultiIndex n d)) : Coefficients n d :=
  fun i => if i ∈ J then (multiplicity i : ℝ)⁻¹ else 0

theorem meshWeight_pos {n d : ℕ} {w : Coefficients n d} (hw : ∀ i, 0 < w i)
    (i : MultiIndex n d) : 0 < meshWeight w i := by
  have hm : (0 : ℝ) < multiplicity i := by exact_mod_cast multiplicity_pos i
  exact div_pos (hw i) (sq_pos_of_pos hm)

theorem meshNumerator_nonneg {n d : ℕ} (J : Finset (MultiIndex n d)) (i) :
    0 ≤ meshNumerator J i := by
  unfold meshNumerator
  split_ifs <;> positivity

theorem ratio_ordinary {n d : ℕ} (J : Finset (MultiIndex n d)) (w v : Coefficients n d) :
    GridBounds.ratio (meshWeight w) (meshNumerator J) (ordinary v) = ratio J w v := by
  classical
  have hnum : GridBounds.linearValue (meshNumerator J) (ordinary v) = ∑ i ∈ J, v i := by
    calc
      _ = ∑ i, if i ∈ J then v i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have hm : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
        by_cases hi : i ∈ J <;> simp [meshNumerator, ordinary, hi, ← mul_assoc, hm]
      _ = _ := by simp
  have hen : Separation.energy (meshWeight w) (ordinary v) = Separation.energy w v := by
    apply Finset.sum_congr rfl
    intro i _
    have hm : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
    unfold meshWeight ordinary
    field_simp
  rw [GridBounds.ratio, hnum, hen, ratio]

theorem ordinaryRayRatio_smul {ι : Type*} [Fintype ι] (h ℓ p : ι → ℝ)
    {a : ℝ} (ha : a ≠ 0) : GridBounds.ratio h ℓ (a • p) = GridBounds.ratio h ℓ p := by
  have hlin : GridBounds.linearValue ℓ (a • p) = a * GridBounds.linearValue ℓ p := by
    unfold GridBounds.linearValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ℓ i * (a * p i) = _
    ring
  simp only [GridBounds.ratio, hlin, energy_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ha)

end Diagonal.Geometry
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/grid_coordinates.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/monotonicity.lean -/
section


@[expose] public section

/-! # Coordinatewise monotonicity of every ordinary coefficient

The polynomial identity below sums over ordered words. Taking a coefficient
retains a finite sum of mixed volumes with the indicated multiplicities.
Thus pointwise inclusion of the bodies increases every coefficient separately.
-/

open Set VolumePolynomials MeasureTheory MvPolynomial
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def wordExponent {n d : ℕ} (p : Fin d → Fin n) : Fin n →₀ ℕ :=
  ∑ j, Finsupp.single (p j) 1

theorem wordPolynomial_identity {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (hc : Realizes K c) :
    coefficientPolynomial c =
      ∑ p : Fin d → Fin n, MvPolynomial.monomial (wordExponent p)
        (mixedVolume volume (fun j => K (p j))) := by
  classical
  apply MvPolynomial.funext_set (fun _ => Set.Ici (0 : ℝ)) (fun _ => Set.Ici_infinite 0)
  intro t ht
  have ht' : ∀ i, 0 ≤ t i := fun i => ht i (Set.mem_univ _)
  have he := mixedVolume_weighted_sum_expansion volume (d := d) K t ht'
  rw [mixedVolume_diagonal volume (by simp [Space])] at he
  rw [← evaluate_eq_polynomial_eval, hc t ht']
  change volume.real (↑(∑ i, t i • K i) : Set (Space d)) = _
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [wordExponent, MvPolynomial.monomial_sum_index]
  change _ = MvPolynomial.eval t (C _ * ∏ j, X (p j))
  simp [mul_comm]

theorem ordinary_coefficients_mono {n d : ℕ} (hd : 0 < d) {K P : Fin n → Body d}
    {c e : Coefficients n d} (hc : Realizes K c) (he : Realizes P e)
    (hKP : ∀ i, K i ≤ P i) (α : MultiIndex n d) : c α ≤ e α := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [← coefficientPolynomial_coeff c α, ← coefficientPolynomial_coeff e α,
    wordPolynomial_identity hc, wordPolynomial_identity he]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · exact mixedVolume_mono_all volume (by simp [Space]) _ _ (fun j => hKP (p j))
  · exact le_rfl

end Diagonal.Geometry
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/monotonicity.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/normalize.lean -/
section


@[expose] public section

/-!
# A common affine position for outer lattice approximation

The maximal-volume simplex of the total Minkowski sum provides both the
bounding box for the individual summands and the inscribed coordinate cube
for their sum. Each original coefficient acquires the same positive factor.
-/

open Set MeasureTheory VolumePolynomials
open scoped BigOperators Pointwise

namespace Diagonal.Geometry

/-- Small bodies and degenerate summands are allowed. Only the total body
is required to have positive ambient volume. -/
theorem exists_lattice_normalization {n d : ℕ} (hd : 0 < d)
    {K : Fin n → Body d} {c : Coefficients n d} (hc : Realizes K c)
    (hvol : 0 < bodyVolume (∑ i, K i)) :
    ∃ (L : Fin n → Body d) (r : ℝ), 0 < r ∧ Realizes L (r • c) ∧
      (∀ i, (L i : Set (Space d)) ⊆ Icc 0 (fun _ => 2)) ∧
      ∃ a : Space d, ∀ x ∈ Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹),
        a + x ∈ ∑ i, L i := by
  classical
  let S : Body d := ∑ i, K i
  have hS : 0 < volume (S : Set (Space d)) :=
    (ENNReal.toReal_pos_iff.mp hvol).1
  have hspan : affineSpan ℝ (S : Set (Space d)) = ⊤ :=
    (S.convex.addHaar_pos_iff_affineSpan_eq_top (μ := volume)).mp hS
  obtain ⟨b, hb, hcoord⟩ := S.isCompact.exists_affineBasis_abs_coord_le_one
    (ι := Fin (d + 1)) hspan (by simp)
  let T := droppedCoordinateEquiv b
  let f : Space d →L[ℝ] Space d := T.linear.toContinuousLinearEquiv.toContinuousLinearMap
  have hfdet : LinearMap.det f.toLinearMap ≠ 0 := by
    change LinearMap.det T.linear.toLinearMap ≠ 0
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hf (u : Space d) : f u = T (u + b 0) := by
    change T.linear u = T (u + b 0)
    have H := T.map_vadd (b 0) u
    simpa only [vadd_eq_add, T, droppedCoordinateEquiv_zero_vertex, add_zero] using H.symm
  obtain ⟨p, hp, hsum⟩ := (mem_sum_body K (b 0)).mp (hb 0)
  let P (i : Fin n) : Body d := translateBody (-p i) (K i)
  let M (i : Fin n) : Body d := mapBody f (P i)
  let L (i : Fin n) : Body d := translateBody 1 (M i)
  have hP : ∑ i, P i = translateBody (-(b 0)) S := by
    simpa only [weightedSum_one, one_smul, Finset.sum_neg_distrib, hsum, P, S] using
      weightedSum_translate K (fun i => -p i) (fun _ => 1)
  have hM : (↑(∑ i, M i : Body d) : Set (Space d)) = T '' (S : Set (Space d)) := by
    have hmap : ∑ i, M i = mapBody f (∑ i, P i) :=
      (map_sum (mapBodyHom f) P Finset.univ).symm
    rw [hmap, hP, mapBody_translate, affine_image_eq_translate_linear_image]
    have hbase : f (-b 0) = T 0 := by simpa using hf (-b 0)
    rw [hbase]
  have hM0 (i : Fin n) : (0 : Space d) ∈ M i :=
    ⟨0, zero_mem_translateBody_neg (hp i), map_zero f⟩
  have hbox (i : Fin n) (x : Space d) (hx : x ∈ M i) (j : Fin d) : |x j| ≤ 1 := by
    have hx' : x ∈ (↑(∑ i, M i : Body d) : Set (Space d)) :=
      body_le_sum_of_zero_mem M hM0 i hx
    rw [hM] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    exact hcoord y hy j.succ
  refine ⟨L, |LinearMap.det f.toLinearMap|, abs_pos.mpr hfdet,
    ((hc.translate fun i => -p i).map f).translate (fun _ => 1), ?_, ?_⟩
  · intro i x hx
    have hx' := (mem_translateBody (1 : Space d) (M i) x).mp hx
    have hbounds (j : Fin d) : -(1 : ℝ) ≤ x j - 1 ∧ x j - 1 ≤ 1 :=
      abs_le.mp (hbox i (x - 1) hx' j)
    exact ⟨fun j => by have H := (hbounds j).1; change 0 ≤ x j; linarith,
      fun j => by have H := (hbounds j).2; change x j ≤ 2; linarith⟩
  · let a : Space d := ∑ _ : Fin n, (1 : Space d)
    refine ⟨a, ?_⟩
    have hL : ∑ i, L i = translateBody a (∑ i, M i) := by
      simpa only [weightedSum_one, one_smul, L, a] using
        weightedSum_translate M (fun _ => (1 : Space d)) (fun _ => 1)
    intro x hx
    have hx' : x ∈ (↑(∑ i, M i : Body d) : Set (Space d)) := by
      rw [hM]
      exact smallCube_subset_coordinate_image hd S b hb hx
    rw [hL, mem_translateBody, add_sub_cancel_left]
    exact hx'

end Diagonal.Geometry
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/normalize.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/outer_grid.lean -/
section


@[expose] public section

/-!
# Outer approximation by a bounded lattice

Floor and ceiling in each coordinate place a point of the body in the convex
hull of lattice corners, including when some of the coordinates lie on the
boundary of the box. Taking the hull of all such nearby grid points gives the
simultaneous outer approximation.
-/

open Set
open scoped Pointwise BigOperators

namespace Diagonal.Geometry

/-- Executable rational grid, including all boundary vertices. -/
def rationalGridPoints (d m : ℕ) : Finset (Fin d → ℚ) :=
  Finset.univ.image (fun a : Fin d → Fin (2*m+1) => fun i => (a i : ℚ) / m)

/-- The finite list of admissible choices of a vertex set for one lattice polytope. -/
def rationalVertexChoices (d m : ℕ) : Finset (Finset (Fin d → ℚ)) :=
  (rationalGridPoints d m).powerset.erase ∅

theorem mem_rationalVertexChoices {d m : ℕ} (V : Finset (Fin d → ℚ)) :
    V ∈ rationalVertexChoices d m ↔ V.Nonempty ∧ V ⊆ rationalGridPoints d m := by
  simp [rationalVertexChoices, Finset.nonempty_iff_ne_empty]

noncomputable section

/-- All lattice vertices in the closed box `[0,2]^d` at mesh `1/m`. -/
def gridPoints (d m : ℕ) : Finset (Fin d → ℝ) := by
  classical
  exact Finset.univ.image (fun a : Fin d → Fin (2*m+1) => fun i => (a i : ℝ) / m)

/-- Real space and the rational enumeration have exactly the same grid vertices. -/
theorem mem_gridPoints_iff {d m : ℕ} (x : Fin d → ℝ) :
    x ∈ gridPoints d m ↔ ∃ q ∈ rationalGridPoints d m, (fun i => (q i : ℝ)) = x := by
  classical
  constructor
  · intro hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨fun i => (a i : ℚ) / m, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ?_⟩
    funext i
    simp
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
    funext i
    simp

/-- Every nonempty vertex set used by the outer rounding is the real image
of a nonempty member of the executable rational enumeration. -/
theorem exists_rational_vertex_choice {d m : ℕ} {V : Finset (Fin d → ℝ)}
    (hne : V.Nonempty) (hV : V ⊆ gridPoints d m) :
    ∃ U ∈ rationalVertexChoices d m, U.image (fun q i => (q i : ℝ)) = V := by
  classical
  let U := (rationalGridPoints d m).filter (fun q => (fun i => (q i : ℝ)) ∈ V)
  have heq : U.image (fun q i => (q i : ℝ)) = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hq).2
    · intro hx
      obtain ⟨q, hq, hqx⟩ := (mem_gridPoints_iff x).mp (hV hx)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqx ▸ hx⟩, hqx⟩
  have hU : U.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨q, hq, _⟩ := Finset.mem_image.mp (heq ▸ hx)
    exact ⟨q, hq⟩
  exact ⟨U, (mem_rationalVertexChoices U).mpr ⟨hU, Finset.filter_subset _ _⟩, heq⟩

/-- The closed box of sup-norm radius `1/m`. -/
def gridErrorBox (d m : ℕ) : Set (Fin d → ℝ) :=
  Icc (fun _ => -1 / (m : ℝ)) (fun _ => 1 / (m : ℝ))

private theorem exists_coordinate_bracket {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Icc 0 2) :
    ∃ a b : Fin (2*m+1),
        (a : ℝ) / m ≤ x ∧ x ≤ (b : ℝ) / m ∧
        x - 1 / m ≤ (a : ℝ) / m ∧ (b : ℝ) / m ≤ x + 1 / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hnon : 0 ≤ x * m := mul_nonneg hx.1 hp.le
  have hbound : x * m ≤ (↑(2*m) : ℝ) := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hx.2 hp.le)
  have hlo : ⌊x * m⌋₊ ≤ 2*m := Nat.floor_le_of_le hbound
  have hhi : ⌈x * m⌉₊ ≤ 2*m := Nat.ceil_le.mpr hbound
  refine ⟨⟨_, Nat.lt_succ_of_le hlo⟩, ⟨_, Nat.lt_succ_of_le hhi⟩, ?_⟩
  change (⌊x * m⌋₊ : ℝ) / m ≤ x ∧ x ≤ (⌈x * m⌉₊ : ℝ) / m ∧
    x - 1 / m ≤ (⌊x * m⌋₊ : ℝ) / m ∧ (⌈x * m⌉₊ : ℝ) / m ≤ x + 1 / m
  have hf := Nat.floor_le hnon
  have hc := Nat.le_ceil (x * m)
  have hcf : (⌈x * m⌉₊ : ℝ) ≤ (⌊x * m⌋₊ : ℝ) + 1 := by
    exact_mod_cast Nat.ceil_le_floor_add_one (x * m)
  constructor
  · exact (div_le_iff₀ hp).mpr hf
  constructor
  · exact (le_div_iff₀ hp).mpr hc
  constructor
  · apply (le_div_iff₀ hp).mpr
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [Nat.lt_floor_add_one (x * m)]
  · apply (div_le_iff₀ hp).mpr
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith

private theorem exists_grid_corners {d m : ℕ} (hm : 0 < m) {x : Fin d → ℝ}
    (hx : x ∈ Icc 0 2) :
    ∃ S : Set (Fin d → ℝ), x ∈ convexHull ℝ S ∧
      ∀ y ∈ S, y ∈ gridPoints d m ∧ y - x ∈ gridErrorBox d m := by
  classical
  choose a b hlo hhi hfarlo hfarhi using fun i : Fin d =>
    exists_coordinate_bracket hm (x := x i) ⟨hx.1 i, hx.2 i⟩
  let corners (i : Fin d) : Set ℝ := {(a i : ℝ) / m, (b i : ℝ) / m}
  refine ⟨Set.univ.pi corners, mem_convexHull_pi ?_, ?_⟩
  · intro i _
    change x i ∈ convexHull ℝ {(a i : ℝ) / m, (b i : ℝ) / m}
    rw [convexHull_pair, segment_eq_Icc ((hlo i).trans (hhi i))]
    exact ⟨hlo i, hhi i⟩
  · intro y hy
    have hc (i : Fin d) : y i = (a i : ℝ) / m ∨ y i = (b i : ℝ) / m := by
      exact hy i (Set.mem_univ _)
    have hgrid : y ∈ gridPoints d m := by
      let g : Fin d → Fin (2*m+1) := fun i => if y i = (a i : ℝ) / m then a i else b i
      apply Finset.mem_image.mpr
      refine ⟨g, Finset.mem_univ _, ?_⟩
      funext i
      dsimp [g]
      split_ifs with he
      · exact he.symm
      · exact ((hc i).resolve_left he).symm
    refine ⟨hgrid, ?_, ?_⟩
    · intro i
      change -1 / (m : ℝ) ≤ y i - x i
      rw [neg_div]
      rcases hc i with he | he <;> rw [he] <;> linarith [hfarlo i, hhi i, hfarhi i,
        (show 0 ≤ (1 : ℝ) / m by positivity)]
    · intro i
      change y i - x i ≤ 1 / (m : ℝ)
      rcases hc i with he | he <;> rw [he] <;> linarith [hfarlo i, hlo i, hfarhi i]

/-- Every convex body in the box has an outer finite grid hull, within one
mesh in every coordinate. -/
theorem exists_outer_grid_hull {d m : ℕ} (hm : 0 < m) (K : ConvexBody (Fin d → ℝ))
    (hK : (K : Set (Fin d → ℝ)) ⊆ Icc 0 2) :
    ∃ V : Finset (Fin d → ℝ), V.Nonempty ∧ V ⊆ gridPoints d m ∧
      (K : Set (Fin d → ℝ)) ⊆ convexHull ℝ (V : Set (Fin d → ℝ)) ∧
      convexHull ℝ (V : Set (Fin d → ℝ)) ⊆ (K : Set (Fin d → ℝ)) + gridErrorBox d m := by
  classical
  let V := (gridPoints d m).filter (fun y => ∃ x ∈ K, y - x ∈ gridErrorBox d m)
  have hinner : (K : Set (Fin d → ℝ)) ⊆ convexHull ℝ (V : Set (Fin d → ℝ)) := by
    intro x hx
    obtain ⟨S, hxS, hS⟩ := exists_grid_corners hm (hK hx)
    apply convexHull_mono ?_ hxS
    intro y hy
    exact Finset.mem_filter.mpr ⟨(hS y hy).1, x, hx, (hS y hy).2⟩
  refine ⟨V, Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (K.nonempty.mono hinner)),
    Finset.filter_subset _ _, hinner, ?_⟩
  apply convexHull_min _ (K.convex.add (convex_Icc _ _))
  intro y hy
  obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp (show y ∈ V from hy)).2
  exact ⟨x, hx, y-x, he, add_sub_cancel _ _⟩

/-- A bundled polytope version of the same sandwich. -/
theorem exists_outer_grid_body {d m : ℕ} (hm : 0 < m) (K : ConvexBody (Fin d → ℝ))
    (hK : (K : Set (Fin d → ℝ)) ⊆ Icc 0 2) :
    ∃ (V : Finset (Fin d → ℝ)) (P : ConvexBody (Fin d → ℝ)), V.Nonempty ∧
      V ⊆ gridPoints d m ∧ (P : Set (Fin d → ℝ)) = convexHull ℝ (V : Set (Fin d → ℝ)) ∧
      K ≤ P ∧ (P : Set (Fin d → ℝ)) ⊆ (K : Set (Fin d → ℝ)) + gridErrorBox d m := by
  obtain ⟨V, hV, hgrid, hinner, houter⟩ := exists_outer_grid_hull hm K hK
  let P : ConvexBody (Fin d → ℝ) :=
    ⟨convexHull ℝ (V : Set (Fin d → ℝ)), convex_convexHull _ _,
      V.finite_toSet.isCompact_convexHull ℝ, (Finset.coe_nonempty.mpr hV).convexHull⟩
  exact ⟨V, P, hV, hgrid, rfl, hinner, houter⟩

/-- A common inner cube absorbs the sum of all rounding errors.  The translation
is determined by the center of the inner cube; the sharp dilation bound here
retains the mesh, dimension, and number of summands explicitly. -/
theorem outer_sum_dilation {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (L P : Fin n → Set (Fin d → ℝ)) (hconv : Convex ℝ (∑ i, L i))
    (hcube : ∃ a : Fin d → ℝ, ∀ x ∈ Icc (0 : Fin d → ℝ) (fun _ => (d : ℝ)⁻¹),
        a + x ∈ ∑ i, L i)
    (hP : ∀ i, P i ⊆ L i + gridErrorBox d m) :
    ∃ t : Fin d → ℝ, ∀ x ∈ ∑ i, P i,
      x - t ∈ (1 + 2 * (d : ℝ) * n / m) • (∑ i, L i) := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨a, ha⟩ := hcube
  let r := 2 * (d : ℝ) * n / m
  let b := (2 * (d : ℝ))⁻¹
  let c : Fin d → ℝ := a + fun _ => b
  have hr : 0 < r := by dsimp [r]; positivity
  have hrb : b * r = (n : ℝ) / m := by
    dsimp [r, b]
    field_simp
  have hbb : b + b = (d : ℝ)⁻¹ := by
    dsimp [b]
    field_simp
    ring
  refine ⟨-(r • c), ?_⟩
  intro x hx
  obtain ⟨p, hp, hsum⟩ := (Set.mem_fintype_sum P x).mp hx
  choose v hv e he hve using fun i => hP i (hp i)
  let E : Fin d → ℝ := ∑ i, e i
  have hxsplit : (∑ i, v i) + E = x := by
    rw [← hsum]
    dsimp [E]
    simpa only [← Finset.sum_add_distrib] using Finset.sum_congr rfl (fun i _ => hve i)
  have hecoord (j : Fin d) : -(n : ℝ) / m ≤ E j ∧ E j ≤ (n : ℝ) / m := by
    change -(n : ℝ) / m ≤ (∑ i, e i) j ∧ (∑ i, e i) j ≤ (n : ℝ) / m
    rw [Finset.sum_apply]
    have hlow := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show -1 / (m : ℝ) ≤ e i j from (he i).1 j)
    have hhigh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show e i j ≤ 1 / (m : ℝ) from (he i).2 j)
    constructor
    · simpa [div_eq_mul_inv, mul_assoc] using hlow
    · simpa [div_eq_mul_inv, mul_assoc] using hhigh
  let u := c + r⁻¹ • E
  have hu : u ∈ ∑ i, L i := by
    have hu_eq : u = a + fun j => b + E j / r := by
      funext j
      simp only [u, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hu_eq]
    apply ha
    constructor
    · intro j
      change 0 ≤ b + E j / r
      have h := (le_div_iff₀ hr).2 (show -b * r ≤ E j by
        rw [neg_mul, hrb, ← neg_div]
        exact (hecoord j).1)
      linarith
    · intro j
      change b + E j / r ≤ (d : ℝ)⁻¹
      have h := (div_le_iff₀ hr).2 (show E j ≤ b * r by rw [hrb]; exact (hecoord j).2)
      linarith
  have hvs : ∑ i, v i ∈ ∑ i, L i := (Set.mem_fintype_sum L _).mpr ⟨v, hv, rfl⟩
  have hmem : (∑ i, v i) + r • u ∈ (1+r) • (∑ i, L i) := by
    rw [hconv.add_smul (by norm_num : (0 : ℝ) ≤ 1) hr.le, one_smul]
    exact ⟨_, hvs, _, ⟨u, hu, rfl⟩, rfl⟩
  have hru : r • u = r • c + E := by
    simp only [u, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  change x - -(r • c) ∈ (1+r) • (∑ i, L i)
  convert hmem using 1
  rw [hru, ← hxsplit]
  abel

end

end Diagonal.Geometry
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/outer_grid.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/volume_bound.lean -/
section


@[expose] public section

/-! # The volume distortion of an outer lattice approximation -/

open Set VolumePolynomials
open scoped BigOperators Pointwise

namespace Diagonal.Geometry

/-- Rounding all summands outwards increases their total volume by at most
this explicit factor, in coordinates containing the specified inner cube. -/
theorem outer_tuple_volume_le {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (L P : Fin n → Body d)
    (hcube : ∃ a : Space d, ∀ x ∈ Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹),
      a + x ∈ ∑ i, L i)
    (hP : ∀ i, (P i : Set (Space d)) ⊆ (L i : Set (Space d)) + gridErrorBox d m) :
    bodyVolume (∑ i, P i) ≤ (1 + 2 * (d : ℝ) * n / m)^d * bodyVolume (∑ i, L i) := by
  let S := ∑ i, L i
  have hL : (S : Set (Space d)) = ∑ i, (L i : Set (Space d)) := coe_sum_body _ L
  have hcube' : ∃ a : Space d, ∀ x ∈ Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹),
      a + x ∈ ∑ i, (L i : Set (Space d)) := by
    rw [← hL]
    exact hcube
  obtain ⟨t, h⟩ := outer_sum_dilation hn hd hm (fun i => (L i : Set (Space d)))
    (fun i => (P i : Set (Space d))) (hL ▸ S.convex) hcube' hP
  let s := 1 + 2 * (d : ℝ) * n / m
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hbound : (∑ i, P i) ≤ translateBody t (s • S) := by
    intro x hx
    apply (mem_translateBody _ _ _).mpr
    have hx' : x ∈ ∑ i, (P i : Set (Space d)) := by
      rw [← coe_sum_body]
      exact hx
    change x-t ∈ s • (S : Set (Space d))
    rw [hL]
    exact h x hx'
  exact (bodyVolume_mono hbound).trans_eq (by rw [bodyVolume_translate, bodyVolume_smul S hs])

end Diagonal.Geometry
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/volume_bound.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/domination.lean -/
section


@[expose] public section

/-! # A single outer grid tuple dominates every normalized ordinary coefficient -/

open Set VolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def IsGridTuple {n d : ℕ} (m : ℕ) (P : Fin n → Body d) : Prop :=
  ∀ i, ∃ V : Finset (Space d), V.Nonempty ∧ V ⊆ gridPoints d m ∧
    (P i : Set (Space d)) = convexHull ℝ (V : Set (Space d))

def meshRho (n d m : ℕ) : ℝ := (1 + 2 * (d : ℝ) * n / m)^d

theorem one_le_meshRho (n d m : ℕ) : 1 ≤ meshRho n d m := by
  apply one_le_pow₀
  exact le_add_of_nonneg_right (by positivity)

theorem exists_dominating_grid {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    {c : Coefficients n d} (hc : c ∈ VolumeLocus n d) (hc1 : ∑ α, c α = 1) :
    ∃ (P : Fin n → Body d) (e : Coefficients n d), IsGridTuple m P ∧
      Realizes P e ∧ 0 < ∑ α, e α ∧
      ∀ α, c α ≤ meshRho n d m * (e α / ∑ β, e β) := by
  classical
  obtain ⟨K, hK⟩ := hc
  have hvol : 0 < bodyVolume (∑ i, K i) := by rw [← hK.sum_coefficients, hc1]; norm_num
  obtain ⟨L, r, hr, hL, hbox, hcube⟩ := exists_lattice_normalization hd hK hvol
  choose V P hV using fun i => exists_outer_grid_body hm (L i) (hbox i)
  have hgrid : IsGridTuple m P := fun i =>
    ⟨V i, (hV i).1, (hV i).2.1, (hV i).2.2.1⟩
  have hLP : ∀ i, L i ≤ P i := fun i => (hV i).2.2.2.1
  obtain ⟨e, he⟩ := exists_volume_polynomial P
  have hlvol : bodyVolume (∑ i, L i) = r := by
    rw [← hL.sum_coefficients]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hc1, mul_one]
  have hsle : (∑ α, e α) ≤ meshRho n d m * r := by
    rw [he.sum_coefficients, ← hlvol]
    exact outer_tuple_volume_le hn hd hm L P hcube (fun i => (hV i).2.2.2.2)
  have hspos : 0 < ∑ α, e α := by
    rw [he.sum_coefficients]
    exact hr.trans_le (hlvol ▸ bodyVolume_mono (sum_body_mono hLP))
  refine ⟨P, e, hgrid, he, hspos, fun α => ?_⟩
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hspos).mpr
  calc
    c α * (∑ β, e β) ≤ c α * (meshRho n d m * r) :=
      mul_le_mul_of_nonneg_left hsle (hK.coefficients_nonnegative α)
    _ = meshRho n d m * (r * c α) := by ring
    _ ≤ meshRho n d m * e α :=
      mul_le_mul_of_nonneg_left (ordinary_coefficients_mono hd hL he hLP α)
        (zero_le_one.trans (one_le_meshRho n d m))

end Diagonal.Geometry
end -- closes the original EOF section from source line 15
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/domination.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/grid_section.lean -/
section


@[expose] public section

/-! # The finite geometric grid maxima and their explicit error bounds -/

open Set Filter VolumePolynomials
open scoped BigOperators Topology

noncomputable section

namespace Diagonal.Geometry

/-- Ordinary monomial coefficients, normalized by the total Minkowski volume. -/
def ordinarySlice (n d : ℕ) : Set (Coefficients n d) :=
  {c | c ∈ VolumeLocus n d ∧ ∑ α, c α = 1}

/-- Normalized nonzero arrays of all tuples of grid polytopes at this mesh. -/
def ordinaryGridSlice (n d m : ℕ) : Set (Coefficients n d) :=
  {q | ∃ (P : Fin n → Body d) (e : Coefficients n d),
    IsGridTuple m P ∧ Realizes P e ∧ 0 < ∑ α, e α ∧ q = (∑ α, e α)⁻¹ • e}

theorem ordinaryGridSlice_subset (n d m : ℕ) (hd : 0 < d) :
    ordinaryGridSlice n d m ⊆ ordinarySlice n d := by
  rintro _ ⟨P, e, _, he, hpos, rfl⟩
  refine ⟨smul_mem_volumeLocus hd ⟨P, he⟩ (inv_nonneg.mpr hpos.le), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']

theorem isCompact_ordinarySlice (n d : ℕ) (hd : 0 < d) :
    IsCompact (ordinarySlice n d) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : Coefficients n d) 1) isCompact_Icc
  · exact (isClosed_volumeLocus n d hd).inter
      (isClosed_eq (continuous_coefficientSum n d) continuous_const)
  · intro c hc
    have hpos := volumeLocus_coefficients_nonnegative hc.1
    refine ⟨hpos, fun α => ?_⟩
    change c α ≤ 1
    rw [← hc.2]
    exact Finset.single_le_sum (f := c) (fun i _ => hpos i) (Finset.mem_univ _)

theorem ordinarySlice_nonempty (n d : ℕ) (hn : 0 < n) :
    (ordinarySlice n d).Nonempty := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let K : Fin n → Body d := fun j => if i = j then unitCube d else 0
  obtain ⟨c, hc⟩ := exists_volume_polynomial K
  refine ⟨c, ⟨K, hc⟩, ?_⟩
  rw [hc.sum_coefficients]
  simp [K]

/-- Every vertex-choice tuple determines its bodies by their hulls and their
coefficients by uniqueness of the realizing polynomial. -/
theorem finite_ordinaryGridSlice (n d m : ℕ) : (ordinaryGridSlice n d m).Finite := by
  classical
  let A := ↥(gridPoints d m).powerset
  let bodyOf (U : A) : Body d :=
    if h : U.val.Nonempty then
      ⟨convexHull ℝ (U.val : Set (Space d)), convex_convexHull _ _,
        U.val.finite_toSet.isCompact_convexHull ℝ, (Finset.coe_nonempty.mpr h).convexHull⟩
    else 0
  let coeff (U : Fin n → A) := Classical.epsilon (Realizes (fun i => bodyOf (U i)))
  let array (U : Fin n → A) : Coefficients n d := (∑ α, coeff U α)⁻¹ • coeff U
  apply (Set.finite_range array).subset
  rintro _ ⟨P, e, hg, he, _, rfl⟩
  choose V hV hsub hHull using hg
  let U : Fin n → A := fun i => ⟨V i, Finset.mem_powerset.mpr (hsub i)⟩
  have heq : (fun i => bodyOf (U i)) = P := by
    funext i
    apply ConvexBody.ext
    simpa [bodyOf, U, hV i] using (hHull i).symm
  have hreal : Realizes P (coeff U) := by
    change Realizes P (Classical.epsilon (Realizes (fun i => bodyOf (U i))))
    rw [heq]
    exact Classical.epsilon_spec ⟨e, he⟩
  have hec := hreal.unique he
  exact ⟨U, by simp only [array, hec]⟩

theorem ordinary_grid_round {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    {p : Coefficients n d} (hp : p ∈ ordinarySlice n d) :
    ∃ q ∈ ordinaryGridSlice n d m, ∀ i, p i ≤ meshRho n d m * q i := by
  obtain ⟨P,e,hg,he,hs,h⟩ := exists_dominating_grid hn hd hm hp.1 hp.2
  refine ⟨(∑ α, e α)⁻¹ • e, ⟨P,e,hg,he,hs,rfl⟩, ?_⟩
  intro i
  simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using h i

theorem ordinary_grid_bracket {n d m : ℕ} [Nonempty (MultiIndex n d)]
    (hn : 0 < n) (hd : 0 < d) (hm : 0 < m) {h ℓ : Coefficients n d}
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i) :
    GridBounds.best h ℓ (ordinaryGridSlice n d m) ≤ GridBounds.best h ℓ (ordinarySlice n d) ∧
    GridBounds.best h ℓ (ordinarySlice n d) ≤
      (1 + (GridBounds.errorCoefficient h : ℝ) * (meshRho n d m - 1))^2 *
        GridBounds.best h ℓ (ordinaryGridSlice n d m) :=
  GridBounds.best_bracket (isCompact_ordinarySlice n d hd) (ordinarySlice_nonempty n d hn)
    (finite_ordinaryGridSlice n d m) (ordinaryGridSlice_subset n d m hd) hh hℓ
    (fun _ hp => volumeLocus_coefficients_nonnegative hp.1) (fun _ hp => hp.2)
    (one_le_meshRho n d m) (fun _ hp => ordinary_grid_round hn hd hm hp)

theorem ordinary_grid_limits {n d : ℕ} [Nonempty (MultiIndex n d)]
    (hn : 0 < n) (hd : 0 < d) {h ℓ : Coefficients n d}
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i) :
    Tendsto (fun m => GridBounds.best h ℓ (ordinaryGridSlice n d (m+1))) atTop
      (𝓝 (GridBounds.best h ℓ (ordinarySlice n d))) ∧
    Tendsto (fun m => (1 + (GridBounds.errorCoefficient h : ℝ) * (meshRho n d (m+1) - 1))^2 *
      GridBounds.best h ℓ (ordinaryGridSlice n d (m+1))) atTop
        (𝓝 (GridBounds.best h ℓ (ordinarySlice n d))) := by
  have hρ (m : ℕ) : meshRho n d (m+1) = GridBounds.meshInflation n d m := by
    simp [meshRho, GridBounds.meshInflation]
  apply GridBounds.tendsto_of_bracket (Nat.cast_nonneg _) (fun m => one_le_meshRho n d (m+1))
  · simpa only [hρ] using GridBounds.tendsto_meshInflation n d
  · intro m
    exact ordinary_grid_bracket hn hd (Nat.succ_pos m) hh hℓ

end Diagonal.Geometry
end -- closes the original EOF section from source line 13
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/grid_section.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/mesh.lean -/
section


@[expose] public section

/-! # The finite lattice error bound for the actual sharp constants

The grid comprises tuples of hulls of nonempty subsets of the lattice box.
Zero arrays are omitted on normalization. Both sides of the bracket converge
without nesting the grids.
-/

open Set Filter VolumePolynomials
open scoped BigOperators Topology

noncomputable section

namespace Diagonal.Geometry

theorem positive_labels_index_nonempty (n d : ℕ) (hn : 0 < n) :
    Nonempty (MultiIndex n d) := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let f : Fin n → Fin (d+1) := fun j => if i = j then ⟨d, Nat.lt_succ_self _⟩ else 0
  refine ⟨⟨f, ?_⟩⟩
  have he (j) : (f j : ℕ) = if i = j then d else 0 := by
    by_cases h : i = j <;> simp [f, h]
  simp [he]

theorem sharpConstant_eq_ordinaryBest {n d : ℕ} (hd : 0 < d)
    (J : Finset (MultiIndex n d)) (w : Coefficients n d) :
    sharpConstant n d J w =
      GridBounds.best (meshWeight w) (meshNumerator J) (ordinarySlice n d) := by
  unfold sharpConstant GridBounds.best
  congr 1
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    let c := ordinary v
    have hc : c ∈ VolumeLocus n d := hv.1
    have hc0 : c ≠ 0 := by
      intro h
      apply ne_zero_of_sum_one (mixedSlice_sum hv)
      funext i
      have hh := congrFun h i
      change (multiplicity i : ℝ) * v i = 0 at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (multiplicity_pos i).ne')
    have hs := sum_pos_of_nonzero (volumeLocus_coefficients_nonnegative hc) hc0
    refine ⟨(∑ i, c i)⁻¹ • c, ⟨smul_mem_volumeLocus hd hc (inv_nonneg.mpr hs.le), ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    · rw [ordinaryRayRatio_smul _ _ c (inv_ne_zero hs.ne')]
      exact ratio_ordinary J w v
  · rintro ⟨p, hp, rfl⟩
    let v := fromOrdinary p
    have hvp : ordinary v = p := ordinary_fromOrdinary p
    have hv : v ∈ mixedLocus n d := by
      change ordinary v ∈ VolumeLocus n d
      rw [hvp]
      exact hp.1
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, ordinary_zero] at hvp
      exact ne_zero_of_sum_one hp.2 hvp.symm
    have hs := sum_pos_of_nonzero (mixedLocus_nonneg hv) hv0
    refine ⟨_, normalized_mem_mixedSlice hd hv hs, ?_⟩
    rw [ratio_smul J w v (inv_ne_zero hs.ne'), ← ratio_ordinary, hvp]

/-- Maximum on the ordinary normalized arrays of nonzero grid tuples, with the
numerator and denominator of the raw mixed-volume test. -/
def gridConstant (n d m : ℕ) (J : Finset (MultiIndex n d)) (w : Coefficients n d) : ℝ :=
  GridBounds.best (meshWeight w) (meshNumerator J) (ordinaryGridSlice n d m)

def upperGridConstant {n d : ℕ} (hn : 0 < n) (m : ℕ) (J : Finset (MultiIndex n d))
    (w : Coefficients n d) : ℝ :=
  letI := positive_labels_index_nonempty n d hn
  (1 + (GridBounds.errorCoefficient (meshWeight w) : ℝ) * (meshRho n d m - 1))^2 *
    gridConstant n d m J w

theorem geometric_grid_bracket {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ i, 0 < w i) :
    gridConstant n d m J w ≤ sharpConstant n d J w ∧
      sharpConstant n d J w ≤ upperGridConstant hn m J w := by
  let _ := positive_labels_index_nonempty n d hn
  rw [sharpConstant_eq_ordinaryBest hd]
  exact ordinary_grid_bracket hn hd hm (meshWeight_pos hw) (meshNumerator_nonneg J)

theorem geometric_grid_limits {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (J : Finset (MultiIndex n d)) {w : Coefficients n d} (hw : ∀ i, 0 < w i) :
    Tendsto (fun m => gridConstant n d (m+1) J w) atTop (𝓝 (sharpConstant n d J w)) ∧
    Tendsto (fun m => upperGridConstant hn (m+1) J w) atTop (𝓝 (sharpConstant n d J w)) := by
  let _ := positive_labels_index_nonempty n d hn
  rw [sharpConstant_eq_ordinaryBest hd]
  simpa only [upperGridConstant, gridConstant, meshRho, GridBounds.meshInflation,
    Nat.cast_add, Nat.cast_one] using
    ordinary_grid_limits hn hd (meshWeight_pos hw) (meshNumerator_nonneg J)

/-- Every nonrealizable nonnegative array fails a positive-mesh upper test:
the finite-grid replacement of the sharp constant preserves completeness. -/
theorem realizes_iff_upper_grid_tests {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (v : Coefficients n d) :
    (∃ K : Fin n → Body d, Realizes K (ordinary v)) ↔ (∀ i, 0 ≤ v i) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ i, 0 < w i) →
        ∀ m : ℕ, (∑ i ∈ J, v i)^2 ≤ upperGridConstant hn (m+1) J (fun i => (w i : ℝ)) *
          Separation.energy (fun i => (w i : ℝ)) v := by
  rw [realizes_iff_sharp_diagonals hn hd]
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun J w hw m => ?_⟩
    have hw' (i) : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    have he : 0 ≤ Separation.energy (fun i => (w i : ℝ)) v :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw' i).le (sq_nonneg _)
    exact (ht J w hw).trans (mul_le_mul_of_nonneg_right
      (geometric_grid_bracket hn hd (Nat.succ_pos m) J hw').2 he)
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun J w hw => ?_⟩
    have hw' (i) : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    exact ge_of_tendsto' ((geometric_grid_limits hn hd J hw').2.mul_const _) (ht J w hw)

end Diagonal.Geometry
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/mesh.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/endpoints.lean -/
section


@[expose] public section

/-! # The zero-dimensional and empty-tuple conventions -/

open Set VolumePolynomials
open scoped BigOperators

namespace Diagonal.Geometry

def zeroIndex (n : ℕ) : MultiIndex n 0 := ⟨0, by simp⟩

theorem zeroIndex_unique {n : ℕ} (i : MultiIndex n 0) : i = zeroIndex n := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  omega

theorem volume_zero_dim (K : Body 0) : bodyVolume K = 1 := by
  have he : K = unitCube 0 := by
    apply ConvexBody.ext
    ext x
    constructor
    · intro _
      obtain ⟨y, hy⟩ := (unitCube 0).nonempty
      exact Subsingleton.elim y x ▸ hy
    · intro _
      obtain ⟨y, hy⟩ := K.nonempty
      exact Subsingleton.elim y x ▸ hy
  rw [he, bodyVolume_unitCube]

theorem volumeLocus_zero_dim (n : ℕ) (c : Coefficients n 0) :
    c ∈ VolumeLocus n 0 ↔ c (zeroIndex n) = 1 := by
  let _ : Unique (MultiIndex n 0) := ⟨⟨zeroIndex n⟩, zeroIndex_unique⟩
  have hm (i : MultiIndex n 0) (j : Fin n) : (i.val j : ℕ) = 0 := by omega
  constructor
  · rintro ⟨K, hK⟩
    have hs := hK.sum_coefficients.trans (volume_zero_dim _)
    exact (Fintype.sum_unique _).symm.trans hs
  · intro hc
    refine ⟨fun _ => 0, fun t _ => ?_⟩
    unfold evaluate volumeFunction
    rw [volume_zero_dim]
    simpa [hm, Fintype.sum_unique, zeroIndex_unique (default : MultiIndex n 0)] using hc

theorem volumeLocus_no_labels {d : ℕ} (hd : 0 < d) (c : Coefficients 0 d) :
    c ∈ VolumeLocus 0 d ↔ c = 0 := by
  have hzero : c = 0 := by
    funext α
    have ha := α.2
    simp at ha
    omega
  exact ⟨fun _ => hzero, fun he => he ▸ zero_mem_volumeLocus hd⟩

end Diagonal.Geometry
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/endpoints.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/interval_tests.lean -/
section


@[expose] public section

/-! # Exact rational tests from coordinate enclosures on finite nets -/

open Set Filter
open scoped BigOperators Topology

namespace Diagonal.Geometry.IntervalTests

variable {ι : Type*} [Fintype ι]

def upper {k : Type*} [Field k] [LinearOrder k] (m : ι → k) (J : Finset ι)
    (q : ι → k) (δ : k) : k := (∑ i ∈ J, max (q i + δ) 0 / m i)^2

def lower {k : Type*} [Field k] [LinearOrder k] (m w q : ι → k) (δ : k) : k :=
  ∑ i, w i * (max (q i - δ) 0 / m i)^2

/-- Only net centers whose error boxes could meet the mass-one hyperplane need testing. -/
def Admitted (m : ι → ℚ) (J : Finset ι) (w : ι → ℚ) (a : ℚ)
    (net : Finset (ι → ℚ)) (δ : ℚ) : Prop :=
  ∀ q ∈ net, |(∑ i, q i) - 1| ≤ (Fintype.card ι : ℚ) * δ →
    upper m J q δ ≤ a * lower m w q δ

instance (m : ι → ℚ) (J : Finset ι) (w : ι → ℚ) (a : ℚ)
    (net : Finset (ι → ℚ)) (δ : ℚ) : Decidable (Admitted m J w a net δ) := by
  unfold Admitted
  infer_instance

abbrev cast (x : ι → ℚ) : ι → ℝ := fun i => (x i : ℝ)

omit [Fintype ι] in
private theorem cast_upper (m : ι → ℚ) (J : Finset ι) (q : ι → ℚ) (δ : ℚ) :
    ((upper m J q δ : ℚ) : ℝ) = upper (cast m) J (cast q) (δ : ℝ) := by
  simp [upper, cast, Rat.cast_max]

private theorem cast_lower (m w q : ι → ℚ) (δ : ℚ) :
    ((lower m w q δ : ℚ) : ℝ) = lower (cast m) (cast w) (cast q) (δ : ℝ) := by
  simp [lower, cast, Rat.cast_max]

theorem sound {m w : ι → ℚ} (hm : ∀ i, 0 < m i) (hw : ∀ i, 0 ≤ w i)
    {a : ℚ} (ha : 0 ≤ a) {net : Finset (ι → ℚ)} {δ : ℚ} {J : Finset ι}
    (h : Admitted m J w a net δ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) {q : ι → ℚ} (hq : q ∈ net)
    (hd : ∀ i, |(q i : ℝ) - x i| ≤ (δ : ℝ)) :
    (∑ i ∈ J, x i / (m i : ℝ))^2 ≤
      (a : ℝ) * Diagonal.Separation.energy (cast w) (fun i => x i / (m i : ℝ)) := by
  have hb : |(∑ i, (q i : ℝ)) - 1| ≤ (Fintype.card ι : ℝ) * δ := by
    rw [← hs, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |(q i : ℝ) - x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, (δ : ℝ) := Finset.sum_le_sum (fun i _ => hd i)
      _ = _ := by simp
  have hq' := h q hq (by exact_mod_cast hb)
  have hc : upper (cast m) J (cast q) (δ : ℝ) ≤
      (a : ℝ) * lower (cast m) (cast w) (cast q) (δ : ℝ) := by
    rw [← cast_upper, ← cast_lower, ← Rat.cast_mul]
    exact_mod_cast hq'
  have hm' (i) : (0 : ℝ) < m i := by exact_mod_cast hm i
  have hi (i) : x i ≤ max ((q i : ℝ) + δ) 0 := by
    exact (by linarith [(abs_le.mp (hd i)).1] : x i ≤ (q i : ℝ) + δ).trans (le_max_left _ _)
  have lo (i) : max ((q i : ℝ) - δ) 0 ≤ x i :=
    max_le (by linarith [(abs_le.mp (hd i)).2]) (hx i)
  apply le_trans _ (hc.trans _)
  · apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => div_nonneg (hx i) (hm' i).le)
    exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_right (hi i) (hm' i).le)
  · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast ha)
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hw i)
    exact pow_le_pow_left₀ (div_nonneg (le_max_right _ _) (hm' i).le)
      (div_le_div_of_nonneg_right (lo i) (hm' i).le) 2

/-- Every strict bound on the mass-one part of a compact target has a finite rational
certificate. Each center is within the stated coordinate error of the target. -/
theorem exists_admitted {K : Set (ι → ℝ)} (hK : IsCompact K)
    (m w : ι → ℚ) (J : Finset ι) (a : ℚ)
    (net : ℕ → Finset (ι → ℚ)) (δ : ℕ → ℚ)
    (hδ : Tendsto (fun k => (δ k : ℝ)) atTop (𝓝 0))
    (near : ∀ k, ∀ q ∈ net k, ∃ y ∈ K, ∀ i, |(q i : ℝ) - y i| ≤ (δ k : ℝ))
    (strict : ∀ y ∈ K, (∑ i, y i) = 1 →
      upper (cast m) J y 0 < (a : ℝ) * lower (cast m) (cast w) y 0) :
    ∃ k, Admitted m J w a (net k) (δ k) := by
  classical
  by_contra! h
  have bad (k : ℕ) : ∃ q ∈ net k, |(∑ i, q i) - 1| ≤ (Fintype.card ι : ℚ) * δ k ∧
      a * lower m w q (δ k) < upper m J q (δ k) := by
    simpa [Admitted] using h k
  choose q hq hb he using bad
  choose y hy hd using fun k => near k (q k) (hq k)
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hK.tendsto_subseq hy
  have heps : Tendsto (fun k => (δ (φ k) : ℝ)) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
  have hqz : Tendsto (fun k => cast (q (φ k))) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have H := (tendsto_pi_nhds.mp hlim i)
    have Herr : Tendsto (fun k => dist (y (φ k) i) (cast (q (φ k)) i)) atTop (𝓝 0) := by
      apply squeeze_zero (fun k => dist_nonneg) _ heps
      intro k
      simpa only [Real.dist_eq, abs_sub_comm (y (φ k) i), cast] using hd (φ k) i
    exact H.congr_dist Herr
  have ht := hqz.prodMk_nhds heps
  have hsum : Tendsto (fun k => ∑ i, cast (q (φ k)) i) atTop (𝓝 (∑ i, z i)) :=
    (show Continuous (fun x : ι → ℝ => ∑ i, x i) by fun_prop).continuousAt.tendsto.comp hqz
  have hzsum : (∑ i, z i) = 1 := by
    have Hb : |(∑ i, z i) - 1| ≤ (Fintype.card ι : ℝ) * 0 :=
      le_of_tendsto_of_tendsto' ((hsum.sub tendsto_const_nhds).abs) (heps.const_mul _) (fun k => by
        dsimp [cast]
        exact_mod_cast hb (φ k))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using Hb))
  have HU : Continuous (fun t : (ι → ℝ) × ℝ => upper (cast m) J t.1 t.2) := by
    unfold upper
    fun_prop
  have HL : Continuous (fun t : (ι → ℝ) × ℝ => (a : ℝ) * lower (cast m) (cast w) t.1 t.2) := by
    unfold lower
    fun_prop
  apply (not_lt_of_ge _ (strict z hz hzsum))
  apply le_of_tendsto_of_tendsto' (HL.continuousAt.tendsto.comp ht) (HU.continuousAt.tendsto.comp ht)
  intro k
  change (a : ℝ) * lower (cast m) (cast w) (cast (q (φ k))) (δ (φ k) : ℝ) ≤
    upper (cast m) J (cast (q (φ k))) (δ (φ k) : ℝ)
  rw [← cast_upper, ← cast_lower, ← Rat.cast_mul]
  exact_mod_cast (he (φ k)).le

end Diagonal.Geometry.IntervalTests
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/interval_tests.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/rationality.lean -/
section


@[expose] public section

/-!
# An executable enumeration of rational diagonal inequalities

A certificate inspects only a finite list of rational coefficient approximants.
The upper and lower evaluations use the coordinate error enclosure from the
previously verified finite nets. Every rational bound strictly above the geometric
optimum receives a certificate by finitely many rational comparisons.
-/

open VolumePolynomials Set Filter
open scoped BigOperators Topology

namespace Diagonal.Geometry.RationalTests

open Diagonal.Separation (energy)
open IntervalTests (Admitted upper lower)

abbrev Labels (n d : ℕ) := MultiIndex n d

def mRat {n d : ℕ} (i : Labels n d) : ℚ := multiplicity i

def admitted {n d : ℕ} (J : Finset (Labels n d)) (w : Labels n d → ℚ) (a : ℚ)
    (k : ℕ) : Prop :=
  Admitted mRat J w a (RationalCoefficientNets.coefficientNet n d d k)
    (RationalCoefficientNets.netError n d d k)

instance {n d : ℕ} (J : Finset (Labels n d)) (w : Labels n d → ℚ) (a : ℚ) (k : ℕ) :
    Decidable (admitted J w a k) := by
  unfold admitted
  infer_instance

private abbrev bounded (n d : ℕ) : Set (Coefficients n d) :=
  boundedVolumeLocus n d (Icc (fun _ => -(d : ℝ)) (fun _ => (d : ℝ)))

private theorem covers {n d : ℕ} (k : ℕ) {x : Coefficients n d} (hx : x ∈ bounded n d) :
    ∃ q ∈ RationalCoefficientNets.coefficientNet n d d k,
      ∀ i, |(q i : ℝ) - x i| ≤ (RationalCoefficientNets.netError n d d k : ℝ) := by
  obtain ⟨q, hq, hdist⟩ := RationalCoefficientNets.coefficientNet_covers n d d k
    (WithLp.toLp 2 x) ⟨x, hx, rfl⟩
  refine ⟨q, hq, fun i => ?_⟩
  have H := (PiLp.dist_apply_le (WithLp.toLp 2 x) (QuadraticSeparation.ofRat q) i).trans hdist
  change dist (x i) (q i : ℝ) ≤ _ at H
  simpa only [Real.dist_eq, abs_sub_comm (q i : ℝ)] using H

private theorem near {n d : ℕ} (k : ℕ) (q : Labels n d → ℚ)
    (hq : q ∈ RationalCoefficientNets.coefficientNet n d d k) :
    ∃ y ∈ bounded n d,
      ∀ i, |(q i : ℝ) - y i| ≤ (RationalCoefficientNets.netError n d d k : ℝ) := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hdist⟩ := RationalCoefficientNets.coefficientNet_near n d d k q hq
  refine ⟨y, hy, fun i => ?_⟩
  exact (PiLp.dist_apply_le (QuadraticSeparation.ofRat q) (WithLp.toLp 2 y) i).trans hdist

private theorem rawOrd {n d : ℕ} (i : Labels n d) (a : ℝ) (v : Coefficients n d) :
    (a • ordinary v) i / (mRat i : ℝ) = (a • v) i := by
  have hp : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
  simp only [mRat, ordinary, Pi.smul_apply, smul_eq_mul, Rat.cast_natCast]
  field_simp [hp]

/-- Every admitted test holds for every tuple of actual convex bodies. -/
theorem valid {n d : ℕ} (hd : 0 < d) {v : Coefficients n d} (hv : v ∈ mixedLocus n d)
    {J : Finset (Labels n d)} {w : Labels n d → ℚ} (hw : ∀ i, 0 < w i)
    {a : ℚ} (ha : 0 ≤ a) {k : ℕ} (h : admitted J w a k) :
    (∑ i ∈ J, v i)^2 ≤ (a : ℝ) * energy (IntervalTests.cast w) v := by
  by_cases hv0 : v = 0
  · simp [hv0, energy]
  let c := ordinary v
  have hc : c ∈ VolumeLocus n d := hv
  have hc0 : c ≠ 0 := by
    intro hz
    apply hv0
    funext i
    have H := congrFun hz i
    change (multiplicity i : ℝ) * v i = 0 at H
    exact (mul_eq_zero.mp H).resolve_left (by exact_mod_cast (multiplicity_pos i).ne')
  let s := ∑ i, c i
  have hs : 0 < s := sum_pos_of_nonzero (volumeLocus_coefficients_nonnegative hc) hc0
  let x := s⁻¹ • c
  have hx : x ∈ bounded n d := normalized_mem_explicit_boundedLocus hd hc hs
  have hxs : ∑ i, x i = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  obtain ⟨q, hq, hδ⟩ := covers k hx
  have H := IntervalTests.sound (m := @mRat n d) (w := w)
    (fun i => by unfold mRat; exact_mod_cast multiplicity_pos i) (fun i => (hw i).le) ha h
    (x := x) (fun i => mul_nonneg (inv_nonneg.mpr hs.le) (volumeLocus_coefficients_nonnegative hc i))
    hxs hq hδ
  have he (i) : x i / (mRat i : ℝ) = (s⁻¹ • v) i := rawOrd i s⁻¹ v
  rw [show (fun i => x i / (mRat i : ℝ)) = s⁻¹ • v from funext he, energy_smul] at H
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow] at H
  apply le_of_mul_le_mul_left (a := (s⁻¹)^2) _ (sq_pos_of_pos (inv_pos.mpr hs))
  simpa only [mul_assoc, mul_left_comm (↑a : ℝ)] using H

/-- Every rational constant strictly larger than the sharp constant has a finite certificate. -/
theorem exists_certificate {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (J : Finset (Labels n d))
    (w : Labels n d → ℚ) (hw : ∀ i, 0 < w i) (a : ℚ)
    (ha : sharpConstant n d J (IntervalTests.cast w) < (a : ℝ)) :
    ∃ k, admitted J w a k := by
  apply IntervalTests.exists_admitted (K := bounded n d)
    (isCompact_boundedVolumeLocus n d isCompact_Icc) mRat w J a
    (RationalCoefficientNets.coefficientNet n d d) (RationalCoefficientNets.netError n d d)
    (RationalCoefficientNets.model n d d).error_tendsto near
  intro y hy hsum
  have hyV := boundedVolumeLocus_subset n d _ hy
  have hyn := volumeLocus_coefficients_nonnegative hyV
  let v : Coefficients n d := fun i => y i / (mRat i : ℝ)
  have he : ordinary v = y := by
    funext i
    have hp : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
    simp only [ordinary, v, mRat, Rat.cast_natCast]
    field_simp [hp]
  have hv : v ∈ mixedLocus n d := by
    change ordinary v ∈ VolumeLocus n d
    rwa [he]
  have hv0 : v ≠ 0 := by
    intro hz
    have hyz : y = 0 := by simpa [hz, ordinary] using he.symm
    exact ne_zero_of_sum_one hsum hyz
  have hw' (i) : 0 < IntervalTests.cast w i := by exact_mod_cast hw i
  have Hp := energy_pos hw' hv0
  have H := (sharp_inequality hn hd hv J hw').trans_lt (mul_lt_mul_of_pos_right ha Hp)
  simpa only [upper, lower, add_zero, sub_zero, max_eq_left (hyn _),
    IntervalTests.cast, energy, v] using H

/-- A natural-number code returns a rational test precisely when its finite rational
certificate passes. The net evaluation and all comparisons are executable. -/
abbrev Descriptor (n d : ℕ) := Finset (Labels n d) × (Labels n d → ℚ) × ℚ × ℕ

def enumerate (n d : ℕ) (k : ℕ) : Option (Descriptor n d) :=
  match Encodable.decode (α := Descriptor n d) k with
  | none => none
  | some (J, w, a, l) =>
    if (∀ i, 0 < w i) ∧ 0 ≤ a ∧ admitted J w a l then some (J, w, a, l) else none

theorem enumerate_encode {n d : ℕ} (J : Finset (Labels n d)) (w : Labels n d → ℚ)
    (a : ℚ) (k : ℕ) (hw : ∀ i, 0 < w i) (ha : 0 ≤ a) (hc : admitted J w a k) :
    enumerate n d (Encodable.encode ((J, w, a, k) : Descriptor n d)) = some (J, w, a, k) := by
  simp [enumerate, Encodable.encodek, hw, ha, hc]

/-- A coefficient-only enumerable family of rational diagonal quadratic inequalities,
including arbitrary repeated coefficients and every boundary stratum. -/
theorem realizes_iff_enumerated {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (v : Coefficients n d) :
    (∃ K : Fin n → Body d, Realizes K (ordinary v)) ↔ (∀ i, 0 ≤ v i) ∧
      ∀ (k : ℕ) (J : Finset (Labels n d)) (w : Labels n d → ℚ) (a : ℚ) (l : ℕ),
      enumerate n d k = some (J, w, a, l) →
        (∑ i ∈ J, v i)^2 ≤ (a : ℝ) * energy (IntervalTests.cast w) v := by
  change v ∈ mixedLocus n d ↔ _
  constructor
  · intro hv
    refine ⟨mixedLocus_nonneg hv, ?_⟩
    intro k J w a l hk
    unfold enumerate at hk
    split at hk
    · contradiction
    · split at hk
      · obtain ⟨hw, ha, hcert⟩ := ‹(∀ _, _) ∧ _ ∧ _›
        cases hk
        exact valid hd hv hw ha hcert
      · contradiction
  · rintro ⟨hpos, hall⟩
    apply (mixedLocus_iff_full_sharp hn hd v).mpr ⟨hpos, ?_⟩
    intro w hw
    by_cases hz : v = 0
    · simp [hz, energy]
    let W := IntervalTests.cast w
    have hw' (i) : 0 < W i := by dsimp [W, IntervalTests.cast]; exact_mod_cast hw i
    have hE := energy_pos hw' hz
    by_contra! hfail
    have hgap : sharpConstant n d Finset.univ W <
        (∑ i, v i)^2 / energy W v := (lt_div_iff₀ hE).mpr hfail
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hgap
    obtain ⟨l, hl⟩ := exists_certificate hn hd Finset.univ w hw a ha
    obtain ⟨z, _, hval, _⟩ := sharpConstant_attained n d hn hd Finset.univ hw'
    have hC : 0 ≤ sharpConstant n d Finset.univ W := by
      rw [hval]
      exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (hw' i).le (sq_nonneg _))
    have ha0 : 0 ≤ a := by exact_mod_cast (hC.trans ha.le)
    have H := hall _ Finset.univ w a l (enumerate_encode _ _ _ _ hw ha0 hl)
    exact (not_le_of_gt ((lt_div_iff₀ hE).mp ha')) H

end Diagonal.Geometry.RationalTests
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/rationality.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/polynomials.lean -/
section


@[expose] public section

/-! # The polynomial formulation, with literal evaluation at all nonnegative weights -/

open VolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def IsVolumePolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ K : Fin n → Body d, ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
    MvPolynomial.eval t p = bodyVolume (weightedSum K t)

def mixedEntries {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Coefficients n d :=
  fromOrdinary (coefficientsOfPolynomial p)

theorem isVolumePolynomial_iff_realizes {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔ ∃ K : Fin n → Body d, Realizes K (ordinary (mixedEntries d p)) := by
  rw [mixedEntries, ordinary_fromOrdinary]
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K, realizes_of_homogeneous_polynomial K p hp hK⟩
  · rintro ⟨K, hK⟩
    refine ⟨K, fun t ht => ?_⟩
    simpa only [evaluate_eq_polynomial_eval, coefficientPolynomial_coefficientsOfPolynomial p hp,
      volumeFunction] using hK t ht

theorem polynomial_iff_sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔
      (∀ α, 0 ≤ mixedEntries d p α) ∧
      ∀ (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ), (∀ i, 0 < w i) →
        (∑ i ∈ J, mixedEntries d p i)^2 ≤ sharpConstant n d J (fun i => (w i : ℝ)) *
          Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) :=
  (isVolumePolynomial_iff_realizes p hp).trans (realizes_iff_sharp_diagonals hn hd _)

theorem polynomial_iff_enumerated {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔ (∀ i, 0 ≤ mixedEntries d p i) ∧
      ∀ (k : ℕ) (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ) (a : ℚ) (l : ℕ),
        RationalTests.enumerate n d k = some (J,w,a,l) →
        (∑ i ∈ J, mixedEntries d p i)^2 ≤ (a : ℝ) *
          Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) :=
  (isVolumePolynomial_iff_realizes p hp).trans (RationalTests.realizes_iff_enumerated hn hd _)

theorem polynomial_zero_dim {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsVolumePolynomial (d := 0) p ↔ p = 1 := by
  constructor
  · rintro ⟨K,hK⟩
    apply MvPolynomial.funext_set (fun _ => Set.Ici (0 : ℝ)) (fun _ => Set.Ici_infinite 0)
    intro t ht
    rw [hK t (fun i => ht i (Set.mem_univ _)), volume_zero_dim]
    simp
  · rintro rfl
    refine ⟨fun _ => 0, fun t _ => ?_⟩
    simp [volume_zero_dim]

theorem polynomial_no_labels {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 0) ℝ)
    (hp : p.IsHomogeneous d) : IsVolumePolynomial (d := d) p ↔ p = 0 := by
  rw [isVolumePolynomial_iff_realizes p hp, mixedEntries, ordinary_fromOrdinary]
  change coefficientsOfPolynomial p ∈ VolumeLocus 0 d ↔ p = 0
  rw [volumeLocus_no_labels hd]
  constructor
  · intro h
    rw [← coefficientPolynomial_coefficientsOfPolynomial p hp, h]
    simp [coefficientPolynomial]
  · rintro rfl
    ext i
    simp [coefficientsOfPolynomial]

/-- Complete recognition in arbitrary degree and number of variables. In positive
degree with at least one label, every displayed test is an enumerable rational
quadratic inequality involving only the coefficients of the proposed polynomial. -/
theorem polynomial_iff {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    IsVolumePolynomial (d := d) p ↔
      if d = 0 then p = 1 else if n = 0 then p = 0 else
        (∀ i, 0 ≤ mixedEntries d p i) ∧
        ∀ (k : ℕ) (J : Finset (MultiIndex n d)) (w : MultiIndex n d → ℚ) (a : ℚ) (l : ℕ),
          RationalTests.enumerate n d k = some (J,w,a,l) →
          (∑ i ∈ J, mixedEntries d p i)^2 ≤ (a : ℝ) *
            Separation.energy (fun i => (w i : ℝ)) (mixedEntries d p) := by
  by_cases hd : d = 0
  · subst d
    simpa only [ite_true] using polynomial_zero_dim p
  · rw [ite_eq_right hd]
    by_cases hn : n = 0
    · subst n
      simpa only [ite_true] using polynomial_no_labels (Nat.pos_of_ne_zero hd) p hp
    · rw [ite_eq_right hn]
      exact polynomial_iff_enumerated (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hd) p hp

end Diagonal.Geometry
end -- closes the original EOF section from source line 14
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/polynomials.lean -/

/- BEGIN SOURCE: diagonal_mixed_volumes/geometry/finite_precision.lean -/
section


@[expose] public section

/-! # Finite precision on the simplex of mixed entries -/

open Set Filter VolumePolynomials
open scoped BigOperators Topology

noncomputable section

namespace Diagonal.Geometry.FinitePrecision

variable {ι : Type*} [Fintype ι]

/-- Positive integer counts of total `k + card ι`. Their normalized vectors
are exactly the positive rational probability vectors at this denominator. -/
abbrev Counts (ι : Type*) [Fintype ι] (k : ℕ) :=
  {a : ι → Fin (k + Fintype.card ι + 1) //
    (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) = k + Fintype.card ι}

def centerRat {k : ℕ} (a : Counts ι k) (i : ι) : ℚ :=
  (a.val i : ℚ) / (k + Fintype.card ι)

def center {k : ℕ} (a : Counts ι k) (i : ι) : ℝ := (centerRat a i : ℝ)

theorem center_eq {k : ℕ} (a : Counts ι k) (i : ι) :
    center a i = (a.val i : ℝ) / (k + Fintype.card ι) := by
  simp [center, centerRat]

theorem center_pos {k : ℕ} (hk : 0 < k) (a : Counts ι k) (i : ι) :
    0 < center a i := by
  rw [center_eq]
  have hi : (0 : ℝ) < (a.val i : ℕ) := by exact_mod_cast a.property.1 i
  positivity

theorem center_sum {k : ℕ} (hk : 0 < k) (a : Counts ι k) :
    ∑ i, center a i = 1 := by
  have he : (∑ i, (a.val i : ℝ)) = (k : ℝ) + Fintype.card ι := by
    exact_mod_cast a.property.2
  simp only [center_eq, ← Finset.sum_div, he, div_self (by positivity : (k : ℝ) + Fintype.card ι ≠ 0)]

/-- Round each coordinate down, add one, and put the remaining integer
mass on any one coordinate. The guarantee is one-sided even at zero. -/
theorem exists_counts [Nonempty ι] {k : ℕ} (hk : 0 < k) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1) :
    ∃ a : Counts ι k, ∀ i, (k : ℝ) * u i ≤
      ((k : ℝ) + Fintype.card ι) * center a i := by
  classical
  let N := Fintype.card ι
  let f (i : ι) := ⌊(k : ℝ) * u i⌋₊
  let b (i : ι) := f i + 1
  have hfR : (∑ i, (f i : ℝ)) ≤ k := by
    calc _ ≤ ∑ i, (k : ℝ) * u i :=
           Finset.sum_le_sum (fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hu i)))
         _ = _ := by rw [← Finset.mul_sum, hs, mul_one]
  have hf : ∑ i, f i ≤ k := by exact_mod_cast hfR
  have hb : ∑ i, b i ≤ k + N := by
    simpa [b, Finset.sum_add_distrib, N] using Nat.add_le_add_right hf N
  let j := Classical.arbitrary ι
  let c (i : ι) := b i + if j = i then k+N-∑ s, b s else 0
  have hc : ∑ i, c i = k+N := by
    simp [c, Finset.sum_add_distrib, Nat.add_sub_of_le hb]
  have hcb (i) : b i ≤ c i := Nat.le_add_right _ _
  have hD (i) : c i ≤ k+N := by
    rw [← hc]
    exact Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  let a : Counts ι k := ⟨fun i => ⟨c i, Nat.lt_succ_of_le (hD i)⟩,
    fun i => (Nat.succ_pos (f i)).trans_le (hcb i), hc⟩
  refine ⟨a, fun i => ?_⟩
  rw [center_eq, mul_div_cancel₀ _ (by positivity : (k : ℝ) + Fintype.card ι ≠ 0)]
  have hi := (Nat.lt_floor_add_one ((k : ℝ) * u i)).le
  have hbc : (b i : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hcb i
  exact (by simpa [b, f] using hi : (k : ℝ) * u i ≤ b i).trans hbc

def quadratic (r x : ι → ℝ) : ℝ := ∑ i, (x i)^2 / r i

def distance (x y : ι → ℝ) : ℝ := ∑ i, |x i - y i|

private theorem rounded_energy {k : ℕ} (hk : 0 < k) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1) (a : Counts ι k)
    (ha : ∀ i, (k : ℝ)*u i ≤ ((k : ℝ)+Fintype.card ι) * center a i) :
    quadratic (center a) u ≤ 1 + (Fintype.card ι : ℝ)/k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let t := ((k : ℝ) + Fintype.card ι)/k
  have ht (i) : u i ≤ t * center a i := by
    dsimp [t]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk', mul_comm (u i)]
    exact ha i
  calc quadratic (center a) u ≤ ∑ i, t * u i := by
         apply Finset.sum_le_sum
         intro i _
         apply (div_le_iff₀ (center_pos hk a i)).2
         nlinarith [mul_le_mul_of_nonneg_right (ht i) (hu i)]
       _ = t := by rw [← Finset.mul_sum, hs, mul_one]
       _ = _ := by dsimp [t]; field_simp

private theorem distance_le_sqrt {r z : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hrs : ∑ i, r i = 1) (hzs : ∑ i, z i = 1) {δ : ℝ}
    (he : quadratic r z ≤ 1 + δ) : distance z r ≤ Real.sqrt δ := by
  have hchi : (∑ i, (z i-r i)^2/r i) = quadratic r z - 1 := by
    calc _ = ∑ i, ((z i)^2/r i - 2*z i + r i) := by
           apply Finset.sum_congr rfl
           intro i _
           field_simp [(hr i).ne']
           ring
         _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                          ← Finset.mul_sum, hzs, hrs]; unfold quadratic; ring
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun i => |z i - r i|) (f := r) (g := fun i => (z i-r i)^2/r i) Finset.univ
    (fun i _ => (hr i).le) (fun i _ => div_nonneg (sq_nonneg _) (hr i).le)
    (fun i _ => by rw [sq_abs, mul_div_cancel₀ _ (hr i).ne'])
  apply Real.le_sqrt_of_sq_le
  change (∑ i, |z i-r i|)^2 ≤ δ
  rw [hrs, one_mul, hchi] at hcs
  linarith

private theorem triangle (x r z : ι → ℝ) : distance x z ≤ distance x r + distance z r := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (abs_sub_le (x i) (r i) (z i)).trans_eq
    (by rw [abs_sub_comm (r i) (z i)])

/-- Finite sharp tests imply proximity to a point of the tested locus. -/
theorem sharp_precision [Nonempty ι] {k : ℕ} (hk : 0 < k) {S : Set (ι → ℝ)}
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (hsS : ∀ z ∈ S, ∑ i, z i = 1)
    (hpass : ∀ a : Counts ι k, ∃ z ∈ S, quadratic (center a) z ≤ quadratic (center a) u) :
    ∃ z ∈ S, distance u z ≤ 2 * Real.sqrt ((Fintype.card ι : ℝ)/k) := by
  obtain ⟨a, ha⟩ := exists_counts hk u hu hs
  obtain ⟨z, hz, he⟩ := hpass a
  have heU := rounded_energy hk hu hs a ha
  have dU := distance_le_sqrt (center_pos hk a) (center_sum hk a) hs heU
  have dZ := distance_le_sqrt (center_pos hk a) (center_sum hk a) (hsS z hz) (he.trans heU)
  exact ⟨z, hz, (triangle u (center a) z).trans (by linarith)⟩

/-- Finite mesh tests allowing the indicated multiplicative slack produce the
stated proximity bound with a point of the finite grid itself. -/
theorem mesh_precision [Nonempty ι] {k : ℕ} (hk : 0 < k) (hkN : Fintype.card ι ≤ k)
    {G : Set (ι → ℝ)} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (hsG : ∀ z ∈ G, ∑ i, z i = 1)
    (hpass : ∀ a : Counts ι k, ∃ z ∈ G, quadratic (center a) z ≤
      (1 + (Fintype.card ι : ℝ) / k) * quadratic (center a) u) :
    ∃ z ∈ G, distance u z ≤ (1 + Real.sqrt 3) * Real.sqrt ((Fintype.card ι : ℝ)/k) := by
  let δ := (Fintype.card ι : ℝ)/k
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ1 : δ ≤ 1 := (div_le_one hk').mpr (by exact_mod_cast hkN)
  obtain ⟨a, ha⟩ := exists_counts hk u hu hs
  obtain ⟨z, hz, he⟩ := hpass a
  have heU := rounded_energy hk hu hs a ha
  have heZ : quadratic (center a) z ≤ 1 + 3*δ := by
    calc quadratic (center a) z ≤ (1+δ) * (1+δ) :=
           he.trans (mul_le_mul_of_nonneg_left heU (by positivity))
         _ ≤ _ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ1)]
  have dU := distance_le_sqrt (center_pos hk a) (center_sum hk a) hs heU
  have dZ := distance_le_sqrt (center_pos hk a) (center_sum hk a) (hsG z hz) heZ
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at dZ
  change distance u (center a) ≤ Real.sqrt δ at dU
  refine ⟨z, hz, (triangle u (center a) z).trans ?_⟩
  change _ ≤ (1 + Real.sqrt 3) * Real.sqrt δ
  linarith

/-- Actual positive rational weights entering each finite family. -/
def weights {k : ℕ} (a : Counts ι k) (i : ι) : ℚ := (centerRat a i)⁻¹

def realWeights {k : ℕ} (a : Counts ι k) (i : ι) : ℝ := (weights a i : ℝ)

theorem realWeights_pos {k : ℕ} (hk : 0 < k) (a : Counts ι k) (i : ι) :
    0 < realWeights a i := by
  simpa [realWeights, weights, center] using inv_pos.mpr (center_pos hk a i)

theorem quadratic_eq_energy {k : ℕ} (a : Counts ι k) (z : ι → ℝ) :
    quadratic (center a) z = Separation.energy (realWeights a) z := by
  simp [quadratic, Separation.energy, center, realWeights, weights, div_eq_inv_mul]

/-- Passing just the finite set of full-numerator sharp inequalities forces
the asserted distance to a normalized array of actual mixed volumes. -/
theorem geometric_sharp_precision {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 0 < k)
    {u : Coefficients n d} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (htest : ∀ a : Counts (MultiIndex n d) k,
      1 ≤ sharpConstant n d Finset.univ (realWeights a) * Separation.energy (realWeights a) u) :
    ∃ z ∈ mixedSlice n d, distance u z ≤ 2 * Real.sqrt ((Fintype.card (MultiIndex n d) : ℝ)/k) := by
  let _ := positive_labels_index_nonempty n d hn
  apply sharp_precision hk hu hs (fun _ hz => mixedSlice_sum hz)
  intro a
  obtain ⟨z, hz, hval, _⟩ := sharpConstant_attained n d hn hd Finset.univ (realWeights_pos hk a)
  have he := htest a
  rw [hval, ratio, mixedSlice_sum hz, one_pow, one_div_mul_eq_div] at he
  refine ⟨z, hz, ?_⟩
  rw [quadratic_eq_energy, quadratic_eq_energy]
  exact (one_le_div (energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one (mixedSlice_sum hz)))).mp he

/-- Grid arrays in *raw* coordinates (renormalized to sum to one), retaining the
link to a tuple of hulls of vertices from the specified grid. -/
def rawGridSlice (n d m : ℕ) : Set (Coefficients n d) :=
  {z | ∃ p ∈ ordinaryGridSlice n d m,
    z = (∑ i, fromOrdinary p i)⁻¹ • fromOrdinary p}

private theorem normalize_grid {n d m : ℕ} (hd : 0 < d) {p : Coefficients n d}
    (hp : p ∈ ordinaryGridSlice n d m) :
    0 < ∑ i, fromOrdinary p i := by
  have hp' := ordinaryGridSlice_subset n d m hd hp
  have hv : fromOrdinary p ∈ mixedLocus n d := by
    change ordinary (fromOrdinary p) ∈ VolumeLocus n d
    rw [ordinary_fromOrdinary]
    exact hp'.1
  apply sum_pos_of_nonzero (mixedLocus_nonneg hv)
  intro hz
  have h := ordinary_fromOrdinary p
  rw [hz, ordinary_zero] at h
  exact ne_zero_of_sum_one hp'.2 h.symm

theorem rawGridSlice_sum {n d m : ℕ} (hd : 0 < d) {z : Coefficients n d}
    (hz : z ∈ rawGridSlice n d m) : ∑ i, z i = 1 := by
  obtain ⟨p,hp,rfl⟩ := hz
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    inv_mul_cancel₀ (normalize_grid hd hp).ne']

private theorem grid_attains_raw {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (w : Coefficients n d) (hw : ∀ i, 0 < w i) :
    ∃ z ∈ rawGridSlice n d m, gridConstant n d m Finset.univ w = ratio Finset.univ w z := by
  obtain ⟨p, hp⟩ := ordinarySlice_nonempty n d hn
  obtain ⟨q, hq, _⟩ := ordinary_grid_round hn hd hm hp
  obtain ⟨x, hx, hmax⟩ := (GridBounds.best_isGreatest (ℓ := meshNumerator Finset.univ)
    (finite_ordinaryGridSlice n d m).isCompact ⟨q, hq⟩ (meshWeight_pos hw)
    (fun _ hy => (ordinaryGridSlice_subset n d m hd hy).2)).1
  refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
  rw [ratio_smul _ _ _ (inv_ne_zero (normalize_grid hd hx).ne')]
  rw [← ratio_ordinary, ordinary_fromOrdinary]
  exact hmax.symm

theorem geometric_mesh_precision {n d m k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hm : 0 < m) (hk : 0 < k) (hkN : Fintype.card (MultiIndex n d) ≤ k)
    {u : Coefficients n d} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (hmesh : ∀ a : Counts (MultiIndex n d) k,
      upperGridConstant hn m Finset.univ (realWeights a) ≤ (1+(Fintype.card (MultiIndex n d) : ℝ)/k) *
        gridConstant n d m Finset.univ (realWeights a))
    (htest : ∀ a : Counts (MultiIndex n d) k,
      1 ≤ upperGridConstant hn m Finset.univ (realWeights a) * Separation.energy (realWeights a) u) :
    ∃ z ∈ rawGridSlice n d m, distance u z ≤
      (1+Real.sqrt 3) * Real.sqrt ((Fintype.card (MultiIndex n d) : ℝ)/k) := by
  let _ := positive_labels_index_nonempty n d hn
  apply mesh_precision hk hkN hu hs (fun _ hz => rawGridSlice_sum hd hz)
  intro a
  obtain ⟨z, hz, hval⟩ := grid_attains_raw hn hd hm (realWeights a) (realWeights_pos hk a)
  let δ := (Fintype.card (MultiIndex n d) : ℝ)/k
  have hEU := energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one hs)
  have hEZ := energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one (rawGridSlice_sum hd hz))
  have h1 := (htest a).trans (mul_le_mul_of_nonneg_right (hmesh a) hEU.le)
  rw [hval, ratio, rawGridSlice_sum hd hz, one_pow] at h1
  have h2 : (1:ℝ) ≤ ((1+δ) * Separation.energy (realWeights a) u)/Separation.energy (realWeights a) z := by
    convert h1 using 1
    dsimp [δ]
    ring
  exact ⟨z, hz, by simpa only [quadratic_eq_energy] using (one_le_div hEZ).mp h2⟩

/-- A single mesh eventually satisfies the requisite relative precision for
every positive denominator count vector, by finiteness of the count grid. -/
theorem eventually_precision_mesh {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∀ a : Counts (MultiIndex n d) k,
      upperGridConstant hn (m+1) Finset.univ (realWeights a) ≤
        (1 + (Fintype.card (MultiIndex n d) : ℝ)/k) * gridConstant n d (m+1) Finset.univ (realWeights a) := by
  classical
  let _ := positive_labels_index_nonempty n d hn
  let δ := (Fintype.card (MultiIndex n d) : ℝ)/k
  have hδ : 0 < δ := by dsimp [δ]; positivity
  apply Filter.eventually_all.mpr
  intro a
  let H : ℝ := GridBounds.errorCoefficient (meshWeight (realWeights a))
  have hρ : Tendsto (fun m => meshRho n d (m+1)) atTop (𝓝 1) := by
    have heq : (fun m => meshRho n d (m+1)) = GridBounds.meshInflation n d := by
      funext m
      simp [meshRho, GridBounds.meshInflation]
    rw [heq]
    exact GridBounds.tendsto_meshInflation n d
  have hlim : Tendsto (fun m => (1 + H*(meshRho n d (m+1)-1))^2) atTop (𝓝 1) := by
    have Hlim : Tendsto (fun _ : ℕ => H) atTop (𝓝 H) := tendsto_const_nhds
    have oneLim : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (oneLim.add (Hlim.mul (hρ.sub oneLim))).pow 2
  filter_upwards [hlim.eventually_lt_const (show 1 < 1+δ by linarith)] with m hfac
  obtain ⟨z,hz,hval⟩ := grid_attains_raw hn hd (Nat.succ_pos m) (realWeights a) (realWeights_pos hk a)
  have hpos : 0 ≤ gridConstant n d (m+1) Finset.univ (realWeights a) := by
    rw [hval, ratio]
    exact div_nonneg (sq_nonneg _) (energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one (rawGridSlice_sum hd hz))).le
  exact mul_le_mul_of_nonneg_right hfac.le hpos

end Diagonal.Geometry.FinitePrecision
end -- closes the original EOF section from source line 13
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: diagonal_mixed_volumes/geometry/finite_precision.lean -/
