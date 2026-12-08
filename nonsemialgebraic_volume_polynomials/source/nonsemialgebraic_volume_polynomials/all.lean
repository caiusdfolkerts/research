module

public import nonsemialgebraic_volume_polynomials.proof_part_07

set_option Elab.async false

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Formula.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Semialgebraic sets are the quantifier-free definable sets

Let `R` be a commutative ring with a linear order compatible with addition, regarded as a structure
in the first-order language of ordered rings `Language.ring.sum Language.order`, with the ring
symbols and `≤` interpreted as usual. This file identifies the semialgebraic subsets of `σ → R`,
defined intrinsically as finite Boolean combinations of polynomial zero sets and positivity sets
(`TauCeti.IsSemialgebraic`), with the sets defined by quantifier-free formulas with parameters
from `R`.

* `FirstOrder.Language.BoundedFormula.IsQF.isSemialgebraic_setOf_realize` and
  `FirstOrder.Language.BoundedFormula.IsQF.isSemialgebraic_setOf_formula_realize`: a
  quantifier-free formula without parameters defines a semialgebraic set, since it is a sign
  condition on finitely many integer polynomials
  (`FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_sign`).
* `TauCeti.isSemialgebraic_iff_exists_isQF`: a set is semialgebraic if and only if it is defined
  by a quantifier-free formula whose extra variables `Sum.inl r` are assigned the parameters
  `r ∈ R`. The strict inequality `0 < p` is expressed as the negation `¬ p ≤ 0`.
* `TauCeti.IsSemialgebraic.definable`: hence every semialgebraic set is definable with parameters,
  in the sense of Mathlib's `Set.Definable`.

The converse of the last statement, that every definable set is semialgebraic, is quantifier
elimination; over a real closed field it is the Tarski–Seidenberg theorem.
`TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination` derives it from closure of
semialgebraic sets under projection.

To apply these results to a concrete ordered field such as `ℝ`, install the structures
`FirstOrder.Ring.compatibleRingOfRing ℝ` and `FirstOrder.Language.orderStructure ℝ`; the
`OrderedStructure` hypothesis is then found by the instances
`FirstOrder.Language.orderedStructure_orderStructure` and
`FirstOrder.Language.orderedStructure_sum` of `TauCeti.ModelTheory.Order`.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Chapter 2, for semi-algebraic sets as the realizations of quantifier-free formulas.
-/

public section

open FirstOrder FirstOrder.Language MvPolynomial TauCeti

variable {R : Type*} [CommRing R] [Ring.CompatibleRing R] [Language.order.Structure R]

variable [LinearOrder R] [IsOrderedAddMonoid R]
  [(Language.ring.sum Language.order).OrderedStructure R]

namespace FirstOrder.Language.BoundedFormula.IsQF

variable {α : Type*} {n : ℕ}

/-- A quantifier-free formula of ordered rings, with free variables `α` and `n` bound variables,
defines a semialgebraic subset of `α ⊕ Fin n → R`. -/
theorem isSemialgebraic_setOf_realize {φ : (Language.ring.sum Language.order).BoundedFormula α n}
    (hφ : φ.IsQF) :
    IsSemialgebraic {x : α ⊕ Fin n → R | φ.Realize (x ∘ Sum.inl) (x ∘ Sum.inr)} := by
  first
    -- The formula is a sign condition on finitely many integer polynomials.
  | obtain ⟨m, p, Φ, h⟩ := hφ.exists_realize_iff_sign
    convert isSemialgebraic_setOf_sign_eval (fun i ↦ (p i).map (Int.castRingHom R)) Φ using 3 with x
    rw [h R, Sum.elim_comp_inl_inr]
    simp only [aeval_def, algebraMap_int_eq, eval_map]

/-- A quantifier-free formula of ordered rings with free variables `α` defines a semialgebraic
subset of `α → R`. -/
theorem isSemialgebraic_setOf_formula_realize
    {φ : (Language.ring.sum Language.order).Formula α} (hφ : φ.IsQF) :
    IsSemialgebraic {v : α → R | φ.Realize v} := by
  first
  | convert (hφ.isSemialgebraic_setOf_realize (R := R)).preimage_comp
      (Sum.elim id finZeroElim : α ⊕ Fin 0 → α) using 1
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Formula.Realize, Function.comp_assoc,
      Sum.elim_comp_inl, Function.comp_id]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

end FirstOrder.Language.BoundedFormula.IsQF

namespace TauCeti

variable {σ : Type*}

/-- A subset of `σ → R` is semialgebraic if and only if it is defined by a quantifier-free formula
of ordered rings with parameters from `R`: the formula has free variables `R ⊕ σ`, and each
variable `Sum.inl r` is assigned the value `r`. -/
theorem isSemialgebraic_iff_exists_isQF {s : Set (σ → R)} :
    IsSemialgebraic s ↔ ∃ φ : (Language.ring.sum Language.order).Formula (R ⊕ σ),
      φ.IsQF ∧ s = {v | φ.Realize (Sum.elim id v)} := by
  first
  | constructor
    · intro hs
      refine IsSemialgebraic.induction (fun p => ?_) (fun p => ?_)
        ⟨⊥, BoundedFormula.isQF_bot, by simp⟩
        (fun s _ ⟨φ, hφ, hs⟩ => ⟨φ.not, hφ.not, by ext; simp [hs]⟩)
        (fun s t _ _ ⟨φ, hφ, hs⟩ ⟨ψ, hψ, ht⟩ => ⟨φ ⊔ ψ, hφ.sup hψ, by ext; simp [hs, ht]⟩) hs
      · -- The zero set of `p` is defined by the equation `p = 0`.
        obtain ⟨t, ht⟩ := p.exists_term_realize_eq_eval
        obtain ⟨z, hz⟩ := (0 : MvPolynomial σ R).exists_term_realize_eq_eval
        refine ⟨t.equal z, (BoundedFormula.IsAtomic.equal _ _).isQF, ?_⟩
        ext v
        simp [ht, hz]
      · -- The positivity set of `p` is defined by `¬ p ≤ 0`.
        obtain ⟨t, ht⟩ := p.exists_term_realize_eq_eval
        obtain ⟨z, hz⟩ := (0 : MvPolynomial σ R).exists_term_realize_eq_eval
        refine ⟨(leSymb.formula₂ t z).not, (BoundedFormula.IsAtomic.rel _ _).isQF.not, ?_⟩
        ext v
        simp [ht, hz]
    · rintro ⟨φ, hφ, rfl⟩
      -- Substituting the parameters is a polynomial map.
      have h := hφ.isSemialgebraic_setOf_formula_realize.preimage_eval
        (Sum.elim C X : R ⊕ σ → MvPolynomial σ R)
      have hf : (fun (v : σ → R) i => eval v (Sum.elim C X i)) = fun v => Sum.elim id v := by
        ext v (r | i) <;> simp
      rwa [hf] at h

/-- A semialgebraic subset of `σ → R` is definable in the language of ordered rings with
parameters from `R`. -/
theorem IsSemialgebraic.definable {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    (Set.univ : Set R).Definable (Language.ring.sum Language.order) s := by
  first
  | obtain ⟨φ, -, rfl⟩ := isSemialgebraic_iff_exists_isQF.1 hs
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨φ.relabel (Sum.map (fun r => ⟨r, Set.mem_univ r⟩) id), ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    congr! 1
    ext (r | i) <;> simp

end TauCeti
end -- closes the original EOF section from source line 52
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Formula.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/QuantifierElimination.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Quantifier elimination from projection closure

Let `R` be a commutative ring with a compatible linear order, regarded as a structure in the
first-order language of ordered rings `Language.ring.sum Language.order`. Suppose that semialgebraic
sets are closed under projection: for every semialgebraic `s ⊆ R ^ (n + 1)`, the image
`Fin.tail '' s ⊆ R ^ n` forgetting coordinate `0` is semialgebraic
(`TauCeti.HasSemialgebraicProjections R`). For `ℝ` this is the Tarski–Seidenberg theorem, an
instance proved in `TauCeti.Geometry.RealAlgebraic.CAD.Existence`, so every result below holds
over `ℝ` unconditionally. This file shows that projection closure gives quantifier elimination in
the language of ordered rings, with parameters from `R`.

The argument is by induction on formulas. Atomic formulas define semialgebraic sets, and so do
implications of semialgebraic conditions. An existential quantifier over the last bound variable
is a projection of a semialgebraic set; a universal quantifier is the complement of the existential
quantifier of the complement. The projection hypothesis concerns `R ^ (n + 1)` only, but formulas
may have infinitely many free variables (the parameters are free variables indexed by `R`). Since
membership in a semialgebraic set depends on only finitely many coordinates
(`TauCeti.IsSemialgebraic.exists_finset_mem_iff_of_eqOn`), projections in arbitrary dimension
reduce to the finite-dimensional case.

## Main results

All results but the last assume projection closure, `[TauCeti.HasSemialgebraicProjections R]`.

* `TauCeti.IsSemialgebraic.image_comp_some`: semialgebraic subsets of `Option σ → R` have
  semialgebraic projections to `σ → R`, for every index type `σ`.
* `FirstOrder.Language.BoundedFormula.isSemialgebraic_setOf_realize`,
  `FirstOrder.Language.Formula.isSemialgebraic_setOf_realize`: every formula of ordered rings
  defines a semialgebraic set, and so does every formula whose free variables `Sum.inl a` are
  assigned parameters from `R`
  (`FirstOrder.Language.Formula.isSemialgebraic_setOf_realize_sumElim`).
* `Set.Definable.isSemialgebraic`: every set definable with parameters is semialgebraic, and so
  `TauCeti.isSemialgebraic_iff_definable` identifies the semialgebraic sets with the sets
  definable with parameters from `R`.
* `TauCeti.exists_isQF_realize_iff`: **quantifier elimination**. Every formula of ordered rings
  with parameters from `R` is equivalent, under every assignment of its free variables, to a
  quantifier-free formula with parameters.
* `TauCeti.hasSemialgebraicProjections_iff_forall_definable_isSemialgebraic`: conversely, if every
  definable subset of `R ^ n` is semialgebraic then semialgebraic sets are closed under projection.
  So the projection hypothesis is exactly what quantifier elimination needs.

## References

* S. Basu, R. Pollack, and M.-F. Roy,
  [Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
  second edition, Sections 2.3 and 2.4: Tarski–Seidenberg and quantifier elimination.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer (2002),
  Section 3.3.
-/

public section

open FirstOrder FirstOrder.Language MvPolynomial Set TauCeti

section Projection

variable {R : Type*} [CommRing R] [LinearOrder R] [HasSemialgebraicProjections R]

namespace TauCeti

/-- **Projection in arbitrary dimension.** If semialgebraic subsets of `R ^ (n + 1)` have
semialgebraic projections to `R ^ n`, then for every index type `σ` the projection of a
semialgebraic subset of `Option σ → R`, forgetting the coordinate `none`, is semialgebraic. -/
theorem IsSemialgebraic.image_comp_some
    {σ : Type*} {s : Set (Option σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic ((fun x : Option σ → R => x ∘ some) '' s) := by
  first
  | classical
    -- `s` only depends on the coordinate `none` and the coordinates in a finite set `F`.
    obtain ⟨G, hG⟩ := hs.exists_finset_mem_iff_of_eqOn
    set F := G.eraseNone
    set e := F.equivFin
    -- Read off a point of `Option σ → R` from its coordinates `none` and `F`, listed in
    -- `Fin (F.card + 1)`; the other coordinates are set to zero.
    let g : Option σ → MvPolynomial (Fin (F.card + 1)) R := fun o =>
      o.elim (X 0) fun i => if h : i ∈ F then X (e ⟨i, h⟩).succ else 0
    set t := (fun y i => eval y (g i)) ⁻¹' s
    have hg (x : Option σ → R) (y : Fin (F.card + 1) → R) (h0 : y 0 = x none)
        (hF : ∀ i : F, y (e i).succ = x (some i)) : (fun i => eval y (g i)) ∈ s ↔ x ∈ s := by
      refine hG _ _ fun o ho => ?_
      cases o with
      | none => simpa [g] using h0
      | some i =>
        have hi : i ∈ F := Finset.mem_eraseNone.2 ho
        simpa [g, hi] using hF ⟨i, hi⟩
    convert (HasSemialgebraicProjections.isSemialgebraic_image_tail
      (hs.preimage_eval g)).preimage_comp fun j => (e.symm j : σ) using 1
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Fin.cons (z none) (z ∘ some ∘ fun j => (e.symm j : σ)),
        (hg z _ rfl fun i => by simp).2 hz, Fin.tail_cons _ _⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨fun o => o.elim (y 0) x, (hg _ y rfl fun i => ?_).1 hy, rfl⟩
      simpa [Fin.tail] using congrFun hyx (e i)

end TauCeti

/-- The existential quantifier over the last of `n + 1` bound variables preserves
semialgebraicity, given projection closure. -/
private theorem TauCeti.IsSemialgebraic.setOf_exists_sumElim_snoc
    {α : Type*} {n : ℕ} {S : Set (α ⊕ Fin (n + 1) → R)} (hS : IsSemialgebraic S) :
    IsSemialgebraic
      {x : α ⊕ Fin n → R | ∃ a, Sum.elim (x ∘ Sum.inl) (Fin.snoc (x ∘ Sum.inr) a) ∈ S} := by
  first
    -- Single out the last bound variable as the coordinate `none` of `Option (α ⊕ Fin n)`.
  | let g : α ⊕ Fin (n + 1) → Option (α ⊕ Fin n) :=
      Sum.elim (some ∘ Sum.inl) (Fin.snoc (some ∘ Sum.inr) none)
    have hg (z : Option (α ⊕ Fin n) → R) :
        z ∘ g = Sum.elim (z ∘ some ∘ Sum.inl) (Fin.snoc (z ∘ some ∘ Sum.inr) (z none)) := by
      simp [g, Sum.comp_elim, Fin.comp_snoc]
    convert (hS.preimage_comp g).image_comp_some using 1
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_preimage, hg]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨fun o => o.elim a x, ha, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z none, hz⟩

end Projection

variable {R : Type*} [CommRing R] [Ring.CompatibleRing R] [Language.order.Structure R]
  [LinearOrder R] [IsOrderedAddMonoid R] [(Language.ring.sum Language.order).OrderedStructure R]
  [HasSemialgebraicProjections R]

namespace FirstOrder.Language.BoundedFormula

/-- Given projection closure, a formula of ordered rings with free variables `α` and `n` bound
variables defines a semialgebraic subset of `α ⊕ Fin n → R`. -/
theorem isSemialgebraic_setOf_realize
    {α : Type*} {n : ℕ} (φ : (Language.ring.sum Language.order).BoundedFormula α n) :
    IsSemialgebraic {x : α ⊕ Fin n → R | φ.Realize (x ∘ Sum.inl) (x ∘ Sum.inr)} := by
  first
  | induction φ with
    | falsum => exact isQF_bot.isSemialgebraic_setOf_realize
    | equal t₁ t₂ => exact (IsAtomic.equal t₁ t₂).isQF.isSemialgebraic_setOf_realize
    | rel r ts => exact (IsAtomic.rel r ts).isQF.isSemialgebraic_setOf_realize
    | imp φ ψ ihφ ihψ =>
      simpa [Set.ofPred_or, imp_iff_not_or, Set.compl_ofPred] using ihφ.compl.union ihψ
    | all φ ih =>
      -- `∀ a, φ` is the complement of `∃ a, ¬ φ`.
      convert (IsSemialgebraic.setOf_exists_sumElim_snoc ih.compl).compl using 1
      ext x
      simp

end FirstOrder.Language.BoundedFormula

/-- Given projection closure, a formula of ordered rings with free variables `α` defines a
semialgebraic subset of `α → R`. -/
theorem FirstOrder.Language.Formula.isSemialgebraic_setOf_realize
    {α : Type*} (φ : (Language.ring.sum Language.order).Formula α) :
    IsSemialgebraic {v : α → R | φ.Realize v} := by
  first
  | convert (BoundedFormula.isSemialgebraic_setOf_realize (R := R) φ).preimage_comp
      (Sum.elim id finZeroElim : α ⊕ Fin 0 → α) using 1
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Formula.Realize, Function.comp_assoc,
      Sum.elim_comp_inl, Function.comp_id]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- Given projection closure, a formula of ordered rings with free variables `A ⊕ σ` defines a
semialgebraic subset of `σ → R` once the variables `Sum.inl a` are assigned parameters `f a`. -/
theorem FirstOrder.Language.Formula.isSemialgebraic_setOf_realize_sumElim
    {A σ : Type*} (φ : (Language.ring.sum Language.order).Formula (A ⊕ σ)) (f : A → R) :
    IsSemialgebraic {v : σ → R | φ.Realize (Sum.elim f v)} := by
  first
    -- Substituting the parameters is a polynomial map.
  | have h := φ.isSemialgebraic_setOf_realize.preimage_eval
      (Sum.elim (fun a => C (f a)) X : A ⊕ σ → MvPolynomial σ R)
    have hf : (fun (v : σ → R) (i : A ⊕ σ) => eval v (Sum.elim (fun a => C (f a)) X i)) =
        fun v => Sum.elim f v := by
      ext v (a | i) <;> simp
    rwa [hf] at h

/-- Given projection closure, a subset of `σ → R` definable with parameters from a set `A ⊆ R` in
the language of ordered rings is semialgebraic. -/
theorem Set.Definable.isSemialgebraic
    {σ : Type*} {A : Set R} {s : Set (σ → R)}
    (hs : A.Definable (Language.ring.sum Language.order) s) : IsSemialgebraic s := by
  first
  | obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.1 hs
    exact φ.isSemialgebraic_setOf_realize_sumElim _

namespace TauCeti

/-- Given projection closure, a subset of `σ → R` is semialgebraic if and only if it is definable
in the language of ordered rings with parameters from `R`. -/
theorem isSemialgebraic_iff_definable {σ : Type*} {s : Set (σ → R)} :
    IsSemialgebraic s ↔ (Set.univ : Set R).Definable (Language.ring.sum Language.order) s :=
  ⟨IsSemialgebraic.definable, Set.Definable.isSemialgebraic⟩

/-- **Quantifier elimination**, given projection closure. Every formula of ordered rings whose
free variables `Sum.inl r` are assigned the parameters `r ∈ R` is equivalent, for every
assignment `v` of the remaining free variables, to a quantifier-free formula with parameters. -/
theorem exists_isQF_realize_iff {σ : Type*}
    (φ : (Language.ring.sum Language.order).Formula (R ⊕ σ)) :
    ∃ ψ : (Language.ring.sum Language.order).Formula (R ⊕ σ), ψ.IsQF ∧
      ∀ v : σ → R, φ.Realize (Sum.elim id v) ↔ ψ.Realize (Sum.elim id v) := by
  first
  | obtain ⟨ψ, hψ, hs⟩ :=
      isSemialgebraic_iff_exists_isQF.1 (φ.isSemialgebraic_setOf_realize_sumElim id)
    exact ⟨ψ, hψ, fun v => Set.ext_iff.1 hs v⟩

omit [HasSemialgebraicProjections R] in
/-- **Projection closure is equivalent to quantifier elimination.** Semialgebraic subsets of
`R ^ (n + 1)` have semialgebraic projections to `R ^ n`, for every `n`, if and only if every
subset of every `R ^ n` definable with parameters in the language of ordered rings is
semialgebraic. -/
theorem hasSemialgebraicProjections_iff_forall_definable_isSemialgebraic :
    HasSemialgebraicProjections R ↔ ∀ (n : ℕ) (s : Set (Fin n → R)),
      (Set.univ : Set R).Definable (Language.ring.sum Language.order) s → IsSemialgebraic s := by
  first
  | refine ⟨fun _ _ _ => Set.Definable.isSemialgebraic, fun h => ⟨fun hs => ?_⟩⟩
    -- Definable sets are closed under projection.
    exact h _ _ (hs.definable.image_comp Fin.succ)

end TauCeti
end -- closes the original EOF section from source line 61
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/QuantifierElimination.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Image.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Images and composition of semialgebraic functions

Let `R` be a commutative ring with a compatible linear order, and suppose that semialgebraic sets
are closed under projection: for every semialgebraic `s ⊆ R ^ (n + 1)`, the image
`Fin.tail '' s ⊆ R ^ n` forgetting coordinate `0` is semialgebraic
(`TauCeti.HasSemialgebraicProjections R`). For `ℝ` this is the Tarski–Seidenberg theorem, an
instance proved in `TauCeti.Geometry.RealAlgebraic.CAD.Existence`, so every result below holds
over `ℝ` unconditionally. This file develops the parts of the theory of semialgebraic sets and
functions that need projection.

Eliminating one coordinate at a time, the projection of a semialgebraic subset of `σ ⊕ τ → R` onto
the coordinates `τ` is semialgebraic whenever `σ` is finite. Since the graph of a function
`f : (σ → R) → (τ → R)` is encoded as a subset of `σ ⊕ τ → R` (`TauCeti.IsSemialgebraicOn`), this
gives the following consequences.

* The image of a semialgebraic set under a semialgebraic function with finitely many input
  coordinates is semialgebraic, and so is the inverse image of a semialgebraic set under a
  semialgebraic function with finitely many output coordinates.
* The domain of a function with finitely many output coordinates and semialgebraic graph is the
  projection of that graph, so it is semialgebraic: the domain hypothesis in
  `TauCeti.IsSemialgebraicOn` becomes redundant.
* Semialgebraic functions compose when the intermediate space has finitely many coordinates: the
  graph of `g ∘ f` is obtained from the graphs of `f` and `g` by eliminating the intermediate
  coordinates.
* Composing the pair of two semialgebraic functions with a polynomial map shows that pointwise
  sums, products, and differences of semialgebraic functions with finitely many output
  coordinates are semialgebraic, and that the loci where two of them agree, or are ordered, are
  semialgebraic.

## Main results

All results assume projection closure, `[TauCeti.HasSemialgebraicProjections R]`.

* `TauCeti.IsSemialgebraic.image_comp_inr`, `TauCeti.IsSemialgebraic.image_comp_inl`: projections
  of semialgebraic sets that forget finitely many coordinates are semialgebraic.
* `TauCeti.IsSemialgebraicOn.isSemialgebraic_image`,
  `TauCeti.IsSemialgebraicMap.isSemialgebraic_image`: images under semialgebraic functions with
  finitely many input coordinates; `TauCeti.IsSemialgebraic.image_eval`: images under polynomial
  maps with finitely many input and output coordinates.
* `TauCeti.IsSemialgebraicOn.isSemialgebraic_inter_preimage`,
  `TauCeti.IsSemialgebraicMap.isSemialgebraic_preimage`: inverse images under semialgebraic
  functions with finitely many output coordinates.
* `TauCeti.isSemialgebraicOn_iff_graph`: a function with finitely many output coordinates is
  semialgebraic on `s` exactly when its graph over `s` is semialgebraic.
* `TauCeti.IsSemialgebraicOn.comp`, `TauCeti.IsSemialgebraicMap.comp`: composition, when the
  intermediate space has finitely many coordinates.
* `TauCeti.IsSemialgebraicOn.eval_comp`: applying a polynomial map to the values;
  `TauCeti.isSemialgebraicOn_sumElim_iff`: a pair is semialgebraic exactly when its components
  are; `TauCeti.IsSemialgebraicOn.add`, `TauCeti.IsSemialgebraicOn.mul`,
  `TauCeti.IsSemialgebraicOn.sub`: pointwise arithmetic.  Negation needs no projection and is
  proved in `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function`.
* `TauCeti.IsSemialgebraicOn.isSemialgebraic_inter_setOf_eq`,
  `TauCeti.IsSemialgebraicOn.isSemialgebraic_inter_setOf_le`: the loci where two semialgebraic
  functions agree, or where one is bounded above by the other, are semialgebraic.

## References

* S. Basu, R. Pollack, and M.-F. Roy,
  [Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
  second edition, Chapter 2.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete 36, Springer (1998), Section 2.2.
-/

public section

open MvPolynomial Set

namespace TauCeti

variable {σ τ υ R : Type*} [CommRing R] [LinearOrder R] [HasSemialgebraicProjections R]

/-- Given projection closure, the projection of a semialgebraic subset of `σ ⊕ τ → R` that forgets
the finitely many coordinates `σ` is semialgebraic. -/
theorem IsSemialgebraic.image_comp_inr [Finite σ] {s : Set (σ ⊕ τ → R)}
    (hs : IsSemialgebraic s) :
    IsSemialgebraic ((fun z : σ ⊕ τ → R => z ∘ Sum.inr) '' s) := by
  first
  | revert τ
    refine Finite.induction_empty_option
      (P := fun σ => ∀ {τ : Type _} {s : Set (σ ⊕ τ → R)}, IsSemialgebraic s →
        IsSemialgebraic ((fun z : σ ⊕ τ → R => z ∘ Sum.inr) '' s))
      (fun {α β} e ih {τ} {s} hs => ?_) (fun {τ} {s} hs => ?_)
      (fun {α} _ ih {τ} {s} hs => ?_) σ
    · -- Transport along `e : α ≃ β` in the coordinates to be forgotten.
      convert ih (hs.preimage_comp (Equiv.sumCongr e.symm (Equiv.refl τ))) using 1
      ext y
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z ∘ Equiv.sumCongr e (Equiv.refl τ), ?_, rfl⟩
        convert hz using 1
        ext (b | c) <;> simp
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hz, rfl⟩
    · -- With no coordinates to forget, the projection is the bijection `Sum.inr`.
      convert hs.preimage_comp (Equiv.emptySum PEmpty τ) using 1
      ext y
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩
        convert hz using 1
        ext (b | c)
        · exact b.elim
        · rfl
      · intro hy
        exact ⟨_, hy, rfl⟩
    · -- Forget the coordinate `none` with `IsSemialgebraic.image_comp_some`, then the coordinates
      -- `α` by induction.
      let k : Option α ⊕ τ → Option (α ⊕ τ) :=
        Sum.elim (Option.elim · none (some ∘ Sum.inl)) (some ∘ Sum.inr)
      convert ih (hs.preimage_comp k).image_comp_some using 1
      ext y
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(Option.elim · (z (.inl none)) (z ∘ Sum.elim (Sum.inl ∘ some) Sum.inr)), ?_, rfl⟩
        convert hz using 1
        ext ((_ | a) | c) <;> rfl
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, hw, rfl⟩

/-- Given projection closure, the projection of a semialgebraic subset of `σ ⊕ τ → R` that forgets
the finitely many coordinates `τ` is semialgebraic. -/
theorem IsSemialgebraic.image_comp_inl [Finite τ] {s : Set (σ ⊕ τ → R)}
    (hs : IsSemialgebraic s) :
    IsSemialgebraic ((fun z : σ ⊕ τ → R => z ∘ Sum.inl) '' s) := by
  first
  | convert (hs.preimage_comp (Equiv.sumComm σ τ)).image_comp_inr using 1
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z ∘ Equiv.sumComm τ σ, ?_, rfl⟩
      convert hz using 1
      ext (a | b) <;> rfl
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, rfl⟩

/-- Given projection closure, the image of the domain of a semialgebraic function with finitely
many input coordinates is semialgebraic. -/
theorem IsSemialgebraicOn.isSemialgebraic_image [Finite σ] {f : (σ → R) → (τ → R)}
    {s : Set (σ → R)} (hf : IsSemialgebraicOn f s) : IsSemialgebraic (f '' s) := by
  first
  | convert hf.graph.image_comp_inr using 1
    ext y
    simp only [mem_image, mem_preimage_sumArrowEquivProdArrow_graphOn]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Sum.elim x (f x), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hfz⟩, rfl⟩
      exact ⟨_, hz, hfz⟩

/-- Given projection closure, the image of a semialgebraic set under a semialgebraic map with
finitely many input coordinates is semialgebraic. -/
theorem IsSemialgebraicMap.isSemialgebraic_image [Finite σ] {f : (σ → R) → (τ → R)}
    (hf : IsSemialgebraicMap f) {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic (f '' s) :=
  (hf.isSemialgebraicOn hs).isSemialgebraic_image

/-- Given projection closure, the image of a semialgebraic set under a polynomial map with finitely
many input coordinates and finitely many output coordinates is semialgebraic. -/
theorem IsSemialgebraic.image_eval [Finite σ] [Finite τ] {s : Set (σ → R)}
    (hs : IsSemialgebraic s) (p : τ → MvPolynomial σ R) :
    IsSemialgebraic ((fun x i => eval x (p i)) '' s) :=
  (isSemialgebraicOn_eval p hs).isSemialgebraic_image

/-- Given projection closure, the points of the domain of a semialgebraic function with finitely
many output coordinates at which it takes values in a semialgebraic set form a semialgebraic
set. -/
theorem IsSemialgebraicOn.isSemialgebraic_inter_preimage [Finite τ] {f : (σ → R) → (τ → R)}
    {s : Set (σ → R)} (hf : IsSemialgebraicOn f s) {t : Set (τ → R)} (ht : IsSemialgebraic t) :
    IsSemialgebraic (s ∩ f ⁻¹' t) := by
  first
  | convert (hf.graph.inter (ht.preimage_comp Sum.inr)).image_comp_inl using 1
    ext x
    simp only [mem_inter_iff, mem_image, mem_preimage_sumArrowEquivProdArrow_graphOn]
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨Sum.elim x (f x), ⟨⟨hx, rfl⟩, hfx⟩, rfl⟩
    · rintro ⟨z, ⟨⟨hz, hfz⟩, hzt⟩, rfl⟩
      exact ⟨hz, by rw [mem_preimage, hfz]; exact hzt⟩

/-- Given projection closure, the inverse image of a semialgebraic set under a semialgebraic map
with finitely many output coordinates is semialgebraic. -/
theorem IsSemialgebraicMap.isSemialgebraic_preimage [Finite τ] {f : (σ → R) → (τ → R)}
    (hf : IsSemialgebraicMap f) {t : Set (τ → R)} (ht : IsSemialgebraic t) :
    IsSemialgebraic (f ⁻¹' t) := by
  first
  | simpa using (isSemialgebraicOn_univ.2 hf).isSemialgebraic_inter_preimage ht

/-- Given projection closure, a function with finitely many output coordinates is semialgebraic on
`s` if and only if its graph over `s` is semialgebraic: the domain `s` is the projection of the
graph. -/
theorem isSemialgebraicOn_iff_graph [Finite τ] {f : (σ → R) → (τ → R)} {s : Set (σ → R)} :
    IsSemialgebraicOn f s ↔
      IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn f) := by
  first
  | refine ⟨IsSemialgebraicOn.graph, fun h => isSemialgebraicOn_def.2 ⟨?_, h⟩⟩
    convert h.image_comp_inl using 1
    ext x
    simp only [mem_image, mem_preimage_sumArrowEquivProdArrow_graphOn]
    constructor
    · intro hx
      exact ⟨Sum.elim x (f x), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨hz, -⟩, rfl⟩
      exact hz

/-- Given projection closure, the composition of semialgebraic functions is semialgebraic: if `f`
is semialgebraic on `s` and maps it into `t`, and `g` is semialgebraic on `t`, then `g ∘ f` is
semialgebraic on `s`. The intermediate space has finitely many coordinates. -/
theorem IsSemialgebraicOn.comp [Finite τ] {g : (τ → R) → (υ → R)} {f : (σ → R) → (τ → R)}
    {s : Set (σ → R)} {t : Set (τ → R)} (hg : IsSemialgebraicOn g t)
    (hf : IsSemialgebraicOn f s) (hst : MapsTo f s t) : IsSemialgebraicOn (g ∘ f) s := by
  first
  | refine isSemialgebraicOn_def.2 ⟨hf.isSemialgebraic, ?_⟩
    -- In the coordinates `τ ⊕ (σ ⊕ υ)`, cut out the points `(f x, x, g (f x))` with `x ∈ s` and
    -- forget the intermediate coordinates `τ`.
    convert ((hf.graph.preimage_comp (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl)).inter
      (hg.graph.preimage_comp (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)))).image_comp_inr using 1
    ext z
    rw [mem_preimage_sumArrowEquivProdArrow_graphOn, mem_image]
    constructor
    · rintro ⟨hz, hgz⟩
      exact ⟨Sum.elim (f (z ∘ Sum.inl)) z,
        ⟨mem_preimage_sumArrowEquivProdArrow_graphOn.2 ⟨hz, rfl⟩,
          mem_preimage_sumArrowEquivProdArrow_graphOn.2 ⟨hst hz, hgz⟩⟩, rfl⟩
    · rintro ⟨w, ⟨hwf, hwg⟩, rfl⟩
      obtain ⟨hw, hfw⟩ := mem_preimage_sumArrowEquivProdArrow_graphOn.1 hwf
      obtain ⟨-, hgw⟩ := mem_preimage_sumArrowEquivProdArrow_graphOn.1 hwg
      exact ⟨hw, (congrArg g hfw).trans hgw⟩

/-- Given projection closure, the composition of semialgebraic maps is semialgebraic when the
intermediate space has finitely many coordinates. -/
theorem IsSemialgebraicMap.comp [Finite τ] {g : (τ → R) → (υ → R)} {f : (σ → R) → (τ → R)}
    (hg : IsSemialgebraicMap g) (hf : IsSemialgebraicMap f) : IsSemialgebraicMap (g ∘ f) :=
  isSemialgebraicOn_univ.1 <| (isSemialgebraicOn_univ.2 hg).comp
    (isSemialgebraicOn_univ.2 hf) (mapsTo_univ f univ)

/-! ### Polynomial operations on semialgebraic functions -/

section Operations

variable {τ' : Type*} {f : (σ → R) → (τ → R)} {s : Set (σ → R)}

/-- Given projection closure, applying a polynomial map to the values of a semialgebraic function
with finitely many output coordinates gives a semialgebraic function. -/
theorem IsSemialgebraicOn.eval_comp [Finite τ] [Finite υ] (hf : IsSemialgebraicOn f s)
    (p : υ → MvPolynomial τ R) :
    IsSemialgebraicOn (fun x i => eval (f x) (p i)) s :=
  (isSemialgebraicOn_eval p isSemialgebraic_univ).comp hf (mapsTo_univ f s)

/-- Given projection closure, a pair of functions with finitely many output coordinates is
semialgebraic exactly when both of its components are. -/
@[simp]
theorem isSemialgebraicOn_sumElim_iff [Finite τ] [Finite τ'] {g : (σ → R) → (τ' → R)} :
    IsSemialgebraicOn (fun x => Sum.elim (f x) (g x)) s ↔
      IsSemialgebraicOn f s ∧ IsSemialgebraicOn g s := by
  first
  | refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.sumElim h.2⟩
    · simpa using h.eval_comp fun i : τ => X (Sum.inl i)
    · simpa using h.eval_comp fun i : τ' => X (Sum.inr i)

variable [Finite τ] {g : (σ → R) → (τ → R)}

/-- Given projection closure, the pointwise sum of semialgebraic functions is semialgebraic. -/
theorem IsSemialgebraicOn.add (hf : IsSemialgebraicOn f s) (hg : IsSemialgebraicOn g s) :
    IsSemialgebraicOn (f + g) s := by
  first
  | convert (hf.sumElim hg).eval_comp fun i : τ => X (Sum.inl i) + X (Sum.inr i) using 1
    funext x i
    simp

/-- Given projection closure, the pointwise product of semialgebraic functions is
semialgebraic. -/
theorem IsSemialgebraicOn.mul (hf : IsSemialgebraicOn f s) (hg : IsSemialgebraicOn g s) :
    IsSemialgebraicOn (f * g) s := by
  first
  | convert (hf.sumElim hg).eval_comp fun i : τ => X (Sum.inl i) * X (Sum.inr i) using 1
    funext x i
    simp

/-- Given projection closure, the pointwise difference of semialgebraic functions is
semialgebraic. -/
theorem IsSemialgebraicOn.sub (hf : IsSemialgebraicOn f s) (hg : IsSemialgebraicOn g s) :
    IsSemialgebraicOn (f - g) s := by
  first
  | convert (hf.sumElim hg).eval_comp fun i : τ => X (Sum.inl i) - X (Sum.inr i) using 1
    funext x i
    simp

/-- Given projection closure, the pointwise sum of semialgebraic maps is semialgebraic. -/
theorem IsSemialgebraicMap.add (hf : IsSemialgebraicMap f) (hg : IsSemialgebraicMap g) :
    IsSemialgebraicMap (f + g) :=
  isSemialgebraicOn_univ.1 <| (isSemialgebraicOn_univ.2 hf).add (isSemialgebraicOn_univ.2 hg)

/-- Given projection closure, the pointwise product of semialgebraic maps is semialgebraic. -/
theorem IsSemialgebraicMap.mul (hf : IsSemialgebraicMap f) (hg : IsSemialgebraicMap g) :
    IsSemialgebraicMap (f * g) :=
  isSemialgebraicOn_univ.1 <| (isSemialgebraicOn_univ.2 hf).mul (isSemialgebraicOn_univ.2 hg)

/-- Given projection closure, the pointwise difference of semialgebraic maps is semialgebraic. -/
theorem IsSemialgebraicMap.sub (hf : IsSemialgebraicMap f) (hg : IsSemialgebraicMap g) :
    IsSemialgebraicMap (f - g) :=
  isSemialgebraicOn_univ.1 <| (isSemialgebraicOn_univ.2 hf).sub (isSemialgebraicOn_univ.2 hg)

/-- Given projection closure, the points of the common domain at which two semialgebraic
functions agree form a semialgebraic set. -/
theorem IsSemialgebraicOn.isSemialgebraic_inter_setOf_eq (hf : IsSemialgebraicOn f s)
    (hg : IsSemialgebraicOn g s) : IsSemialgebraic (s ∩ {x | f x = g x}) := by
  first
  | convert (hf.sumElim hg).isSemialgebraic_inter_preimage
      (.iInter fun i : τ => isSemialgebraic_eval_eq (X (Sum.inl i)) (X (Sum.inr i))) using 2
    ext x
    simp [funext_iff]

/-- Given projection closure, the points of the common domain at which one semialgebraic function
is bounded above by another, coordinatewise, form a semialgebraic set. -/
theorem IsSemialgebraicOn.isSemialgebraic_inter_setOf_le [IsOrderedAddMonoid R]
    (hf : IsSemialgebraicOn f s) (hg : IsSemialgebraicOn g s) :
    IsSemialgebraic (s ∩ {x | f x ≤ g x}) := by
  first
  | convert (hf.sumElim hg).isSemialgebraic_inter_preimage
      (.iInter fun i : τ => isSemialgebraic_eval_le (X (Sum.inl i)) (X (Sum.inr i))) using 2
    ext x
    simp [Pi.le_def]

end Operations

end TauCeti
end -- closes the original EOF section from source line 76
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Image.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Topology.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Balls, closures and interiors of real semialgebraic sets

This file shows that the basic metric and topological constructions on the real coordinate space
`σ → ℝ`, for a finite index type `σ`, preserve semialgebraicity.

* Open and closed balls are semialgebraic, both for the sup norm, which is the norm Mathlib puts
  on `σ → ℝ`, and for the Euclidean norm of `EuclideanSpace ℝ σ`. In particular every point has
  arbitrarily small open semialgebraic neighbourhoods of either kind.
* The closure, interior and frontier of a semialgebraic set are semialgebraic.

The ball statements only use the polynomial description of the two norms. The closure statement
uses the Tarski–Seidenberg theorem in the form of projection closure
(`TauCeti.HasSemialgebraicProjections ℝ`): a point `x` lies in `closure s` exactly when for every
`ε > 0` there is `y ∈ s` with `dist x y < ε`, and the two quantifiers are eliminated by two
projections and a complement. Interiors and frontiers then follow from closures by complements
and differences.

## Main results

* `TauCeti.isSemialgebraic_setOf_dist_eval_lt`, `TauCeti.isSemialgebraic_setOf_dist_eval_le`:
  the locus where the sup distance between two polynomial maps is bounded by a polynomial is
  semialgebraic.
* `TauCeti.isSemialgebraic_ball`, `TauCeti.isSemialgebraic_closedBall`: sup-norm balls.
* `TauCeti.isSemialgebraic_preimage_toLp_ball`, `TauCeti.isSemialgebraic_preimage_toLp_closedBall`:
  Euclidean balls, read in the coordinates `σ → ℝ`.
* `TauCeti.IsSemialgebraic.closure`, `TauCeti.IsSemialgebraic.interior`,
  `TauCeti.IsSemialgebraic.frontier`.

## References

* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete 36, Springer (1998), Proposition 2.2.2.
* S. Basu, R. Pollack, and M.-F. Roy,
  [Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
  second edition, Section 3.1.
-/

public section

open MvPolynomial Set

namespace TauCeti

variable {σ τ : Type*}

/-! ### Balls -/

/-- The locus where the sup distance between two polynomial maps is less than the value of a
polynomial is semialgebraic. -/
theorem isSemialgebraic_setOf_dist_eval_lt [Fintype σ] (p q : σ → MvPolynomial τ ℝ)
    (r : MvPolynomial τ ℝ) :
    IsSemialgebraic
      {z : τ → ℝ | dist (fun i => eval z (p i)) (fun i => eval z (q i)) < eval z r} := by
  first
  | convert (isSemialgebraic_eval_pos r).inter (IsSemialgebraic.iInter fun i =>
      (isSemialgebraic_eval_lt (-r) (p i - q i)).inter
        (isSemialgebraic_eval_lt (p i - q i) r)) using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, map_neg, map_sub]
    refine ⟨fun h => ?_, fun ⟨hr, h⟩ => ?_⟩
    · have hr : 0 < eval z r := dist_nonneg.trans_lt h
      exact ⟨hr, fun i => abs_lt.1 (by simpa [Real.dist_eq] using (dist_pi_lt_iff hr).1 h i)⟩
    · exact (dist_pi_lt_iff hr).2 fun i => by simpa [Real.dist_eq] using abs_lt.2 (h i)

/-- The locus where the sup distance between two polynomial maps is at most the value of a
polynomial is semialgebraic. -/
theorem isSemialgebraic_setOf_dist_eval_le [Fintype σ] (p q : σ → MvPolynomial τ ℝ)
    (r : MvPolynomial τ ℝ) :
    IsSemialgebraic
      {z : τ → ℝ | dist (fun i => eval z (p i)) (fun i => eval z (q i)) ≤ eval z r} := by
  first
  | convert (isSemialgebraic_eval_nonneg r).inter (IsSemialgebraic.iInter fun i =>
      (isSemialgebraic_eval_le (-r) (p i - q i)).inter
        (isSemialgebraic_eval_le (p i - q i) r)) using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, map_neg, map_sub]
    refine ⟨fun h => ?_, fun ⟨hr, h⟩ => ?_⟩
    · have hr : 0 ≤ eval z r := dist_nonneg.trans h
      exact ⟨hr, fun i => abs_le.1 (by simpa [Real.dist_eq] using (dist_pi_le_iff hr).1 h i)⟩
    · exact (dist_pi_le_iff hr).2 fun i => by simpa [Real.dist_eq] using abs_le.2 (h i)

/-- An open ball for the sup norm on `σ → ℝ` is semialgebraic. -/
theorem isSemialgebraic_ball [Fintype σ] (x : σ → ℝ) (r : ℝ) :
    IsSemialgebraic (Metric.ball x r) := by
  first
  | simpa [Metric.ball] using
      isSemialgebraic_setOf_dist_eval_lt (fun i => X i) (fun i => C (x i)) (C r)

/-- A closed ball for the sup norm on `σ → ℝ` is semialgebraic. -/
theorem isSemialgebraic_closedBall [Fintype σ] (x : σ → ℝ) (r : ℝ) :
    IsSemialgebraic (Metric.closedBall x r) := by
  first
  | simpa [Metric.closedBall] using
      isSemialgebraic_setOf_dist_eval_le (fun i => X i) (fun i => C (x i)) (C r)

/-- An open ball of the Euclidean space `EuclideanSpace ℝ σ`, read in the coordinates `σ → ℝ`, is
semialgebraic. -/
theorem isSemialgebraic_preimage_toLp_ball [Fintype σ] (x : EuclideanSpace ℝ σ) (r : ℝ) :
    IsSemialgebraic (WithLp.toLp 2 ⁻¹' Metric.ball x r : Set (σ → ℝ)) := by
  first
  | convert (isSemialgebraic_eval_pos (C r)).inter
      (isSemialgebraic_eval_lt (∑ i, (X i - C (x i)) ^ 2) (C r ^ 2)) using 1
    ext y
    have hS : 0 ≤ ∑ i, (y i - x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [mem_preimage, Metric.mem_ball, EuclideanSpace.dist_eq,
      Real.dist_eq, sq_abs, mem_inter_iff, mem_ofPred_eq, eval_C, map_sum, map_pow, map_sub, eval_X]
    refine ⟨fun h => ?_, fun ⟨hr, h⟩ => (Real.sqrt_lt' hr).2 h⟩
    have hr : 0 < r := (Real.sqrt_nonneg _).trans_lt h
    exact ⟨hr, (Real.sqrt_lt' hr).1 h⟩

/-- A closed ball of the Euclidean space `EuclideanSpace ℝ σ`, read in the coordinates `σ → ℝ`,
is semialgebraic. -/
theorem isSemialgebraic_preimage_toLp_closedBall [Fintype σ] (x : EuclideanSpace ℝ σ) (r : ℝ) :
    IsSemialgebraic (WithLp.toLp 2 ⁻¹' Metric.closedBall x r : Set (σ → ℝ)) := by
  first
  | convert (isSemialgebraic_eval_nonneg (C r)).inter
      (isSemialgebraic_eval_le (∑ i, (X i - C (x i)) ^ 2) (C r ^ 2)) using 1
    ext y
    simp only [mem_preimage, Metric.mem_closedBall, EuclideanSpace.dist_eq,
      Real.dist_eq, sq_abs, mem_inter_iff, mem_ofPred_eq, eval_C, map_sum, map_pow, map_sub, eval_X,
      Real.sqrt_le_iff]

/-! ### Closures, interiors and frontiers -/

/-- The closure of a semialgebraic subset of `σ → ℝ` is semialgebraic. -/
theorem IsSemialgebraic.closure [Finite σ] {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) :
    IsSemialgebraic (closure s) := by
  first
  | cases nonempty_fintype σ
    -- In the coordinates `(σ ⊕ Unit) ⊕ σ`, a point `z` encodes a centre `x = z ∘ inl ∘ inl`, a
    -- radius `ε = z (inl (inr ()))` and a point `y = z ∘ inr`; `T` says `y ∈ s` and `dist x y < ε`.
    let T : Set ((σ ⊕ Unit) ⊕ σ → ℝ) := (fun z => z ∘ Sum.inr) ⁻¹' s ∩
      {z | dist (fun i => eval z (X (.inl (.inl i)))) (fun i => eval z (X (.inr i))) <
        eval z (X (.inl (.inr ())))}
    have hT : IsSemialgebraic T :=
      (hs.preimage_comp _).inter (isSemialgebraic_setOf_dist_eval_lt _ _ _)
    -- Projecting away `y`, then the radius among the `ε > 0` for which no such `y` exists, gives
    -- the complement of the closure.
    let A : Set (σ ⊕ Unit → ℝ) := (fun z => z ∘ Sum.inl) '' T
    have hB : IsSemialgebraic ((fun w : σ ⊕ Unit → ℝ => w ∘ Sum.inl) ''
        ({w | 0 < eval w (X (.inr ()))} ∩ Aᶜ)) :=
      ((isSemialgebraic_eval_pos _).inter hT.image_comp_inl.compl).image_comp_inl
    convert hB.compl using 1
    ext x
    have hA (ε : ℝ) : Sum.elim x (fun _ => ε) ∈ A ↔ ∃ y ∈ s, dist x y < ε := by
      constructor
      · rintro ⟨z, ⟨hzs, hzd⟩, hz⟩
        refine ⟨z ∘ Sum.inr, hzs, ?_⟩
        have hx : (fun i => z (.inl (.inl i))) = x := funext fun i => congrFun hz (.inl i)
        have hε : z (.inl (.inr ())) = ε := congrFun hz (.inr ())
        simpa [hx, hε, Function.comp_def] using hzd
      · rintro ⟨y, hys, hy⟩
        exact ⟨Sum.elim (Sum.elim x fun _ => ε) y, ⟨hys, by simpa using hy⟩, rfl⟩
    simp only [Metric.mem_closure_iff, mem_compl_iff, mem_image, mem_inter_iff, mem_ofPred_eq,
      eval_X, not_exists, not_and]
    refine ⟨fun h w ⟨hw, hwA⟩ hwx => hwA ?_, fun h ε hε => ?_⟩
    · have hw' : w = Sum.elim x fun _ => w (.inr ()) := by
        ext (i | ⟨⟩)
        · exact congrFun hwx i
        · rfl
      rw [hw', hA]
      exact h _ hw
    · by_contra hne
      exact h (Sum.elim x fun _ => ε) ⟨hε, fun hA' => hne ((hA ε).1 hA')⟩ rfl

/-- The interior of a semialgebraic subset of `σ → ℝ` is semialgebraic. -/
theorem IsSemialgebraic.interior [Finite σ] {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) :
    IsSemialgebraic (interior s) := by
  first
  | rw [interior_eq_compl_closure_compl]
    exact hs.compl.closure.compl

/-- The frontier of a semialgebraic subset of `σ → ℝ` is semialgebraic. -/
theorem IsSemialgebraic.frontier [Finite σ] {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) :
    IsSemialgebraic (frontier s) :=
  hs.closure.sdiff hs.interior

end TauCeti
end -- closes the original EOF section from source line 50
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Topology.lean -/

/- BEGIN SOURCE: VolumePolynomials/FullDimensionalPolytopes.lean -/
section

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VolumePolynomials

/-- No complexity or vertex bound is imposed on the polytopes. This is a transfer
lemma: the nonsemialgebraicity of the full convex-body locus must be established
before applying it. -/
theorem fullDimensionalPolytopeLocus_not_semialgebraic_of_volumeLocus
    {n d : ℕ} (hd : 0 < d) (h : ¬ TauCeti.IsSemialgebraic (VolumeLocus n d)) :
    ¬ TauCeti.IsSemialgebraic (FullDimensionalPolytopeLocus n d) := by
  first
  | intro hp
    apply h
    rw [← closure_fullDimensionalPolytopeLocus n d hd]
    exact hp.closure

end VolumePolynomials
end -- closes the original EOF section from source line 7
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FullDimensionalPolytopes.lean -/

/- BEGIN SOURCE: VolumePolynomials/MainSemialgebraicity.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! # The sharp algebraic threshold

Both loci below retain every homogeneous coefficient. The polytope locus
requires each realizing body to be full dimensional and places no bound
on its number of vertices or facets.
-/

namespace VolumePolynomials.Main

theorem volumeLocus_not_semialgebraic {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d) :
    ¬ TauCeti.IsSemialgebraic (VolumeLocus n d) := by
  first
  | apply not_semialgebraic_volumeLocus_of_three hn
    have heq : 3 + (d - 3) = d := by omega
    rw [← heq]
    exact HigherLift.volumeLocus_not_semialgebraic (d - 3)

/-- Theorem 1.1, for every number of bodies and every dimension in the
stated range, with realizability defined by actual Lebesgue volume. -/
theorem semialgebraicity_iff {n d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d) :
    TauCeti.IsSemialgebraic (VolumeLocus n d) ↔ n ≤ 2 := by
  first
  | constructor
    · intro h
      by_contra hn2
      exact volumeLocus_not_semialgebraic (by omega) hd h
    · exact isSemialgebraic_volumeLocus_of_le_two hn (by omega)

/-- The full-dimensional polytope clause of Theorem 1.1. -/
theorem polytope_locus_not_semialgebraic {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d) :
    ¬ TauCeti.IsSemialgebraic (FullDimensionalPolytopeLocus n d) :=
  fullDimensionalPolytopeLocus_not_semialgebraic_of_volumeLocus (by omega)
    (volumeLocus_not_semialgebraic hn hd)

end VolumePolynomials.Main
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/MainSemialgebraicity.lean -/
