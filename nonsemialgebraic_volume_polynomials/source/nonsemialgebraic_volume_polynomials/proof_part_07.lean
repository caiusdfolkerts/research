module

public import nonsemialgebraic_volume_polynomials.proof_part_06

set_option Elab.async false

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Stack/RootCount.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Root-count characterizations of stack cells

For a strictly ordered finite stack, a point is on section `i` exactly when its height is
one of the section values and exactly `i` section values are below it. It is in sector `j`
exactly when its height is not a section value and exactly `j` section values are below it.
These descriptions identify stack cells with uniform polynomial shared-root formulas.
The order-theoretic statements allow any linearly ordered height type and include the empty
stack and both unbounded sectors.
-/

public section

namespace TauCeti

variable {X α : Type*} [LinearOrder α] {k : ℕ} {θ : Fin k → X → α}

/-- A section is characterized by membership in the finite set of section heights and the
number of section heights strictly below the point. Indices are counted from zero. -/
theorem mem_sectionSet_iff_mem_image_card_lt
    (i : Fin k) (z : X × α) (hθ : StrictMono fun l ↦ θ l z.1) :
    z ∈ sectionSet θ i ↔
      z.2 ∈ Finset.univ.image (fun l ↦ θ l z.1) ∧
        ((Finset.univ.image (fun l ↦ θ l z.1)).filter (· < z.2)).card = i.val := by
  first
  | classical
    have hcard (l : Fin k) :
        ((Finset.univ.image (fun m ↦ θ m z.1)).filter (· < θ l z.1)).card = l.val := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hθ.injective]
      simp only [hθ.lt_iff_lt]
      simpa only [Finset.filter_gt_eq_Iio] using Fin.card_Iio l
    simp only [mem_sectionSet]
    constructor
    · intro hi
      rw [← hi]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hcard i⟩
    · rintro ⟨ht, hc⟩
      obtain ⟨l, _, hl⟩ := Finset.mem_image.1 ht
      have hli : l = i := Fin.ext ((hcard l).symm.trans (hl ▸ hc))
      simpa only [hli] using hl

/-- A sector is characterized by avoiding the finite set of section heights and the
number of section heights strictly below the point. This includes the empty stack. -/
theorem mem_sectorSet_iff_notMem_image_card_lt
    (j : Fin (k + 1)) (z : X × α) (hθ : StrictMono fun l ↦ θ l z.1) :
    z ∈ sectorSet θ j ↔
      z.2 ∉ Finset.univ.image (fun l ↦ θ l z.1) ∧
        ((Finset.univ.image (fun l ↦ θ l z.1)).filter (· < z.2)).card = j.val := by
  first
  | classical
    have hcard : ((Finset.univ.image (fun l ↦ θ l z.1)).filter (· < z.2)).card =
        (Finset.univ.filter fun l ↦ θ l z.1 < z.2).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hθ.injective]
    rw [hcard, mem_sectorSet]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hlt (i : Fin k) : θ i z.1 < z.2 ↔ i.val < j.val := by
        constructor
        · intro h
          by_contra! h'
          exact (hhi i h').not_gt h
        · exact hlo i
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi
        rcases lt_or_ge i.castSucc j with hij | hij
        · exact (hlo i hij).ne hi
        · exact (hhi i hij).ne hi.symm
      · simp only [hlt, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ j.isLt)]
    · rintro ⟨hne, hc⟩
      have hlt (i : Fin k) : θ i z.1 < z.2 ↔ i.val < j.val := by
        rw [← hc]
        exact (Fin.lt_card_filter_univ_iff_apply_of_imp (fun l ↦ θ l z.1 < z.2)
          (fun l m hml hl ↦ (hθ.monotone hml).trans_lt hl)).symm
      refine ⟨fun i hi ↦ (hlt i).2 hi, fun i hi ↦ ?_⟩
      have hni : θ i z.1 ≠ z.2 := by
        intro h
        apply hne
        rw [← h]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact lt_of_le_of_ne (le_of_not_gt fun h ↦ hi.not_gt ((hlt i).1 h)) hni.symm

end TauCeti
end -- closes the original EOF section from source line 22
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Stack/RootCount.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/RealClosed/RootsBelow.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-! # Counting the roots below a point by a square substitution

Over an ordered real closed field, the roots of `p.comp (C t - X ^ 2)` are the square roots of
`t - r` for the roots `r ≤ t` of `p`. A root `r < t` contributes the two roots `±√(t - r)`, a root
at `t` contributes the single root `0`, and roots above `t` contribute nothing. So, for nonzero
`p`, the number of distinct roots of `p` below `t` is determined by the number of distinct roots
of `p.comp (C t - X ^ 2)` and whether `t` is a root of `p`. The underlying count of the square
roots of a single element `a`, namely two, one or none as `a` is positive, zero or negative, is
`Polynomial.card_nthRootsFinset_two`.

Since the coefficients of `p.comp (C t - X ^ 2)` are polynomials in `t` and in the coefficients
of `p`, this reduces counting the roots of `p` in `(-∞, t)` to counting all distinct roots of
another polynomial. It is used to describe the roots of a polynomial family below a moving point
by polynomial sign conditions.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Over an ordered real closed field, `a` has two square roots `±√a` when `0 < a`, the single
square root `0` when `a = 0`, and none when `a < 0`. -/
theorem card_nthRootsFinset_two (a : R) :
    (nthRootsFinset 2 a).card = if 0 < a then 2 else if a = 0 then 1 else 0 := by
  first
  | have hmem (y : R) : y ∈ nthRootsFinset 2 a ↔ y ^ 2 = a := mem_nthRootsFinset two_pos a
    rcases lt_trichotomy 0 a with h | rfl | h
    · obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.mp h.le
      have hs0 : s ≠ -s := by
        intro hs'
        have hs_zero : s = 0 := by linarith
        have : a = 0 := by rw [hs, hs_zero, mul_zero]
        exact h.ne' this
      have : nthRootsFinset 2 a = {s, -s} := by
        ext y
        rw [hmem, hs, sq, mul_self_eq_mul_self_iff, Finset.mem_insert, Finset.mem_singleton]
      rw [this, Finset.card_pair hs0]
      simp [h]
    · have : nthRootsFinset 2 (0 : R) = {0} := by
        ext y
        rw [hmem]
        simp
      simp [this]
    · have : nthRootsFinset 2 a = ∅ := by
        ext y
        simp only [hmem, Finset.notMem_empty, iff_false]
        nlinarith [sq_nonneg y]
      simp [this, h.not_gt, h.ne]

/-- **Roots below a point by a square substitution.** For nonzero `p`, every root of `p` below
`t` gives two distinct roots `±√(t - r)` of `p.comp (C t - X ^ 2)`, a root at `t` gives the root
`0`, and these are all of its roots. -/
theorem card_roots_toFinset_comp_C_sub_X_sq {p : R[X]} (hp : p ≠ 0) (t : R) :
    (p.comp (C t - X ^ 2)).roots.toFinset.card =
      2 * {r ∈ p.roots.toFinset | r < t}.card + if p.IsRoot t then 1 else 0 := by
  first
  | classical
    have hq : p.comp (C t - X ^ 2) ≠ 0 := by
      rw [Ne, comp_eq_zero_iff]
      rintro (h | ⟨-, h⟩)
      · exact hp h
      · simpa using congrArg (coeff · 2) h
    have hmem (y : R) : y ∈ (p.comp (C t - X ^ 2)).roots.toFinset ↔ p.IsRoot (t - y ^ 2) := by
      simp [mem_roots hq]
    -- Group the roots of the substituted polynomial by the root `t - y ^ 2` of `p` they come from.
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y => t - y ^ 2) (t := p.roots.toFinset)
      fun y hy => by simpa [mem_roots hp] using (hmem y).1 hy]
    -- The fiber over a root `r` consists of the square roots of `t - r`.
    have hfiber (r : R) (hr : r ∈ p.roots.toFinset) :
        {y ∈ (p.comp (C t - X ^ 2)).roots.toFinset | t - y ^ 2 = r}.card =
          (if r < t then 2 else 0) + if t = r then 1 else 0 := by
      have hr' : p.IsRoot r := by simpa [mem_roots hp] using hr
      have : {y ∈ (p.comp (C t - X ^ 2)).roots.toFinset | t - y ^ 2 = r} =
          nthRootsFinset 2 (t - r) := by
        ext y
        rw [Finset.mem_filter, hmem, mem_nthRootsFinset two_pos]
        constructor
        · rintro ⟨-, h⟩
          rw [← h, sub_sub_cancel]
        · intro h
          have h' : t - y ^ 2 = r := by rw [h, sub_sub_cancel]
          exact ⟨h' ▸ hr', h'⟩
      rw [this, card_nthRootsFinset_two]
      simp only [sub_pos, sub_eq_zero]
      rcases lt_trichotomy r t with h | h | h
      · simp [h, h.ne']
      · simp [h]
      · simp [h.not_gt, h.ne]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, mul_comm _ 2, Finset.sum_ite_eq]
    simp [mem_roots hp]

end Polynomial
end -- closes the original EOF section from source line 27
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/RealClosed/RootsBelow.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/MvPolynomial/Rename.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Renaming variables, and discarding the ones outside the range

Renaming the variables of a multivariable polynomial along an equivalence `e : σ ≃ τ` is a
ring equivalence. Mathlib's `RingHomInvPair.of_ringEquiv` and
`RingHomInvPair.of_ringEquiv_symm` are deliberately not instances, so this file registers them
for `MvPolynomial.renameEquiv`. This lets semilinear equivalences over variable renaming be used
and inverted without requiring downstream local instances.

Injective variable renaming reindexes the native coefficient vector along the induced embedding
of exponent vectors.

Along an injective renaming `f : σ → τ`, Mathlib's `MvPolynomial.killCompl` sets the variables
outside the range of `f` to zero. When exactly one variable `X a` is discarded, the polynomials
it kills are exactly the multiples of `X a`.

## Main definitions

* `TauCeti.renameRingHomInvPair`: variable renaming and its inverse form a `RingHomInvPair`.
* `TauCeti.renameRingHomInvPairSymm`: the same inverse pair in the reverse direction.

## Main results

* `MvPolynomial.coeff_rename_eq_embDomain`: injective renaming embeds the coefficient vector
  along the induced map of exponents.
* `MvPolynomial.killCompl_X_of_notMem_range`: a variable outside the range of an injective
  renaming is killed by `killCompl`.
* `MvPolynomial.killCompl_eq_zero_iff_X_dvd`: when the range of the renaming is the complement of
  a single variable `X a`, discarding that variable kills exactly the multiples of `X a`.
* `Polynomial.map_eval_map_rename`: for a polynomial family with coefficients in `MvPolynomial`,
  specializing after renaming the parameters along `f` is specializing at the composite point.
-/

public section

namespace MvPolynomial

variable {R σ τ : Type*} [CommSemiring R]

/-- Injective variable renaming reindexes the native coefficient vector by the induced
embedding of exponent vectors. -/
theorem coeff_rename_eq_embDomain (p : MvPolynomial σ R) {f : σ → τ}
    (hf : Function.Injective f) :
    AddMonoidAlgebra.coeff (rename f p) =
      (AddMonoidAlgebra.coeff p).embDomain
        ⟨Finsupp.mapDomain f, Finsupp.mapDomain_injective hf⟩ := by
  first
  | classical
    let e : (σ →₀ ℕ) ↪ (τ →₀ ℕ) :=
      ⟨Finsupp.mapDomain f, Finsupp.mapDomain_injective hf⟩
    ext d
    by_cases hd : ∃ a, e a = d
    · obtain ⟨a, rfl⟩ := hd
      rw [Finsupp.embDomain_apply_self]
      -- Since `MvPolynomial` abbreviates `AddMonoidAlgebra`, `.coeff` is its native coefficient
      -- evaluation, and `e a` reduces to `a.mapDomain f`. Expose this form to apply
      -- `coeff_rename_embDomain`.
      change (rename f p).coeff (a.mapDomain f) = p.coeff a
      simpa only [Finsupp.embDomain_eq_mapDomain, Function.Embedding.coeFn_mk] using
        coeff_rename_embDomain ⟨f, hf⟩ p a
    · rw [Finsupp.embDomain_of_notMem_range e _ d hd]
      exact coeff_rename_eq_zero f p d (fun a ha ↦ (hd ⟨a, ha⟩).elim)

variable {σ τ R : Type*} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f) {a : τ}

/-- A variable outside the range of an injective renaming is killed by `killCompl`. -/
@[simp]
theorem killCompl_X_of_notMem_range (ha : a ∉ Set.range f) :
    killCompl (R := R) hf (X a) = 0 := by
  first
  | rw [X]
    exact killCompl_monomial_eq_zero_of_notMem_range hf (s := Finsupp.single a 1) 1
      (a := a) (by simp) ha

/-- When the range of an injective renaming is the complement of a single variable `X a`,
discarding the variables outside the range kills exactly the multiples of `X a`. -/
theorem killCompl_eq_zero_iff_X_dvd (ha : Set.range f = {a}ᶜ) (p : MvPolynomial τ R) :
    killCompl hf p = 0 ↔ X a ∣ p := by
  first
  | have hna : a ∉ Set.range f := by simp [ha]
    constructor
    · intro h
      rw [X_dvd_iff_modMonomial_eq_zero]
      refine MvPolynomial.ext _ _ fun m => ?_
      rcases Nat.eq_zero_or_pos (m a) with hm | hm
      · -- A monomial avoiding `a` is renamed from a monomial in the source variables.
        have hsub : ↑m.support ⊆ Set.range f := by
          intro x hx
          rw [ha]
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          rintro rfl
          exact (Finsupp.mem_support_iff.mp hx) hm
        have hmd : Finsupp.mapDomain f (Finsupp.comapDomain f m hf.injOn) = m :=
          m.mapDomain_comapDomain f hf hsub
        rw [coeff_modMonomial_of_not_le _ (by rw [Finsupp.single_le_iff]; omega), ← hmd,
          ← coeff_killCompl hf, h]
        simp
      · rw [coeff_modMonomial_of_le _ (by rw [Finsupp.single_le_iff]; omega)]
        simp
    · rintro ⟨q, rfl⟩
      rw [map_mul, killCompl_X_of_notMem_range hf hna, zero_mul]

end MvPolynomial

namespace Polynomial

/-- Renaming the parameters of a polynomial family `P : (MvPolynomial σ R)[X]` along `f` and then
specializing them at `y` is specializing `P` at `y ∘ f`. -/
theorem map_eval_map_rename {σ τ R : Type*} [CommSemiring R] (f : σ → τ)
    (P : (MvPolynomial σ R)[X]) (y : τ → R) :
    (P.map (MvPolynomial.rename (R := R) f).toRingHom).map (MvPolynomial.eval y) =
      P.map (MvPolynomial.eval (y ∘ f)) := by
  first
  | rw [Polynomial.map_map]
    congr 1
    ext <;> simp

end Polynomial

namespace TauCeti

variable {σ τ : Type*} (R : Type*) [CommSemiring R]

/-- A polynomial variable-renaming ring equivalence and its inverse form a
`RingHomInvPair`. -/
noncomputable instance renameRingHomInvPair (e : σ ≃ τ) :
    RingHomInvPair
      ((MvPolynomial.renameEquiv R e).toRingEquiv :
        MvPolynomial σ R →+* MvPolynomial τ R)
      ((MvPolynomial.renameEquiv R e).toRingEquiv.symm :
        MvPolynomial τ R →+* MvPolynomial σ R) :=
  RingHomInvPair.of_ringEquiv (MvPolynomial.renameEquiv R e).toRingEquiv

/-- The inverse polynomial variable-renaming ring equivalence and the forward equivalence form a
`RingHomInvPair`. -/
noncomputable instance renameRingHomInvPairSymm (e : σ ≃ τ) :
    RingHomInvPair
      ((MvPolynomial.renameEquiv R e).toRingEquiv.symm :
        MvPolynomial τ R →+* MvPolynomial σ R)
      ((MvPolynomial.renameEquiv R e).toRingEquiv :
        MvPolynomial σ R →+* MvPolynomial τ R) :=
  RingHomInvPair.of_ringEquiv_symm (MvPolynomial.renameEquiv R e).toRingEquiv

end TauCeti
end -- closes the original EOF section from source line 46
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/MvPolynomial/Rename.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Eval/OneSided.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-! # One-sided polynomial signs

The first nonzero formal derivative determines a polynomial's sign immediately
to the right of a point. To the left, the parity of its root multiplicity
supplies the additional sign. These algebraic signs allow endpoint root-count
formulas to include multiple roots without choosing nearby evaluation points.

Both signs are zero for the zero polynomial. Over any ordered field they agree
with evaluation on sufficiently small open intervals on the appropriate side.
No completeness or Archimedean assumption is needed. The two signs agree exactly when the root
multiplicity is even, so a nonzero polynomial changes sign at a point exactly when its root
multiplicity there is odd.

In characteristic zero, the one-sided signs of the derivative at `a` are those of the increment
`p - p(a)` on the right and their negatives on the left. In particular, at a root the
derivative has the sign of `p` immediately to the right of the root and the opposite sign
immediately to the left.

## Main definitions

* `Polynomial.derivSignRight p a`: the sign of the first nonzero derivative of `p` at `a`.
* `Polynomial.derivSignLeft p a`: the parity-corrected left-hand sign of `p` at `a`.

## Implementation notes

Mathlib defines the real right-hand sign `Polynomial.signRight x p` analytically, as the eventual
sign of evaluation along `𝓝[>] x`. The signs here are algebraic and need only a commutative ring
with a linear order, so they remain separate. Over `ℝ`, the two right-hand signs agree by
`Polynomial.derivSignRight_eq_signRight` in `TauCeti.Analysis.Polynomial.SignRight`.

## References

S. Basu, R. Pollack, and M.-F. Roy,
*Algorithms in Real Algebraic Geometry*, second edition, Chapters 2 and 10.
-/

public section

open Polynomial SignType Set Topology

namespace Polynomial

section Definitions

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- The right-hand sign, computed from the derivative at the root multiplicity.
For a nonzero polynomial over an ordered field this is its first nonzero derivative.
The zero polynomial has sign zero. -/
noncomputable def derivSignRight (p : R[X]) (a : R) : SignType :=
  p.derivativeSign a (p.rootMultiplicity a)

/-- The left-hand sign is the right-hand sign corrected by multiplicity parity. -/
noncomputable def derivSignLeft (p : R[X]) (a : R) : SignType :=
  (-1) ^ p.rootMultiplicity a * p.derivSignRight a

/-- The derivative formula for the right-hand sign. -/
theorem derivSignRight_def (p : R[X]) (a : R) :
    p.derivSignRight a = sign ((derivative^[p.rootMultiplicity a] p).eval a) :=
  derivativeSign_def p a _

/-- The parity formula for the left-hand sign. -/
theorem derivSignLeft_def (p : R[X]) (a : R) :
    p.derivSignLeft a = (-1) ^ p.rootMultiplicity a * p.derivSignRight a := (rfl)

@[simp]
theorem derivSignRight_zero (a : R) : (0 : R[X]).derivSignRight a = 0 := by
  first
  | simp [derivSignRight_def]

@[simp]
theorem derivSignLeft_zero (a : R) : (0 : R[X]).derivSignLeft a = 0 := by
  first
  | simp [derivSignLeft_def]

@[simp]
theorem derivSignRight_C (c a : R) : (C c).derivSignRight a = sign c := by
  first
  | simp [derivSignRight_def]

@[simp]
theorem derivSignLeft_C (c a : R) : (C c).derivSignLeft a = sign c := by
  first
  | simp [derivSignLeft_def]

section One

variable [ZeroLEOneClass R] [NeZero (1 : R)]

@[simp]
theorem derivSignRight_one (a : R) : (1 : R[X]).derivSignRight a = 1 := by
  first
  | simpa [sign_pos zero_lt_one] using derivSignRight_C (1 : R) a

@[simp]
theorem derivSignLeft_one (a : R) : (1 : R[X]).derivSignLeft a = 1 := by
  first
  | simpa [sign_pos zero_lt_one] using derivSignLeft_C (1 : R) a

end One

/-- Away from a root, the right-hand sign is the sign of the value itself. -/
theorem derivSignRight_eq_sign_eval (p : R[X]) {a : R} (ha : p.eval a ≠ 0) :
    p.derivSignRight a = sign (p.eval a) := by
  first
  | simp [derivSignRight_def, rootMultiplicity_eq_zero ha]

/-- Away from a root, the left-hand sign is also the sign of the value. -/
theorem derivSignLeft_eq_sign_eval (p : R[X]) {a : R} (ha : p.eval a ≠ 0) :
    p.derivSignLeft a = sign (p.eval a) := by
  first
  | simp [derivSignLeft_def, rootMultiplicity_eq_zero ha, derivSignRight_eq_sign_eval p ha]

/-- Adding a multiple of a higher power of `X - C a` leaves the right-hand sign at `a` of a
nonzero polynomial unchanged. -/
theorem derivSignRight_add_eq_left_of_dvd {p q : R[X]} {a : R} (hp : p ≠ 0)
    (hq : (X - C a) ^ (p.rootMultiplicity a + 1) ∣ q) :
    (p + q).derivSignRight a = p.derivSignRight a := by
  first
  | have hq0 : (derivative^[p.rootMultiplicity a] q).eval a = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      exact isRoot_iterate_derivative_of_lt_rootMultiplicity
        (Nat.lt_of_succ_le ((le_rootMultiplicity_iff hq0).mpr hq))
    rw [derivSignRight_def, derivSignRight_def, rootMultiplicity_add_eq_left_of_dvd hp hq,
      iterate_map_add derivative, eval_add, hq0, add_zero]

/-- Adding a multiple of a higher power of `X - C a` leaves the left-hand sign at `a` of a
nonzero polynomial unchanged. -/
theorem derivSignLeft_add_eq_left_of_dvd {p q : R[X]} {a : R} (hp : p ≠ 0)
    (hq : (X - C a) ^ (p.rootMultiplicity a + 1) ∣ q) :
    (p + q).derivSignLeft a = p.derivSignLeft a := by
  first
  | rw [derivSignLeft_def, derivSignLeft_def, rootMultiplicity_add_eq_left_of_dvd hp hq,
      derivSignRight_add_eq_left_of_dvd hp hq]

end Definitions

section Transport

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Strictly monotone ring embeddings preserve right-hand signs. -/
@[simp]
theorem derivSignRight_map {S : Type*} [CommRing S] [LinearOrder S]
    (p : R[X]) (f : R →+* S) (hf : StrictMono f) (a : R) :
    (p.map f).derivSignRight (f a) = p.derivSignRight a := by
  first
  | rw [derivSignRight_def, derivSignRight_def, ← eq_rootMultiplicity_map hf.injective,
      iterate_derivative_map]
    exact sign_eval_map _ f hf a

/-- Strictly monotone ring embeddings preserve left-hand signs. -/
@[simp]
theorem derivSignLeft_map {S : Type*} [CommRing S] [LinearOrder S]
    (p : R[X]) (f : R →+* S) (hf : StrictMono f) (a : R) :
    (p.map f).derivSignLeft (f a) = p.derivSignLeft a := by
  first
  | rw [derivSignLeft_def, derivSignLeft_def, ← eq_rootMultiplicity_map hf.injective,
      derivSignRight_map p f hf]

end Transport

section Neg

variable {R : Type*} [CommRing R] [LinearOrder R] [AddLeftMono R]

/-- Negation reverses the right-hand sign. -/
@[simp]
theorem derivSignRight_neg (p : R[X]) (a : R) :
    (-p).derivSignRight a = -p.derivSignRight a := by
  first
  | simp only [derivSignRight_def, rootMultiplicity_eq_natTrailingDegree, neg_comp,
      natTrailingDegree_neg, iterate_derivative_neg, eval_neg, Left.sign_neg]

/-- Negation reverses the left-hand sign. -/
@[simp]
theorem derivSignLeft_neg (p : R[X]) (a : R) :
    (-p).derivSignLeft a = -p.derivSignLeft a := by
  first
  | simp only [derivSignLeft_def, rootMultiplicity_eq_natTrailingDegree, neg_comp,
      natTrailingDegree_neg, derivSignRight_neg, mul_neg]

end Neg

section Derivative

variable {R : Type*} [CommRing R] [LinearOrder R] [NoZeroDivisors R] [CharZero R]

/-- At a root, the derivative has the right-hand sign of the polynomial. -/
theorem derivSignRight_derivative_of_isRoot {p : R[X]} {a : R} (ha : p.IsRoot a) :
    p.derivative.derivSignRight a = p.derivSignRight a := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
    rw [derivSignRight, derivSignRight, derivative_rootMultiplicity_of_root ha,
      derivativeSign_derivative, Nat.sub_add_cancel hm]

/-- At a root, the derivative has the opposite of the left-hand sign of the polynomial. -/
theorem derivSignLeft_derivative_of_isRoot {p : R[X]} {a : R} (ha : p.IsRoot a) :
    p.derivative.derivSignLeft a = -p.derivSignLeft a := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [derivSignLeft_def, derivSignLeft_def, derivSignRight_derivative_of_isRoot ha,
      derivative_rootMultiplicity_of_root ha, hk]
    simp [pow_succ]

/-- At any point `a`, the right-hand sign of the derivative equals the right-hand sign of the
increment `p - C (p.eval a)`. Over an ordered field this is the sign of `p(x) - p(a)` just to the
right of `a`; see `exists_sign_eval_derivative`. -/
theorem derivSignRight_derivative (p : R[X]) (a : R) :
    p.derivative.derivSignRight a = (p - C (p.eval a)).derivSignRight a := by
  first
  | have h := derivSignRight_derivative_of_isRoot (p := p - C (p.eval a)) (a := a) (by simp)
    rwa [derivative_sub, derivative_C, sub_zero] at h

/-- At any point `a`, the left-hand sign of the derivative equals the negative of the left-hand
sign of the increment `p - C (p.eval a)`. Over an ordered field this is the opposite of the sign
of `p(x) - p(a)` just to the left of `a`; see `exists_sign_eval_derivative`. -/
theorem derivSignLeft_derivative (p : R[X]) (a : R) :
    p.derivative.derivSignLeft a = -(p - C (p.eval a)).derivSignLeft a := by
  first
  | have h := derivSignLeft_derivative_of_isRoot (p := p - C (p.eval a)) (a := a) (by simp)
    rwa [derivative_sub, derivative_C, sub_zero] at h

end Derivative

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Removing the full root factor gives the same sign as the first nonzero derivative. -/
theorem derivSignRight_eq_sign_eval_divByMonic (p : R[X]) (a : R) :
    p.derivSignRight a = sign ((p /ₘ (X - C a) ^ p.rootMultiplicity a).eval a) := by
  first
  | rw [derivSignRight_def, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul, sign_mul,
      sign_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), one_mul]

/-- A one-sided sign vanishes exactly when the polynomial is zero. -/
@[simp]
theorem derivSignRight_eq_zero_iff (p : R[X]) (a : R) : p.derivSignRight a = 0 ↔ p = 0 := by
  first
  | constructor
    · intro h
      by_contra hp
      rw [derivSignRight_eq_sign_eval_divByMonic, sign_eq_zero_iff] at h
      exact eval_divByMonic_pow_rootMultiplicity_ne_zero a hp h
    · rintro rfl
      simp

@[simp]
theorem derivSignLeft_eq_zero_iff (p : R[X]) (a : R) : p.derivSignLeft a = 0 ↔ p = 0 := by
  first
  | rw [derivSignLeft_def, mul_eq_zero]
    simp

/-- A nonzero polynomial does not vanish where it has its right-hand sign. -/
theorem eval_ne_zero_of_sign_eq_derivSignRight {p : R[X]} (hp : p ≠ 0) {a x : R}
    (h : sign (p.eval x) = p.derivSignRight a) : p.eval x ≠ 0 := fun h0 => by
  rw [h0, sign_zero, eq_comm, derivSignRight_eq_zero_iff] at h
  exact hp h

/-- A nonzero polynomial does not vanish where it has its left-hand sign. -/
theorem eval_ne_zero_of_sign_eq_derivSignLeft {p : R[X]} (hp : p ≠ 0) {a x : R}
    (h : sign (p.eval x) = p.derivSignLeft a) : p.eval x ≠ 0 := fun h0 => by
  rw [h0, sign_zero, eq_comm, derivSignLeft_eq_zero_iff] at h
  exact hp h

omit [IsStrictOrderedRing R] in
/-- An even root multiplicity gives equal signs on the two sides. -/
theorem derivSignLeft_eq_derivSignRight_of_even (p : R[X]) (a : R)
    (h : Even (p.rootMultiplicity a)) : p.derivSignLeft a = p.derivSignRight a := by
  first
  | rw [derivSignLeft_def, h.neg_one_pow, one_mul]

omit [IsStrictOrderedRing R] in
/-- An odd root multiplicity gives opposite signs on the two sides. -/
theorem derivSignLeft_eq_neg_derivSignRight_of_odd (p : R[X]) (a : R)
    (h : Odd (p.rootMultiplicity a)) : p.derivSignLeft a = -p.derivSignRight a := by
  first
  | rw [derivSignLeft_def, h.neg_one_pow, neg_one_mul]

/-- The one-sided signs agree exactly when the root multiplicity is even. This includes the zero
polynomial, whose one-sided signs are both zero. -/
@[simp]
theorem derivSignLeft_eq_derivSignRight_iff (p : R[X]) (a : R) :
    p.derivSignLeft a = p.derivSignRight a ↔ Even (p.rootMultiplicity a) := by
  first
  | rcases Nat.even_or_odd (p.rootMultiplicity a) with h | h
    · simp [derivSignLeft_eq_derivSignRight_of_even p a h, h]
    by_cases hp : p = 0
    · simp [hp] at h
    rw [derivSignLeft_eq_neg_derivSignRight_of_odd p a h, iff_false_intro (Nat.not_even_iff_odd.2 h),
      iff_false, eq_comm, SignType.self_eq_neg_iff]
    simpa using hp

/-- For a nonzero polynomial, the one-sided signs are opposite exactly when the root multiplicity
is odd. -/
@[simp]
theorem derivSignLeft_eq_neg_derivSignRight_iff {p : R[X]} (hp : p ≠ 0) (a : R) :
    p.derivSignLeft a = -p.derivSignRight a ↔ Odd (p.rootMultiplicity a) := by
  first
  | rcases Nat.even_or_odd (p.rootMultiplicity a) with h | h
    · rw [derivSignLeft_eq_derivSignRight_of_even p a h,
        iff_false_intro (Nat.not_odd_iff_even.2 h), iff_false, SignType.self_eq_neg_iff]
      simpa using hp
    · simp [derivSignLeft_eq_neg_derivSignRight_of_odd p a h, h]

/-- Multiplication multiplies right-hand signs, including when a factor is zero. -/
@[simp]
theorem derivSignRight_mul (p q : R[X]) (a : R) :
    (p * q).derivSignRight a = p.derivSignRight a * q.derivSignRight a := by
  first
  | simp only [derivSignRight_eq_sign_eval_divByMonic, eval_divByMonic_eq_trailingCoeff_comp,
      mul_comp, trailingCoeff_mul, sign_mul]

/-- Multiplication multiplies left-hand signs, including when a factor is zero. -/
@[simp]
theorem derivSignLeft_mul (p q : R[X]) (a : R) :
    (p * q).derivSignLeft a = p.derivSignLeft a * q.derivSignLeft a := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    simp only [derivSignLeft_def, rootMultiplicity_mul (mul_ne_zero hp hq), pow_add,
      derivSignRight_mul]
    ac_rfl

/-- Powers raise the right-hand sign to the same power, with the convention `0^0 = 1`. -/
@[simp]
theorem derivSignRight_pow (p : R[X]) (a : R) (n : ℕ) :
    (p ^ n).derivSignRight a = p.derivSignRight a ^ n := by
  first
  | induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih]

/-- Powers raise the left-hand sign to the same power, with the convention `0^0 = 1`. -/
@[simp]
theorem derivSignLeft_pow (p : R[X]) (a : R) (n : ℕ) :
    (p ^ n).derivSignLeft a = p.derivSignLeft a ^ n := by
  first
  | induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih]

end OrderedRing

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The algebraic one-sided signs are realized on intervals immediately to the
left and right, including at multiple roots and for the zero polynomial. -/
theorem exists_derivSignLeft_derivSignRight (p : R[X]) (a : R) :
    ∃ l u, l < a ∧ a < u ∧
      (∀ x ∈ Ioo l a, sign (p.eval x) = p.derivSignLeft a) ∧
      (∀ x ∈ Ioo a u, sign (p.eval x) = p.derivSignRight a) := by
  first
  | by_cases hp : p = 0
    · subst p
      exact ⟨a - 1, a + 1, by simp, by simp, by simp, by simp⟩
    -- Use the order topology only to choose a root-free interval for the cofactor.
    let : TopologicalSpace R := Preorder.topology R
    let : OrderTopology R := ⟨rfl⟩
    let q := p /ₘ (X - C a) ^ p.rootMultiplicity a
    have hq : q.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hp
    have hc : ContinuousAt (fun x : R => sign (q.eval x)) a :=
      (continuousAt_sign_of_ne_zero hq).comp (x := a) q.continuousAt
    have he : ∀ᶠ x in nhds a, sign (q.eval x) = sign (q.eval a) :=
      hc.eventually ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
    obtain ⟨l, u, ⟨hla, hau⟩, hlu⟩ := he.exists_Ioo_subset
    have hs : sign (q.eval a) = p.derivSignRight a :=
      (derivSignRight_eq_sign_eval_divByMonic p a).symm
    have hf (x : R) : sign (p.eval x) =
        sign (x - a) ^ p.rootMultiplicity a * sign (q.eval x) := by
      conv_lhs => rw [← p.pow_mul_divByMonic_rootMultiplicity_eq a]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sign_mul, sign_pow, q]
    refine ⟨l, u, hla, hau, ?_, ?_⟩
    · intro x hx
      rw [hf, sign_neg (sub_neg.mpr hx.2), hlu ⟨hx.1, hx.2.trans hau⟩, hs,
        derivSignLeft_def]
    · intro x hx
      rw [hf, sign_pos (sub_pos.mpr hx.1), one_pow, one_mul,
        hlu ⟨hla.trans hx.1, hx.2⟩, hs]

/-- A nonzero polynomial changes sign at `a` exactly when its root multiplicity at `a` is odd:
its signs immediately to the left of `a` are the negatives of those immediately to the right. -/
theorem odd_rootMultiplicity_iff_exists_sign_eval_eq_neg {p : R[X]} (hp : p ≠ 0) (a : R) :
    Odd (p.rootMultiplicity a) ↔ ∃ l u, l < a ∧ a < u ∧
      ∀ x ∈ Ioo l a, ∀ y ∈ Ioo a u, sign (p.eval x) = -sign (p.eval y) := by
  first
  | obtain ⟨l, u, hl, hu, hL, hR⟩ := p.exists_derivSignLeft_derivSignRight a
    rw [← derivSignLeft_eq_neg_derivSignRight_iff hp]
    constructor
    · intro h
      exact ⟨l, u, hl, hu, fun x hx y hy => by rw [hL x hx, hR y hy, h]⟩
    · rintro ⟨l', u', hl', hu', h⟩
      obtain ⟨x, hx, hxa⟩ := exists_between (max_lt hl hl')
      obtain ⟨y, hay, hy⟩ := exists_between (lt_min hu hu')
      rw [← hL x ⟨(le_max_left _ _).trans_lt hx, hxa⟩, ← hR y ⟨hay, hy.trans_le (min_le_left _ _)⟩]
      exact h x ⟨(le_max_right _ _).trans_lt hx, hxa⟩ y ⟨hay, hy.trans_le (min_le_right _ _)⟩

/-- Immediately to the right of a point `a`, the derivative has the sign of `p(x) - p(a)`, and
immediately to the left it has the opposite sign. This includes points where `p - p(a)` has a
multiple root, and constant polynomials. -/
theorem exists_sign_eval_derivative (p : R[X]) (a : R) :
    ∃ l u, l < a ∧ a < u ∧
      (∀ x ∈ Ioo l a, sign (p.derivative.eval x) = -sign (p.eval x - p.eval a)) ∧
      (∀ x ∈ Ioo a u, sign (p.derivative.eval x) = sign (p.eval x - p.eval a)) := by
  first
  | obtain ⟨l₁, u₁, hl₁, hu₁, hL₁, hR₁⟩ := p.derivative.exists_derivSignLeft_derivSignRight a
    obtain ⟨l₂, u₂, hl₂, hu₂, hL₂, hR₂⟩ := (p - C (p.eval a)).exists_derivSignLeft_derivSignRight a
    refine ⟨max l₁ l₂, min u₁ u₂, max_lt hl₁ hl₂, lt_min hu₁ hu₂, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hL₁ x ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩, derivSignLeft_derivative,
        ← hL₂ x ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩, eval_sub, eval_C]
    · rw [hR₁ x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩, derivSignRight_derivative,
        ← hR₂ x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩, eval_sub, eval_C]

end OrderedField

end Polynomial

namespace List

open Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A uniform interval immediately to the right of `a` on which every polynomial of a list
has its right-hand sign at `a`. -/
theorem exists_signs_right (cs : List R[X]) (a : R) :
    ∃ u, a < u ∧ ∀ p ∈ cs, ∀ x ∈ Ioo a u, sign (p.eval x) = p.derivSignRight a := by
  first
    -- Use the order topology only to combine the finitely many right-hand intervals.
  | let : TopologicalSpace R := Preorder.topology R
    let : OrderTopology R := ⟨rfl⟩
    have he : ∀ᶠ x in 𝓝[>] a, ∀ p ∈ cs, sign (p.eval x) = p.derivSignRight a := by
      refine cs.finite_toSet.eventually_all.mpr fun p _ => ?_
      obtain ⟨-, u, -, hau, -, hu⟩ := p.exists_derivSignLeft_derivSignRight a
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT hau) hu
    obtain ⟨u, hau, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    exact ⟨u, hau, fun p hp x hx => hu hx p hp⟩

/-- A uniform interval immediately to the left of `a` on which every polynomial of a list
has its left-hand sign at `a`. -/
theorem exists_signs_left (cs : List R[X]) (a : R) :
    ∃ l, l < a ∧ ∀ p ∈ cs, ∀ x ∈ Ioo l a, sign (p.eval x) = p.derivSignLeft a := by
  first
    -- Use the order topology only to combine the finitely many left-hand intervals.
  | let : TopologicalSpace R := Preorder.topology R
    let : OrderTopology R := ⟨rfl⟩
    have he : ∀ᶠ x in 𝓝[<] a, ∀ p ∈ cs, sign (p.eval x) = p.derivSignLeft a := by
      refine cs.finite_toSet.eventually_all.mpr fun p _ => ?_
      obtain ⟨l, -, hla, -, hl, -⟩ := p.exists_derivSignLeft_derivSignRight a
      exact Filter.mem_of_superset (Ioo_mem_nhdsLT hla) hl
    obtain ⟨l, hla, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
    exact ⟨l, hla, fun p hp x hx => hl hx p hp⟩

end List
end -- closes the original EOF section from source line 53
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Eval/OneSided.lean -/

/- BEGIN SOURCE: TauCeti/Data/Finset/Jumps.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Summing finitely many jumps on an ordered interval

A function into an additive commutative group, constant between finitely many events, has total
change equal to the sum of its local changes. This is the finite telescoping
step in the signed Sturm theorem; it uses no topology or completeness.
-/

public section

namespace Finset

open Set

variable {R : Type*} [LinearOrder R] [DenselyOrdered R]

/-- Choose a point to the right of an event, before all later events and a given bound. -/
theorem exists_right_gap (S : Finset R) {r b : R} (hrb : r < b) :
    ∃ c, r < c ∧ c < b ∧ ∀ x ∈ S, r < x → c < x := by
  first
  | classical
    by_cases h : ∃ y ∈ S, r < y
    · obtain ⟨y, _, hry, hy⟩ := S.exists_next_right h
      obtain ⟨c, hrc, hcyb⟩ := exists_between (lt_min hry hrb)
      exact ⟨c, hrc, hcyb.trans_le (min_le_right _ _),
        fun x hx hrx => (hcyb.trans_le (min_le_left _ _)).trans_le (hy x hx hrx)⟩
    · obtain ⟨c, hrc, hcb⟩ := exists_between hrb
      exact ⟨c, hrc, hcb, fun x hx hrx => (h ⟨x, hx, hrx⟩).elim⟩

/-- Choose a point to the left of an event, after all earlier events and a given bound. -/
theorem exists_left_gap (S : Finset R) {a r : R} (har : a < r) :
    ∃ c, a < c ∧ c < r ∧ ∀ x ∈ S, x < r → x < c := by
  first
  | obtain ⟨c, hcr, hac, hc⟩ := exists_right_gap (R := OrderDual R) S (r := r) (b := a) har
    exact ⟨c, hac, hcr, hc⟩

/-- Local changes at isolated events sum to the total change between two
points outside the event set. -/
theorem sum_jumps {G : Type*} [AddCommGroup G] (S : Finset R) (V w : R → G)
    {a₀ b₀ : R}
    (hconst : ∀ a b, a₀ ≤ a → b ≤ b₀ → a < b → (∀ x ∈ S, x ∉ Set.Icc a b) → V a = V b)
    (hjump : ∀ a r b, a₀ ≤ a → b ≤ b₀ → a < r → r < b → r ∈ S →
      (∀ x ∈ S, x ∈ Set.Icc a b → x = r) → V a - V b = w r)
    (hab : a₀ < b₀) (ha : a₀ ∉ S) (hb : b₀ ∉ S) :
    V a₀ - V b₀ = ∑ x ∈ S.filter (fun x => a₀ < x ∧ x < b₀), w x := by
  first
  | classical
    -- Induct on the number of events inside the interval. Isolate the first event,
    -- account for its jump, and apply the induction hypothesis to the remaining interval.
    have aux (a b : R) (haa : a₀ ≤ a) (hbb : b ≤ b₀)
        (hab : a < b) (ha : a ∉ S) (hb : b ∉ S) :
        V a - V b = ∑ x ∈ S.filter (fun x => a < x ∧ x < b), w x := by
      induction hn : (S.filter (fun x => a < x ∧ x < b)).card using Nat.strong_induction_on
          generalizing a b with
      | h n ih =>
        set T := S.filter (fun x => a < x ∧ x < b)
        by_cases hT : T.Nonempty
        · let r := T.min' hT
          have hrT : r ∈ T := Finset.min'_mem T hT
          obtain ⟨hrS, har, hrb⟩ := Finset.mem_filter.mp hrT
          obtain ⟨c, hrc, hcb, hc⟩ := exists_right_gap S hrb
          have hcS : c ∉ S := fun hcS => (hc c hcS hrc).false
          have hsingle : ∀ x ∈ S, x ∈ Set.Icc a c → x = r := by
            intro x hx haxc
            have hax : a < x := haxc.1.lt_of_ne (by rintro rfl; exact ha hx)
            have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx, hax, haxc.2.trans_lt hcb⟩
            have hrx : r ≤ x := Finset.min'_le T x hxT
            by_contra hne
            have hrcx := hc x hx (hrx.lt_of_ne (Ne.symm hne))
            exact hrcx.not_ge haxc.2
          let U := S.filter (fun x => c < x ∧ x < b)
          have hrU : r ∉ U := by
            simp only [U, Finset.mem_filter]
            rintro ⟨_, hcr, _⟩
            exact hcr.not_gt hrc
          have hTU : T = insert r U := by
            ext x
            constructor
            · intro hx
              obtain ⟨hxS, hax, hxb⟩ := Finset.mem_filter.mp hx
              by_cases hxr : x = r
              · exact Finset.mem_insert.mpr (Or.inl hxr)
              · apply Finset.mem_insert.mpr
                right
                refine Finset.mem_filter.mpr ⟨hxS, ?_, hxb⟩
                by_contra! hxc
                exact hxr (hsingle x hxS ⟨hax.le, hxc⟩)
            · intro hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hrT
              · obtain ⟨hxS, hcx, hxb⟩ := Finset.mem_filter.mp hx
                exact Finset.mem_filter.mpr ⟨hxS, har.trans (hrc.trans hcx), hxb⟩
          have hcard : U.card < n := by
            have heq : T.card = U.card + 1 := by rw [hTU, Finset.card_insert_of_notMem hrU]
            omega
          have hlocal := hjump a r c haa (hcb.le.trans hbb) har hrc hrS hsingle
          have hrest : V c - V b = ∑ x ∈ U, w x :=
            ih U.card hcard c b (haa.trans (har.trans hrc).le) hbb hcb hcS hb rfl
          rw [hTU, Finset.sum_insert hrU]
          calc
            V a - V b = (V a - V c) + (V c - V b) := by abel
            _ = w r + ∑ x ∈ U, w x := by rw [hlocal, hrest]
        · have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
          have hno : ∀ x ∈ S, x ∉ Set.Icc a b := by
            intro x hx hxab
            have hax : a < x := hxab.1.lt_of_ne (by rintro rfl; exact ha hx)
            have hxb : x < b := hxab.2.lt_of_ne (by rintro rfl; exact hb hx)
            have : x ∈ T := Finset.mem_filter.mpr ⟨hx, hax, hxb⟩
            simp [hT0] at this
          simp [hT0, hconst a b haa hbb hab hno]
    exact aux a₀ b₀ le_rfl le_rfl hab ha hb

end Finset
end -- closes the original EOF section from source line 20
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/Finset/Jumps.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/RealClosed/Sign.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Polynomial signs between roots in a real closed field

Signs are constant on root-free intervals. Up to the next root on either side of a point,
a polynomial has the algebraic one-sided signs `derivSignLeft` and `derivSignRight` of that point.
Consequently a polynomial changes sign across an isolated root exactly when the root has odd
multiplicity, and at a simple root the signs on either side are determined by the sign of the
derivative. Between two nonroots, the change of sign is the sum of the jumps
`derivSignRight - derivSignLeft` of the one-sided signs at the roots in between.

## References

S. Basu, R. Pollack, and M.-F. Roy,
*Algorithms in Real Algebraic Geometry*, second edition, Chapter 2.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- A polynomial has a constant sign on a root-free interval. -/
theorem sign_eval_const (p : R[X]) {a b : R} (hab : a ≤ b)
    (hz : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  first
  | rcases mul_pos_iff.mp (p.eval_mul_pos_of_no_roots hab hz) with h | h
    · rw [sign_pos h.1, sign_pos h.2]
    · rw [sign_neg h.1, sign_neg h.2]

/-- Up to its next root to the right of `r`, a polynomial has its right-hand sign at `r`. -/
theorem sign_eval_eq_derivSignRight (p : R[X]) {r b : R} (hrb : r < b)
    (hz : ∀ x ∈ Set.Ioc r b, p.eval x ≠ 0) :
    SignType.sign (p.eval b) = p.derivSignRight r := by
  first
  | obtain ⟨-, u, -, hu, -, hR⟩ := p.exists_derivSignLeft_derivSignRight r
    obtain ⟨y, hry, hy⟩ := exists_between (lt_min hu hrb)
    rw [← hR y ⟨hry, hy.trans_le (min_le_left _ _)⟩]
    exact (p.sign_eval_const (hy.trans_le (min_le_right _ _)).le
      fun x hx => hz x ⟨hry.trans_le hx.1, hx.2⟩).symm

/-- Up to its next root to the left of `r`, a polynomial has its left-hand sign at `r`. -/
theorem sign_eval_eq_derivSignLeft (p : R[X]) {a r : R} (har : a < r)
    (hz : ∀ x ∈ Set.Ico a r, p.eval x ≠ 0) :
    SignType.sign (p.eval a) = p.derivSignLeft r := by
  first
  | obtain ⟨l, -, hl, -, hL, -⟩ := p.exists_derivSignLeft_derivSignRight r
    obtain ⟨x, hx, hxr⟩ := exists_between (max_lt hl har)
    rw [← hL x ⟨(le_max_left _ _).trans_lt hx, hxr⟩]
    exact p.sign_eval_const ((le_max_right _ _).trans_lt hx).le
      fun y hy => hz y ⟨hy.1, hy.2.trans_lt hxr⟩

/-- If a polynomial has no zeros in `[a, b]` except possibly at an interior point `r`, its
endpoint signs are its one-sided signs at `r`. Multiple roots and nonroots are allowed. -/
theorem signs_at_isolated_point (p : R[X]) {a r b : R} (har : a < r) (hrb : r < b)
    (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = p.derivSignLeft r ∧
      SignType.sign (p.eval b) = p.derivSignRight r :=
  ⟨p.sign_eval_eq_derivSignLeft har fun x hx => hz x ⟨hx.1, hx.2.le.trans hrb.le⟩ hx.2.ne,
    p.sign_eval_eq_derivSignRight hrb fun x hx => hz x ⟨har.le.trans hx.1.le, hx.2⟩ hx.1.ne'⟩

/-- A polynomial keeps its sign across an isolated point of `[a, b]` exactly when its root
multiplicity there is even. This includes a nonroot, of multiplicity zero. -/
theorem sign_eval_eq_sign_eval_iff_even_rootMultiplicity (p : R[X]) {a r b : R} (har : a < r)
    (hrb : r < b) (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) ↔ Even (p.rootMultiplicity r) := by
  first
  | obtain ⟨ha, hb⟩ := p.signs_at_isolated_point har hrb hz
    rw [ha, hb, derivSignLeft_eq_derivSignRight_iff]

/-- A polynomial changes sign across an isolated root in `[a, b]` exactly when the root has odd
multiplicity. -/
theorem sign_eval_eq_neg_sign_eval_iff_odd_rootMultiplicity (p : R[X]) {a r b : R} (har : a < r)
    (hrb : r < b) (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = -SignType.sign (p.eval b) ↔ Odd (p.rootMultiplicity r) := by
  first
  | have hp : p ≠ 0 := fun h => hz b ⟨(har.trans hrb).le, le_rfl⟩ hrb.ne' (by simp [h])
    obtain ⟨ha, hb⟩ := p.signs_at_isolated_point har hrb hz
    rw [ha, hb, derivSignLeft_eq_neg_derivSignRight_iff hp]

/-- If a polynomial has no zeros except possibly at an interior point, and does
not vanish there either, both endpoint signs agree with its sign at that point. -/
theorem signs_at_nonroot (p : R[X]) {a r b : R} (har : a < r) (hrb : r < b)
    (hr : p.eval r ≠ 0) (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval r) ∧
      SignType.sign (p.eval b) = SignType.sign (p.eval r) := by
  first
  | obtain ⟨ha, hb⟩ := p.signs_at_isolated_point har hrb hz
    exact ⟨ha.trans (p.derivSignLeft_eq_sign_eval hr), hb.trans (p.derivSignRight_eq_sign_eval hr)⟩

/-- Near an isolated simple root, a polynomial changes from the negative
of its derivative's sign to its derivative's sign. -/
theorem signs_at_root (p : R[X]) {a r b : R} (har : a < r) (hrb : r < b)
    (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
    (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = -SignType.sign (p.derivative.eval r) ∧
    SignType.sign (p.eval b) = SignType.sign (p.derivative.eval r) := by
  first
    -- At a root the derivative has the right-hand sign of `p` and the opposite left-hand sign.
  | have hL := derivSignLeft_derivative_of_isRoot (p := p) hr
    have hR := derivSignRight_derivative_of_isRoot (p := p) hr
    rw [derivSignLeft_eq_sign_eval _ hd] at hL
    rw [derivSignRight_eq_sign_eval _ hd] at hR
    obtain ⟨ha, hb⟩ := p.signs_at_isolated_point har hrb hz
    exact ⟨ha.trans (by rw [hL, neg_neg]), hb.trans hR.symm⟩

/-- Between two nonroots, the change of sign of a polynomial is the sum of the jumps of its
one-sided signs at the roots in between. Multiple roots are allowed. -/
theorem sign_eval_sub_sign_eval_eq_sum (p : R[X]) {a b : R} (hab : a < b) (ha : p.eval a ≠ 0)
    (hb : p.eval b ≠ 0) :
    (SignType.sign (p.eval b) : ℤ) - SignType.sign (p.eval a) =
      ∑ x ∈ p.roots.toFinset.filter (fun x => a < x ∧ x < b),
        ((p.derivSignRight x : ℤ) - p.derivSignLeft x) := by
  first
  | classical
    have hp : p ≠ 0 := fun h => ha (by simp [h])
    have hS (x : R) : x ∈ p.roots.toFinset ↔ p.eval x = 0 := by simp [mem_roots hp]
    -- Telescope the negated sign over the roots: it is constant on root-free intervals, and at an
    -- isolated root it changes by the jump of the one-sided signs.
    have h := Finset.sum_jumps p.roots.toFinset (fun x => -(SignType.sign (p.eval x) : ℤ))
      (fun x => (p.derivSignRight x : ℤ) - p.derivSignLeft x)
      (fun c d _ _ hcd hn => by
        rw [p.sign_eval_const hcd.le fun x hx hx0 => hn x ((hS x).2 hx0) hx])
      (fun c r d _ _ hcr hrd _ hn => by
        obtain ⟨hc, hd⟩ := p.signs_at_isolated_point hcr hrd fun x hx hxr hx0 =>
          hxr (hn x ((hS x).2 hx0) hx)
        rw [hc, hd]
        ring)
      hab (by simpa [hS] using ha) (by simpa [hS] using hb)
    rw [← h]
    ring

end Polynomial
end -- closes the original EOF section from source line 28
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/RealClosed/Sign.lean -/

/- BEGIN SOURCE: TauCeti/Data/Fintype/Fiber.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-! # Occurrence counts in finite families

`occCount f y` counts the indices at which a family `f` takes the value `y`.
For an infinite fiber its value is zero, following the convention of `Nat.card`.
Occurrence counts regroup sums over a finite family by fibers: each value in a finite set
covering the range is weighted by its occurrence count.

## Main results

* `Function.occCount_pos`: for a finite fiber, the count is positive exactly when it is nonempty.
* `Function.occCount_of_injective`: an injective function has count one on its range
  and zero outside.
* `Function.occCount_le_of_comp`, `Function.occCount_lt_of_comp`: comparison along embeddings.
* `Function.occCount_eq_card_preimage`: the count as the cardinality of a singleton preimage.
* `Function.prod_occCount_pow` and its additive form `Function.sum_occCount_nsmul`:
  regroup a product or sum by counting the occurrences of each value.
* `Function.occCount_castSucc`, `Function.occCount_succ`: split off the last or first position.
* `Function.sum_occCount_eq_card`: the total occurrence count is the cardinality of the index type.
* `Function.exists_perm_of_occCount_eq`: equal counts on finite families give a permutation.
* `Function.occCount_eq_count_map_univ`: occurrence counts as multiset multiplicities.
* `Function.exists_perm_of_map_univ_eq`: equal multisets give a permutation.
* `Multiset.exists_map_univ_eq`: enumeration of a multiset by any type of matching size.

-/

public section

open Finset

namespace Function

variable {X S : Type*}

/-- The cardinality of a fiber, counting occurrences of a value in a family. -/
noncomputable def occCount (f : X → S) (y : S) : ℕ := Nat.card {x // f x = y}

/-- Occurrence counts are natural cardinalities of fibers. -/
theorem occCount_def (f : X → S) (y : S) :
    occCount f y = Nat.card {x // f x = y} := (rfl)

/-- The occurrence count is the `Finset.card` of the indices taking the given value. -/
theorem occCount_eq_card_filter [Fintype X] [DecidableEq S] (f : X → S) (y : S) :
    occCount f y = (Finset.univ.filter (fun x => f x = y)).card := by
  first
  | rw [occCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The occurrence count as a sum of indicators over the positions. -/
theorem occCount_eq_sum [Fintype X] [DecidableEq S] (w : X → S) (a : S) :
    occCount w a = ∑ i : X, if w i = a then 1 else 0 := by
  first
  | rw [occCount_eq_card_filter, card_filter]

/-- When the target fiber is finite, occurrence counts grow along an embedding
preserving the values. -/
theorem occCount_le_of_comp {Y : Type*} {u : X → S} {v : Y → S}
    (e : X ↪ Y) (he : ∀ i, v (e i) = u i) (a : S) [Finite {y // v y = a}] :
    occCount u a ≤ occCount v a := by
  first
  | let f : {x // u x = a} ↪ {y // v y = a} :=
      e.subtypeMap (fun {x} hx => (he x).trans hx)
    exact Nat.card_le_card_of_injective f f.injective

/-- When the target fiber is finite, an embedding that misses an occurrence gives a
strictly smaller occurrence count. -/
theorem occCount_lt_of_comp {Y : Type*} {u : X → S} {v : Y → S} {a : S}
    [Finite {y // v y = a}] {j : Y} (e : X ↪ Y) (he : ∀ i, v (e i) = u i)
    (hj : v j = a) (hmiss : ∀ i, e i ≠ j) : occCount u a < occCount v a := by
  first
  | let f : {x // u x = a} ↪ {y // v y = a} :=
      e.subtypeMap (fun {x} hx => (he x).trans hx)
    have : Finite {x // u x = a} := Finite.of_injective f f.injective
    let _ := Fintype.ofFinite {x // u x = a}
    let _ := Fintype.ofFinite {y // v y = a}
    rw [occCount_def, occCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective f f.injective
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj ⟨j, hj⟩
    exact hmiss x (congrArg Subtype.val hx)

/-- For a finite fiber, positive occurrence count is equivalent to the value being attained. -/
@[simp, grind =]
theorem occCount_pos (f : X → S) (y : S) [Finite {x // f x = y}] :
    0 < occCount f y ↔ ∃ x, f x = y := by
  first
  | simp only [occCount_def, Nat.card_pos_iff, nonempty_subtype,
      and_iff_left (inferInstance : Finite {x // f x = y})]

/-- Occurrence counts are the cardinalities of singleton preimages. -/
theorem occCount_eq_card_preimage (f : X → S) (y : S) :
    occCount f y = Nat.card (f ⁻¹' {y}) := by
  first
  | rw [occCount_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff])

/-- A value outside the range has occurrence count zero. -/
@[simp]
theorem occCount_of_notMem_range (f : X → S) (y : S) (h : y ∉ Set.range f) :
    occCount f y = 0 := by
  first
  | rw [occCount_eq_card_preimage, Set.preimage_singleton_eq_empty.mpr h]
    exact Nat.card_of_isEmpty

/-- An injective function gives occurrence count one precisely on its range. -/
theorem occCount_of_injective (f : X → S) (hinj : Function.Injective f) (y : S)
    [Decidable (∃ x, f x = y)] :
    occCount f y = if ∃ x, f x = y then 1 else 0 := by
  first
  | split_ifs with h
    · rw [occCount_eq_card_preimage]
      simpa only [Nat.card_unique] using
        Nat.card_preimage_of_injective hinj (Set.singleton_subset_iff.mpr h)
    · exact occCount_of_notMem_range f y h

/-- Every value of an injective function occurs exactly once. -/
@[simp]
theorem occCount_apply_of_injective (f : X → S) (hinj : Function.Injective f) (x : X) :
    occCount f (f x) = 1 := by
  first
  | classical
    rw [occCount_of_injective f hinj, ite_eq_left ⟨x, rfl⟩]

/-- Raising each weight to its occurrence count gives the product over all indices. -/
@[to_additive
  /-- Weighting each value by its occurrence count gives the sum over all indices. -/]
theorem prod_occCount_pow [Fintype X] {K : Type*} [CommMonoid K]
    (f : X → S) {T : Finset S} (hT : ∀ x, f x ∈ T) (weight : S → K) :
    ∏ y ∈ T, weight y ^ occCount f y = ∏ x, weight (f x) := by
  first
  | classical
    simpa only [Finset.prod_const, occCount_eq_card_filter] using
      Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := T) (g := f)
        (fun x _ => hT x) weight

/-- Occurrence counts over a finite set containing the range sum to the size of
the original family. -/
theorem sum_occCount_eq_card [Finite X] (f : X → S) {T : Finset S}
    (hT : ∀ x, f x ∈ T) : ∑ y ∈ T, occCount f y = Nat.card X := by
  first
  | classical
    let _ := Fintype.ofFinite X
    simpa [Nat.card_eq_fintype_card] using sum_occCount_nsmul f hT (fun _ => (1 : ℕ))

/-- Splitting off the last position: the occurrences of `a` in a word are those in its initial
segment together with a possible occurrence at the last position. -/
theorem occCount_castSucc [DecidableEq S] {n : ℕ} (w : Fin (n + 1) → S) (a : S) :
    occCount (w ∘ Fin.castSucc) a + (if w (Fin.last n) = a then 1 else 0) = occCount w a := by
  first
  | rw [occCount_eq_sum, occCount_eq_sum, Fin.sum_univ_castSucc]
    rfl

/-- Splitting off the first position: the occurrences of `a` in a word are those in its final
segment together with a possible occurrence at the first position. -/
theorem occCount_succ [DecidableEq S] {n : ℕ} (w : Fin (n + 1) → S) (a : S) :
    occCount (w ∘ Fin.succ) a + (if w 0 = a then 1 else 0) = occCount w a := by
  first
  | rw [occCount_eq_sum, occCount_eq_sum, Fin.sum_univ_succ, Nat.add_comm]
    rfl

/-- Two families on a finite index type with equal occurrence counts differ by a permutation. -/
theorem exists_perm_of_occCount_eq [Finite X] {u v : X → S}
    (h : ∀ a, occCount u a = occCount v a) :
    ∃ σ : Equiv.Perm X, v ∘ σ = u := by
  first
  | classical
    let _ := Fintype.ofFinite X
    refine ⟨Equiv.ofFiberEquiv (f := u) (g := v) fun c =>
      Fintype.equivOfCardEq (by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact (occCount_def u c).symm.trans ((h c).trans (occCount_def v c))), ?_⟩
    funext i
    exact Equiv.ofFiberEquiv_map _ i

/-- Occurrence counts are the multiplicities in the multiset of values of a finite family. -/
theorem occCount_eq_count_map_univ [Fintype X] [DecidableEq S] (f : X → S) (y : S) :
    occCount f y = (Finset.univ.val.map f).count y := by
  first
  | rw [occCount_eq_card_filter, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
    congr 1
    exact Finset.filter_congr fun _ _ => eq_comm

/-- Finite families with the same multiset of values differ by a permutation of their indices. -/
theorem exists_perm_of_map_univ_eq [Fintype X] {u v : X → S}
    (h : Finset.univ.val.map u = Finset.univ.val.map v) :
    ∃ σ : Equiv.Perm X, v ∘ σ = u := by
  first
  | classical
    apply exists_perm_of_occCount_eq
    intro a
    rw [occCount_eq_count_map_univ, occCount_eq_count_map_univ, h]

end Function

namespace Multiset

variable {X S : Type*}

/-- Any multiset with as many entries as a finite type can be enumerated by that type. -/
theorem exists_map_univ_eq [Fintype X] (s : Multiset S) (h : s.card = Fintype.card X) :
    ∃ f : X → S, Finset.univ.val.map f = s := by
  first
  | classical
    let e : X ≃ s := Fintype.equivOfCardEq (by simp [h])
    refine ⟨(fun x : s => (x : S)) ∘ e, ?_⟩
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]

end Multiset
end -- closes the original EOF section from source line 39
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/Fintype/Fiber.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/SignDetermination/Defs.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Polynomial sign counts and Tarski queries

`Finset.signCount` counts the points of a finite set realizing a given polynomial
sign condition. `Finset.signSum` sums a polynomial's signs on that set.
`Polynomial.tarskiQuery p q` specializes the sum to the distinct roots of `p`.
For nonzero `p` its cardinality characterization counts the actual zeros of `p`;
for `p = 0` the value is zero and does not describe the infinite zero set.

The definitions and their basic API are independent of matrix inversion.
Sign counts and sign sums are unchanged when the points and polynomials are mapped through a
strictly monotone ring homomorphism (`Finset.signCount_map_image`, `Finset.signSum_map_image`).
Over a field, `Polynomial.tarskiQuery_integralNormalization` clears the leading coefficient of
the root polynomial, so Tarski queries can always be computed at a monic root polynomial.

The algebraic laws of Tarski queries follow. In the queried polynomial, the query depends only on
signs at the roots (`Polynomial.tarskiQuery_congr`), so it is unchanged by adding multiples of the
root polynomial or reducing modulo it, changes sign under negation, is multiplied by the sign of a
constant factor, and for a square counts the roots at which the polynomial does not vanish. In
the root polynomial, it depends only on the set of distinct roots: it is unchanged under
associates and positive powers, and is additive over products of coprime factors.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Chapter 10, for sign conditions and Tarski queries.
-/

public section

open Polynomial SignType
open Function (occCount occCount_eq_card_filter)

namespace Finset

section Basic

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The number of points realizing a specified polynomial sign condition. -/
noncomputable def signCount {J : Type*}
    (Z : Finset R) (Q : J → R[X]) (σ : J → SignType) : ℕ :=
  occCount (fun x : Z => fun j => sign ((Q j).eval x.val)) σ

/-- Polynomial sign counts are multiplicities in the finite family of pointwise signs. -/
theorem signCount_eq_occCount {J : Type*}
    (Z : Finset R) (Q : J → R[X]) (σ : J → SignType) :
    signCount Z Q σ = occCount (fun x : Z => fun j => sign ((Q j).eval x.val)) σ := (rfl)

open scoped Classical in
/-- Sign counts are cardinalities of the realizing subset of the original finite set. -/
theorem signCount_eq_card_filter {J : Type*}
    (Z : Finset R) (Q : J → R[X]) (σ : J → SignType) :
    signCount Z Q σ = (Z.filter fun x => ∀ j, sign ((Q j).eval x) = σ j).card := by
  first
  | classical
    simp only [signCount_eq_occCount, occCount_eq_card_filter, Finset.card_filter,
      funext_iff]
    exact Finset.sum_coe_sort Z
      (fun x : R => if ∀ j, sign ((Q j).eval x) = σ j then (1 : ℕ) else 0)

@[simp, grind =]
theorem signCount_empty {J : Type*}
    (Q : J → R[X]) (σ : J → SignType) : signCount ∅ Q σ = 0 := by
  first
  | simp [signCount_eq_card_filter]

/-- The sign conditions partition the original finite set of points. -/
theorem sum_signCount {J : Type*} [Fintype J] [DecidableEq J]
    (Z : Finset R) (Q : J → R[X]) : ∑ σ, signCount Z Q σ = Z.card := by
  first
  | classical
    simpa only [signCount_eq_occCount, Nat.card_eq_fintype_card, Fintype.card_coe] using
      Function.sum_occCount_eq_card (fun x : Z => fun j => sign ((Q j).eval x.val))
        (fun _ => Finset.mem_univ _)

/-- A positive sign count is equivalent to realization at a point of the finite set. -/
@[simp, grind =]
theorem signCount_pos {J : Type*}
    (Z : Finset R) (Q : J → R[X]) (σ : J → SignType) :
    0 < signCount Z Q σ ↔ ∃ x ∈ Z, ∀ j, sign ((Q j).eval x) = σ j := by
  first
  | classical
    simp [signCount_eq_card_filter, Finset.card_pos, Finset.Nonempty]

/-- The integer sum of signs at a specified finite set of points. -/
noncomputable def signSum (Z : Finset R) (p : R[X]) : ℤ := ∑ x : Z, (sign (p.eval x.val) : ℤ)

/-- Sign sums are integer sums of pointwise polynomial signs. -/
theorem signSum_eq_sum_subtype (Z : Finset R) (p : R[X]) :
    signSum Z p = ∑ x : Z, (sign (p.eval x.val) : ℤ) := (rfl)

/-- Sign sums expressed directly over the original finite set. -/
theorem signSum_eq_sum (Z : Finset R) (p : R[X]) :
    signSum Z p = ∑ x ∈ Z, (sign (p.eval x) : ℤ) := by
  first
  | rw [signSum_eq_sum_subtype, Finset.sum_coe_sort Z (fun x : R => (sign (p.eval x) : ℤ))]

@[simp, grind =]
theorem signSum_empty (p : R[X]) : signSum ∅ p = 0 := by
  first
  | simp [signSum_eq_sum]

@[simp, grind =]
theorem signSum_zero (Z : Finset R) : signSum Z 0 = 0 := by
  first
  | simp [signSum_eq_sum]

@[simp, grind =]
theorem signSum_one [ZeroLEOneClass R] [NeZero (1 : R)] (Z : Finset R) : signSum Z 1 = Z.card := by
  first
  | simp [signSum_eq_sum]

/-- A finite sign sum is the number of positive evaluations minus the number of negative ones. -/
theorem signSum_eq_card_sub_card (Z : Finset R) (p : R[X]) :
    signSum Z p = ((Z.filter (fun x => 0 < p.eval x)).card : ℤ) -
      (Z.filter (fun x => p.eval x < 0)).card := by
  first
  | classical
    rw [signSum_eq_sum]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hpos : 0 < p.eval x
    · have hneg : ¬ p.eval x < 0 := not_lt_of_ge hpos.le
      simp [hpos, hneg]
    · by_cases hneg : p.eval x < 0 <;> simp [sign_apply, hpos, hneg]

section Map

variable {S : Type*} [Semiring S] [LinearOrder S] [DecidableEq S] {f : R →+* S}

/-- Sign counts are preserved by mapping the points and the polynomials through a strictly
monotone ring homomorphism. -/
@[simp]
theorem signCount_map_image {J : Type*} (hf : StrictMono f) (Z : Finset R) (Q : J → R[X])
    (σ : J → SignType) :
    signCount (Z.image f) (fun j => (Q j).map f) σ = signCount Z Q σ := by
  first
  | classical
    rw [signCount_eq_card_filter, signCount_eq_card_filter, filter_image,
      card_image_of_injective _ hf.injective]
    simp only [sign_eval_map _ f hf]

/-- Sign sums are preserved by mapping the points and the polynomial through a strictly
monotone ring homomorphism. -/
@[simp]
theorem signSum_map_image (hf : StrictMono f) (Z : Finset R) (p : R[X]) :
    signSum (Z.image f) (p.map f) = signSum Z p := by
  first
  | rw [signSum_eq_sum, signSum_eq_sum, sum_image fun _ _ _ _ h => hf.injective h]
    simp only [sign_eval_map _ f hf]

end Map

end Basic

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Negating a polynomial negates its sign sum over a finite set of points. -/
@[simp]
theorem signSum_neg (Z : Finset R) (p : R[X]) : signSum Z (-p) = -signSum Z p := by
  first
  | simp [signSum_eq_sum, Left.sign_neg]

/-- Scaling a polynomial by a constant multiplies its sign sums by the sign of the constant. -/
@[simp]
theorem signSum_C_mul (Z : Finset R) (c : R) (p : R[X]) :
    signSum Z (C c * p) = sign c * signSum Z p := by
  first
  | simp [signSum_eq_sum, sign_mul, Finset.mul_sum]

end OrderedRing

section CommOrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The sign sum of a square counts the points at which the polynomial does not vanish. -/
theorem signSum_sq (Z : Finset R) (p : R[X]) :
    signSum Z (p ^ 2) = (Z.filter fun x => p.eval x ≠ 0).card := by
  first
  | classical
    rw [signSum_eq_sum, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eval_pow, sign_pow]
    rcases lt_trichotomy (p.eval x) 0 with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h, h.ne']

end CommOrderedRing

end Finset

namespace Polynomial

open Finset

section Basic

variable {R : Type*} [CommRing R] [IsDomain R] [LinearOrder R]

/-- Sum of the signs of `q` at the distinct roots of `p`, with value zero when `p = 0`. -/
noncomputable def tarskiQuery (p q : R[X]) : ℤ := signSum p.roots.toFinset q

theorem tarskiQuery_eq_signSum (p q : R[X]) :
    tarskiQuery p q = signSum p.roots.toFinset q := (rfl)

/-- The Tarski query expressed as a sum over distinct polynomial roots. -/
theorem tarskiQuery_eq_sum (p q : R[X]) :
    tarskiQuery p q = ∑ x ∈ p.roots.toFinset, (sign (q.eval x) : ℤ) := by
  first
  | rw [tarskiQuery_eq_signSum, signSum_eq_sum]

/-- The number of distinct roots of `p` where `q` is positive minus the number
where `q` is negative. -/
theorem tarskiQuery_eq_card_sub_card (p q : R[X]) :
    tarskiQuery p q = ((p.roots.toFinset.filter (fun x => 0 < q.eval x)).card : ℤ) -
      (p.roots.toFinset.filter (fun x => q.eval x < 0)).card := by
  first
  | rw [tarskiQuery_eq_signSum, signSum_eq_card_sub_card]

/-- A Tarski query lies between minus the degree of its root polynomial and its degree. -/
theorem tarskiQuery_mem_Icc_natDegree (p q : R[X]) :
    tarskiQuery p q ∈ Set.Icc (-(p.natDegree : ℤ)) (p.natDegree : ℤ) := by
  first
  | rw [tarskiQuery_eq_card_sub_card]
    have hroots : p.roots.toFinset.card ≤ p.natDegree :=
      (Multiset.toFinset_card_le p.roots).trans (card_roots' p)
    have hpos := Finset.card_filter_le p.roots.toFinset (fun x => 0 < q.eval x)
    have hneg := Finset.card_filter_le p.roots.toFinset (fun x => q.eval x < 0)
    constructor <;> omega

@[simp, grind =]
theorem tarskiQuery_zero_left (q : R[X]) : tarskiQuery 0 q = 0 := by
  first
  | simp [tarskiQuery_eq_signSum]

@[simp, grind =]
theorem tarskiQuery_zero_right (p : R[X]) : tarskiQuery p 0 = 0 := by
  first
  | simp [tarskiQuery_eq_signSum]

@[simp, grind =]
theorem tarskiQuery_one_right [ZeroLEOneClass R] (p : R[X]) :
    tarskiQuery p 1 = p.roots.toFinset.card := by
  first
  | simp [tarskiQuery_eq_signSum]

/-- A Tarski query with a constant root polynomial is zero, including when the constant is zero. -/
@[simp, grind =]
theorem tarskiQuery_C_left (c : R) (q : R[X]) : tarskiQuery (C c) q = 0 := by
  first
  | simp [tarskiQuery_eq_signSum]

/-- A Tarski query depends only on the signs of the queried polynomial at the roots. -/
theorem tarskiQuery_congr {p q r : R[X]}
    (h : ∀ x ∈ p.roots, sign (q.eval x) = sign (r.eval x)) :
    tarskiQuery p q = tarskiQuery p r := by
  first
  | rw [tarskiQuery_eq_sum, tarskiQuery_eq_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [h x (Multiset.mem_toFinset.mp hx)]

/-- Adding a multiple of `p` to the queried polynomial does not change the query, since it does
not change the values at the roots of `p`. -/
@[simp]
theorem tarskiQuery_add_mul (p q r : R[X]) : tarskiQuery p (q + p * r) = tarskiQuery p q :=
  tarskiQuery_congr fun x hx => by
    rw [eval_add, eval_mul, (isRoot_of_mem_roots hx).eq_zero, zero_mul, add_zero]

/-- Associated root polynomials have the same Tarski queries. -/
theorem _root_.Associated.tarskiQuery_eq {p s : R[X]} (h : Associated p s) (q : R[X]) :
    tarskiQuery p q = tarskiQuery s q := by
  first
  | rw [tarskiQuery_eq_signSum, tarskiQuery_eq_signSum, h.roots_eq]

/-- Multiplying the root polynomial by a nonzero constant leaves its Tarski queries unchanged. -/
@[simp]
theorem tarskiQuery_C_mul_left {c : R} (hc : c ≠ 0) (p q : R[X]) :
    tarskiQuery (C c * p) q = tarskiQuery p q := by
  first
  | rw [tarskiQuery_eq_signSum, tarskiQuery_eq_signSum, roots_C_mul _ hc]

/-- Negating the root polynomial leaves its Tarski queries unchanged. -/
@[simp]
theorem tarskiQuery_neg_left (p q : R[X]) : tarskiQuery (-p) q = tarskiQuery p q := by
  first
  | rw [tarskiQuery_eq_signSum, tarskiQuery_eq_signSum, roots_neg]

/-- A positive power of `p` has the same distinct roots as `p`, hence the same Tarski queries. -/
@[simp]
theorem tarskiQuery_pow_left (p q : R[X]) {n : ℕ} (hn : n ≠ 0) :
    tarskiQuery (p ^ n) q = tarskiQuery p q := by
  first
  | rw [tarskiQuery_eq_signSum, tarskiQuery_eq_signSum, roots_pow, Multiset.toFinset_nsmul _ _ hn]

/-- The query at the roots of a nonzero product of two polynomials without common roots is the
sum of the queries at the roots of the factors. -/
theorem tarskiQuery_mul_left_of_disjoint {p s : R[X]} (hps : p * s ≠ 0)
    (h : Disjoint p.roots.toFinset s.roots.toFinset) (q : R[X]) :
    tarskiQuery (p * s) q = tarskiQuery p q + tarskiQuery s q := by
  first
  | classical
    rw [tarskiQuery_eq_sum, tarskiQuery_eq_sum, tarskiQuery_eq_sum, roots_mul hps,
      Multiset.toFinset_add, Finset.sum_union h]

/-- The query at the roots of a product of coprime polynomials is the sum of the queries at the
roots of the factors. No nonvanishing hypothesis is needed: if one factor is zero, the other is
a unit and has no roots. -/
theorem tarskiQuery_mul_left_of_isCoprime {p s : R[X]} (h : IsCoprime p s) (q : R[X]) :
    tarskiQuery (p * s) q = tarskiQuery p q + tarskiQuery s q := by
  first
  | rcases eq_or_ne p 0 with rfl | hp
    · simp [tarskiQuery_eq_signSum,
        (associated_one_iff_isUnit.mpr (isCoprime_zero_left.mp h)).roots_eq]
    rcases eq_or_ne s 0 with rfl | hs
    · simp [tarskiQuery_eq_signSum,
        (associated_one_iff_isUnit.mpr (isCoprime_zero_right.mp h)).roots_eq]
    refine tarskiQuery_mul_left_of_disjoint (mul_ne_zero hp hs)
      (Finset.disjoint_left.mpr fun x hxp hxs => ?_) q
    simpa [coe_aeval_eq_eval, (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hxp)).eq_zero,
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hxs)).eq_zero] using
      aeval_ne_zero_of_isCoprime h x

/-- Counts at the roots of a nonzero polynomial count exactly its realizing zeros. -/
theorem signCount_roots_eq_natCard {J : Type*} {p : R[X]} (hp : p ≠ 0)
    (Q : J → R[X]) (σ : J → SignType) :
    signCount p.roots.toFinset Q σ =
      Nat.card {x : R // p.eval x = 0 ∧ ∀ j, sign ((Q j).eval x) = σ j} := by
  first
  | classical
    rw [signCount_eq_card_filter, ← Nat.card_eq_finsetCard]
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]

/-- A Tarski query counts the zeros of `p` where `q` is positive, minus those
where `q` is negative. -/
theorem tarskiQuery_eq_sub {p : R[X]} (hp : p ≠ 0) (q : R[X]) :
    tarskiQuery p q = (Nat.card {x : R // p.eval x = 0 ∧ 0 < q.eval x} : ℤ) -
      Nat.card {x : R // p.eval x = 0 ∧ q.eval x < 0} := by
  first
  | classical
    rw [tarskiQuery_eq_card_sub_card]
    simp only [← Nat.card_eq_finsetCard, Finset.mem_filter, Multiset.mem_toFinset,
      mem_roots hp, IsRoot.def]

/-- A positive count at the roots of a nonzero polynomial is an actual realizable condition. -/
theorem signCount_roots_pos {J : Type*}
    {p : R[X]} (hp : p ≠ 0) (Q : J → R[X]) (σ : J → SignType) :
    0 < signCount p.roots.toFinset Q σ ↔
      ∃ x : R, p.eval x = 0 ∧ ∀ j, sign ((Q j).eval x) = σ j := by
  first
  | classical
    simp only [signCount_pos, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]

end Basic

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Negating the queried polynomial negates the Tarski query. -/
@[simp]
theorem tarskiQuery_neg_right (p q : R[X]) : tarskiQuery p (-q) = -tarskiQuery p q := by
  first
  | rw [tarskiQuery_eq_signSum, tarskiQuery_eq_signSum]
    exact signSum_neg _ _

/-- Scaling the queried polynomial by a constant multiplies the query by the sign of the
constant. -/
@[simp]
theorem tarskiQuery_C_mul_right (c : R) (p q : R[X]) :
    tarskiQuery p (C c * q) = sign c * tarskiQuery p q := by
  first
  | rw [tarskiQuery_eq_signSum, tarskiQuery_eq_signSum]
    exact signSum_C_mul _ _ _

/-- The query of a square counts the distinct roots of `p` at which `q` does not vanish. -/
theorem tarskiQuery_sq_right (p q : R[X]) :
    tarskiQuery p (q ^ 2) = (p.roots.toFinset.filter fun x => q.eval x ≠ 0).card := by
  first
  | rw [tarskiQuery_eq_signSum]
    exact signSum_sq _ _

end OrderedRing

section Field

variable {R : Type*} [Field R] [LinearOrder R]

/-- **Clearing the leading coefficient of the root polynomial.** The distinct roots of the monic
polynomial `p.integralNormalization` are those of `p` multiplied by the leading coefficient `a`
of `p`. Hence a Tarski query of `p` equals one of `p.integralNormalization` against any `r`
whose sign at `a * x` agrees with the sign of `q` at each root `x` of `p`. -/
theorem tarskiQuery_integralNormalization {p q r : R[X]} (hp : p ≠ 0)
    (h : ∀ x, p.eval x = 0 → sign (r.eval (p.leadingCoeff * x)) = sign (q.eval x)) :
    tarskiQuery p.integralNormalization r = tarskiQuery p q := by
  first
  | classical
    have ha : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    have hroots : p.integralNormalization.roots = p.roots.map (p.leadingCoeff * ·) := by
      rw [← roots_C_mul _ ha, mul_comm, integralNormalization_mul_C_leadingCoeff,
        roots_scaleRoots _ (isUnit_iff_ne_zero.mpr ha)]
    rw [tarskiQuery_eq_sum, tarskiQuery_eq_sum, hroots, Multiset.toFinset_map,
      Finset.sum_image fun x _ y _ hxy => mul_left_cancel₀ ha hxy]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [h x (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)).eq_zero]

/-- Reducing the queried polynomial modulo `p` does not change the query. -/
@[simp]
theorem tarskiQuery_mod (p q : R[X]) : tarskiQuery p (q % p) = tarskiQuery p q := by
  first
  | rw [EuclideanDomain.mod_eq_sub_mul_div, sub_eq_add_neg, ← mul_neg, tarskiQuery_add_mul]

end Field

end Polynomial
end -- closes the original EOF section from source line 44
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/SignDetermination/Defs.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/CauchyIndex/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-! # The Cauchy index of a quotient of polynomials

`Polynomial.cauchyJump p q a` is the jump of the rational function `q / p` at `a`. It is zero
unless `a` is a pole of `q / p` of odd order. At such a pole it is `+1` for a jump from `-∞` to
`+∞` and `-1` for a jump from `+∞` to `-∞`. The sign of `q / p` immediately to the right of `a`
is the right-hand sign of `p * q`, so the jump is defined algebraically from root multiplicities
and `Polynomial.derivSignRight`. It needs no topology and makes sense over any ordered field.
The jump is `1` exactly at a pole across which the sign of `p * q` changes from negative to
positive, and `-1` exactly at a pole where it changes from positive to negative. Over an ordered
field with its order topology, these are the poles at which `q / p` jumps from `-∞` to `+∞`, and
from `+∞` to `-∞` (`TauCeti.Analysis.Polynomial.CauchyJump`).

`Polynomial.cauchyIndex p q s` sums these jumps over a set `s`. Only roots of `p` contribute, so
the sum is finite. As for `Polynomial.tarskiQuery p q`, the first argument supplies the
denominator, and hence the roots. With this convention the index of `p' / p` counts distinct
roots, and the index of `p' * q / p` on the whole line is the Tarski query `TaQ(q, p)`.

The index depends only on the rational function `q / p`: cancelling a common factor does not
change it, and neither does reducing `q` modulo `p`. Negating the numerator or the denominator
reverses it, and scaling either by a constant multiplies it by the sign of the constant.
Jumps and indices are unchanged when the polynomials and the points are mapped through a strictly
monotone ring homomorphism. The inversion formula and Euclidean recurrence, including endpoint
roots, are in `TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Inversion`.

## Main declarations

* `Polynomial.cauchyJump`: the jump of `q / p` at a point.
* `Polynomial.cauchyIndex`: the sum of the jumps of `q / p` over a set.
* `Polynomial.cauchyJump_eq_one_iff`, `Polynomial.cauchyJump_eq_neg_one_iff`: the sign
  convention, by the one-sided signs of `p * q` at a pole.
* `Polynomial.cauchyIndex_neg_left`, `Polynomial.cauchyIndex_C_mul_left`,
  `Polynomial.cauchyIndex_C_mul_right`: negating and scaling the denominator or numerator.
* `Polynomial.cauchyIndex_mul_right`: cancellation of a common factor.
* `Polynomial.cauchyIndex_mod`: reduction of the numerator modulo the denominator.
* `Polynomial.cauchyIndex_map_image`: transport along a strictly monotone ring homomorphism.
* `Polynomial.cauchyIndex_derivative`: the index of `p' / p` counts distinct roots.
* `Polynomial.cauchyIndex_derivative_mul_univ`: the whole-line index of `p' * q / p` is
  `tarskiQuery p q`.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, §2.2.2 (the Cauchy index and its properties).
-/

public section

namespace Polynomial

open SignType Set

section Definitions

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- The jump of `q / p` at `a`. It is the right-hand sign of `p * q` at `a` when `a` is a pole
of `q / p` of odd order, and zero otherwise. -/
noncomputable def cauchyJump (p q : R[X]) (a : R) : ℤ :=
  if q.rootMultiplicity a < p.rootMultiplicity a ∧
      Odd (p.rootMultiplicity a - q.rootMultiplicity a) then
    ((p * q).derivSignRight a : ℤ)
  else 0

theorem cauchyJump_def (p q : R[X]) (a : R) :
    cauchyJump p q a =
      if q.rootMultiplicity a < p.rootMultiplicity a ∧
          Odd (p.rootMultiplicity a - q.rootMultiplicity a) then
        ((p * q).derivSignRight a : ℤ)
      else 0 := (rfl)

/-- The jump vanishes where `q / p` has no pole. -/
theorem cauchyJump_of_rootMultiplicity_le {p q : R[X]} {a : R}
    (h : p.rootMultiplicity a ≤ q.rootMultiplicity a) : cauchyJump p q a = 0 := by
  first
  | simp only [cauchyJump_def, ite_eq_right_iff]
    exact fun h' => absurd h'.1 (not_lt.mpr h)

/-- The jump vanishes away from the roots of `p`. -/
theorem cauchyJump_of_eval_ne_zero {p : R[X]} (q : R[X]) {a : R} (ha : p.eval a ≠ 0) :
    cauchyJump p q a = 0 :=
  cauchyJump_of_rootMultiplicity_le (by simp [rootMultiplicity_eq_zero ha])

@[simp]
theorem cauchyJump_zero_left (q : R[X]) (a : R) : cauchyJump 0 q a = 0 :=
  cauchyJump_of_rootMultiplicity_le (by simp)

@[simp]
theorem cauchyJump_zero_right (p : R[X]) (a : R) : cauchyJump p 0 a = 0 := by
  first
  | simp [cauchyJump_def]

/-- A constant denominator has no poles. -/
@[simp]
theorem cauchyJump_C (c : R) (q : R[X]) (a : R) : cauchyJump (C c) q a = 0 := by
  first
  | rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact cauchyJump_of_eval_ne_zero q (by simpa using hc)

/-- The Cauchy index of `q / p` on `s`: the sum of the jumps of `q / p` at the points of `s`. -/
noncomputable def cauchyIndex (p q : R[X]) (s : Set R) : ℤ :=
  ∑ᶠ x ∈ s, cauchyJump p q x

theorem cauchyIndex_def (p q : R[X]) (s : Set R) :
    cauchyIndex p q s = ∑ᶠ x ∈ s, cauchyJump p q x := (rfl)

@[simp]
theorem cauchyIndex_empty (p q : R[X]) : cauchyIndex p q ∅ = 0 := by
  first
  | simp [cauchyIndex_def]

@[simp]
theorem cauchyIndex_singleton (p q : R[X]) (a : R) : cauchyIndex p q {a} = cauchyJump p q a := by
  first
  | simp [cauchyIndex_def]

@[simp]
theorem cauchyIndex_zero_left (q : R[X]) (s : Set R) : cauchyIndex 0 q s = 0 := by
  first
  | simp [cauchyIndex_def]

@[simp]
theorem cauchyIndex_zero_right (p : R[X]) (s : Set R) : cauchyIndex p 0 s = 0 := by
  first
  | simp [cauchyIndex_def]

@[simp]
theorem cauchyIndex_C (c : R) (q : R[X]) (s : Set R) : cauchyIndex (C c) q s = 0 := by
  first
  | simp [cauchyIndex_def]

section Map

variable {S : Type*} [CommRing S] [LinearOrder S] {f : R →+* S}

/-- Jumps are preserved by mapping the polynomials and the point through a strictly monotone
ring homomorphism. -/
@[simp]
theorem cauchyJump_map (hf : StrictMono f) (p q : R[X]) (a : R) :
    cauchyJump (p.map f) (q.map f) (f a) = cauchyJump p q a := by
  first
  | rw [cauchyJump_def, cauchyJump_def, ← eq_rootMultiplicity_map hf.injective,
      ← eq_rootMultiplicity_map hf.injective, ← Polynomial.map_mul, derivSignRight_map _ f hf]

/-- Cauchy indices are preserved by mapping the polynomials and the set through a strictly
monotone ring homomorphism. -/
@[simp]
theorem cauchyIndex_map_image (hf : StrictMono f) (p q : R[X]) (s : Set R) :
    cauchyIndex (p.map f) (q.map f) (f '' s) = cauchyIndex p q s := by
  first
  | rw [cauchyIndex_def, cauchyIndex_def, finsum_mem_image hf.injective.injOn]
    simp only [cauchyJump_map hf]

end Map

end Definitions

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Only roots of `p` carry a jump of `q / p`. -/
theorem support_cauchyJump_subset (p q : R[X]) :
    Function.support (cauchyJump p q) ⊆ p.roots.toFinset := by
  first
  | intro x hx
    by_cases hp : p = 0
    · simp [hp] at hx
    by_contra hr
    exact hx (cauchyJump_of_eval_ne_zero q (by simpa [mem_roots hp] using hr))

/-- Only finitely many points carry a jump of `q / p`. -/
theorem finite_support_cauchyJump (p q : R[X]) : (Function.support (cauchyJump p q)).Finite :=
  p.roots.toFinset.finite_toSet.subset (support_cauchyJump_subset p q)

/-- Negating the numerator reverses every Cauchy jump. -/
@[simp]
theorem cauchyJump_neg_right (p q : R[X]) (a : R) :
    cauchyJump p (-q) a = -cauchyJump p q a := by
  first
  | simp only [cauchyJump_def, rootMultiplicity_neg, mul_neg, derivSignRight_neg, SignType.coe_neg]
    split_ifs <;> simp

/-- Negating the numerator reverses the Cauchy index on any set. -/
@[simp]
theorem cauchyIndex_neg_right (p q : R[X]) (s : Set R) :
    cauchyIndex p (-q) s = -cauchyIndex p q s := by
  first
  | simp_rw [cauchyIndex_def, cauchyJump_neg_right, finsum_neg_distrib]

/-- Negating the denominator reverses every Cauchy jump. -/
@[simp]
theorem cauchyJump_neg_left (p q : R[X]) (a : R) :
    cauchyJump (-p) q a = -cauchyJump p q a := by
  first
  | simp only [cauchyJump_def, rootMultiplicity_neg, neg_mul, derivSignRight_neg, SignType.coe_neg]
    split_ifs <;> simp

/-- Negating the denominator reverses the Cauchy index on any set. -/
@[simp]
theorem cauchyIndex_neg_left (p q : R[X]) (s : Set R) :
    cauchyIndex (-p) q s = -cauchyIndex p q s := by
  first
  | simp_rw [cauchyIndex_def, cauchyJump_neg_left, finsum_neg_distrib]

/-- Scaling the denominator by a constant `c` multiplies every Cauchy jump by the sign
of `c`. -/
theorem cauchyJump_C_mul_left (c : R) (p q : R[X]) (a : R) :
    cauchyJump (C c * p) q a = sign c * cauchyJump p q a := by
  first
  | by_cases hc : c = 0
    · simp [hc]
    by_cases hp : p = 0
    · simp [hp]
    rw [cauchyJump_def, cauchyJump_def, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 hc) hp),
      rootMultiplicity_C, zero_add, mul_assoc, derivSignRight_mul, derivSignRight_C]
    split_ifs <;> simp

/-- Scaling the denominator by a constant `c` multiplies the Cauchy index on any set by
the sign of `c`. -/
theorem cauchyIndex_C_mul_left (c : R) (p q : R[X]) (s : Set R) :
    cauchyIndex (C c * p) q s = sign c * cauchyIndex p q s := by
  first
  | simp_rw [cauchyIndex_def, cauchyJump_C_mul_left, mul_finsum_mem]

/-- Scaling the numerator by a constant `c` multiplies every Cauchy jump by the sign
of `c`. -/
theorem cauchyJump_C_mul_right (c : R) (p q : R[X]) (a : R) :
    cauchyJump p (C c * q) a = sign c * cauchyJump p q a := by
  first
  | by_cases hc : c = 0
    · simp [hc]
    by_cases hq : q = 0
    · simp [hq]
    rw [cauchyJump_def, cauchyJump_def, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 hc) hq),
      rootMultiplicity_C, zero_add, mul_left_comm, derivSignRight_mul, derivSignRight_C]
    split_ifs <;> simp

/-- Scaling the numerator by a constant `c` multiplies the Cauchy index on any set by
the sign of `c`. -/
theorem cauchyIndex_C_mul_right (c : R) (p q : R[X]) (s : Set R) :
    cauchyIndex p (C c * q) s = sign c * cauchyIndex p q s := by
  first
  | simp_rw [cauchyIndex_def, cauchyJump_C_mul_right, mul_finsum_mem]

/-- **The sign convention of the Cauchy jump.** The jump of `q / p` at `a` is `1` exactly when
`a` is a pole of `q / p` across which its sign, which is the sign of `p * q`, changes from
negative on the left to positive on the right. -/
theorem cauchyJump_eq_one_iff {p q : R[X]} {a : R} :
    cauchyJump p q a = 1 ↔ q.rootMultiplicity a < p.rootMultiplicity a ∧
      (p * q).derivSignLeft a = -1 ∧ (p * q).derivSignRight a = 1 := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    rw [cauchyJump_def, derivSignLeft_def, rootMultiplicity_mul (mul_ne_zero hp hq)]
    generalize (p * q).derivSignRight a = s
    generalize p.rootMultiplicity a = m
    generalize q.rootMultiplicity a = n
    by_cases hnm : n < m
    · -- Across a pole, the parity of the order `m - n` is the parity of `m + n`.
      have hodd : Odd (m - n) ↔ Odd (m + n) := (Nat.odd_sub hnm.le).trans Nat.odd_add.symm
      rcases Nat.even_or_odd (m + n) with he | ho
      · simp only [hnm, hodd, Nat.not_odd_iff_even.mpr he, he.neg_one_pow, one_mul, true_and,
          and_false, ite_false]
        cases s <;> decide
      · simp only [hnm, hodd, ho, ho.neg_one_pow, true_and, and_self, ite_true]
        cases s <;> decide
    · simp [hnm]

/-- The jump of `q / p` at `a` is `-1` exactly when `a` is a pole of `q / p` across which its
sign, which is the sign of `p * q`, changes from positive on the left to negative on the
right. -/
theorem cauchyJump_eq_neg_one_iff {p q : R[X]} {a : R} :
    cauchyJump p q a = -1 ↔ q.rootMultiplicity a < p.rootMultiplicity a ∧
      (p * q).derivSignLeft a = 1 ∧ (p * q).derivSignRight a = -1 := by
  first
  | rw [← neg_inj, ← cauchyJump_neg_right, neg_neg, cauchyJump_eq_one_iff, rootMultiplicity_neg,
      mul_neg,
      derivSignLeft_neg, derivSignRight_neg, neg_inj, neg_eq_iff_eq_neg]

/-- The Cauchy index as a finite sum over the distinct roots of `p` in `s`. -/
theorem cauchyIndex_eq_sum (p q : R[X]) (s : Set R) [DecidablePred (· ∈ s)] :
    cauchyIndex p q s = ∑ x ∈ p.roots.toFinset with x ∈ s, cauchyJump p q x := by
  first
  | rw [cauchyIndex_def]
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext x
    simp only [mem_inter_iff, Finset.coe_filter, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨support_cauchyJump_subset p q h.2, h.1⟩, h.2⟩,
      fun h => ⟨h.1.2, h.2⟩⟩

/-- The Cauchy index on a set depends only on which roots of `p` the set contains. -/
theorem cauchyIndex_congr_of_isRoot {p : R[X]} (q : R[X]) {s t : Set R}
    (h : ∀ r, p.IsRoot r → (r ∈ s ↔ r ∈ t)) : cauchyIndex p q s = cauchyIndex p q t := by
  first
  | classical
    rw [cauchyIndex_eq_sum, cauchyIndex_eq_sum]
    exact Finset.sum_congr (Finset.filter_congr fun r hr =>
      h r (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr))) fun _ _ => rfl

/-- The Cauchy index is additive over disjoint sets. -/
theorem cauchyIndex_union (p q : R[X]) {s t : Set R} (h : Disjoint s t) :
    cauchyIndex p q (s ∪ t) = cauchyIndex p q s + cauchyIndex p q t :=
  finsum_mem_union' h ((finite_support_cauchyJump p q).inter_of_right s)
    ((finite_support_cauchyJump p q).inter_of_right t)

/-- Adding a point to a set adds the jump at that point to the Cauchy index. -/
theorem cauchyIndex_insert (p q : R[X]) {a : R} {s : Set R} (h : a ∉ s) :
    cauchyIndex p q (insert a s) = cauchyJump p q a + cauchyIndex p q s :=
  finsum_mem_insert' _ h ((finite_support_cauchyJump p q).inter_of_right s)

/-- Splitting an open interval at an interior point adds the jump at that point. -/
theorem cauchyIndex_Ioo_eq_add {p q : R[X]} {a b c : R} (hab : a < b) (hbc : b < c) :
    cauchyIndex p q (Ioo a c) =
      cauchyIndex p q (Ioo a b) + cauchyJump p q b + cauchyIndex p q (Ioo b c) := by
  first
  | have hdisj : Disjoint (Ioc a b) (Ioo b c) :=
      disjoint_left.mpr fun _ hx hx' ↦ hx'.1.not_ge hx.2
    rw [← Ioc_union_Ioo_eq_Ioo hab.le hbc, cauchyIndex_union _ _ hdisj,
      ← Ioo_insert_right hab, cauchyIndex_insert _ _ (by simp)]
    ring

/-- Cancelling a common nonzero factor of `p` and `q` does not change the jumps of `q / p`. -/
theorem cauchyJump_mul_right (p q : R[X]) {r : R[X]} (hr : r ≠ 0) (a : R) :
    cauchyJump (p * r) (q * r) a = cauchyJump p q a := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    have hs : p.derivSignRight a * r.derivSignRight a * (q.derivSignRight a * r.derivSignRight a) =
        p.derivSignRight a * q.derivSignRight a := by
      have h0 : r.derivSignRight a ≠ 0 := by simpa using hr
      generalize p.derivSignRight a = s at *
      generalize q.derivSignRight a = t at *
      generalize r.derivSignRight a = u at *
      cases s <;> cases t <;> cases u <;> simp_all
    simp only [cauchyJump_def, rootMultiplicity_mul (mul_ne_zero hp hr),
      rootMultiplicity_mul (mul_ne_zero hq hr), Nat.add_sub_add_right, Nat.add_lt_add_iff_right,
      derivSignRight_mul, hs]

/-- Cancelling a common nonzero factor of `p` and `q` does not change the index of `q / p`. -/
theorem cauchyIndex_mul_right (p q : R[X]) {r : R[X]} (hr : r ≠ 0) (s : Set R) :
    cauchyIndex (p * r) (q * r) s = cauchyIndex p q s := by
  first
  | simp only [cauchyIndex_def, cauchyJump_mul_right p q hr]

/-- Adding a multiple of `p` to `q` does not change the jumps of `q / p`. -/
theorem cauchyJump_add_mul (p q r : R[X]) (a : R) :
    cauchyJump p (q + p * r) a = cauchyJump p q a := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    by_cases hr : r = 0
    · simp [hr]
    by_cases hq : q = 0
    · rw [hq, zero_add, cauchyJump_zero_right]
      exact cauchyJump_of_rootMultiplicity_le
        (by rw [rootMultiplicity_mul (mul_ne_zero hp hr)]; omega)
    rcases lt_or_ge (q.rootMultiplicity a) (p.rootMultiplicity a) with h | h
    · -- At a pole of `q / p`, the term `p * r` vanishes to higher order than `q`.
      have hd : (X - C a) ^ (q.rootMultiplicity a + 1) ∣ p * r :=
        (pow_dvd_pow _ h).trans ((pow_rootMultiplicity_dvd p a).mul_right r)
      rw [cauchyJump_def, cauchyJump_def, rootMultiplicity_add_eq_left_of_dvd hq hd,
        derivSignRight_mul, derivSignRight_mul, derivSignRight_add_eq_left_of_dvd hq hd]
    · -- Away from poles of `q / p`, there is no pole of `(q + p * r) / p` either.
      rw [cauchyJump_of_rootMultiplicity_le h]
      by_cases hs : q + p * r = 0
      · simp [hs]
      refine cauchyJump_of_rootMultiplicity_le ((le_min h ?_).trans (rootMultiplicity_add a hs))
      rw [rootMultiplicity_mul (mul_ne_zero hp hr)]
      omega

/-- Adding a multiple of `p` to `q` does not change the index of `q / p`. -/
theorem cauchyIndex_add_mul (p q r : R[X]) (s : Set R) :
    cauchyIndex p (q + p * r) s = cauchyIndex p q s := by
  first
  | simp only [cauchyIndex_def, cauchyJump_add_mul]

/-- The jumps of `q / p` and of `p / q` at a point add up to half the jump of the one-sided
signs of `p * q` there. -/
theorem two_mul_cauchyJump_add_cauchyJump (p q : R[X]) (a : R) :
    2 * (cauchyJump p q a + cauchyJump q p a) =
      ((p * q).derivSignRight a : ℤ) - (p * q).derivSignLeft a := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    have hl : ((p * q).derivSignLeft a : ℤ) =
        (-1) ^ (p.rootMultiplicity a + q.rootMultiplicity a) * (p * q).derivSignRight a := by
      rw [derivSignLeft_def, rootMultiplicity_mul (mul_ne_zero hp hq)]
      simp
    rw [hl, cauchyJump_def, cauchyJump_def, mul_comm q p]
    generalize ((p * q).derivSignRight a : ℤ) = s
    generalize p.rootMultiplicity a = m
    generalize q.rootMultiplicity a = n
    -- Only the side with the larger multiplicity can jump, and only at an odd difference,
    -- which has the parity of the multiplicity `m + n` of `p * q`.
    have key (hpar : Prop) [Decidable hpar] (h : hpar ↔ Odd (m + n)) :
        2 * (if hpar then s else 0) = s - (-1) ^ (m + n) * s := by
      rcases Nat.even_or_odd (m + n) with he | ho
      · simp [h, he.neg_one_pow, Nat.not_odd_iff_even.mpr he]
      · simp [h, ho.neg_one_pow, ho]
        ring
    rcases lt_trichotomy n m with h | rfl | h
    · simpa [h, not_lt_of_gt h] using key _ ((Nat.odd_sub h.le).trans Nat.odd_add.symm)
    · simp [← two_mul, pow_mul]
    · simpa [h, not_lt_of_gt h] using key _ ((Nat.odd_sub h.le).trans Nat.odd_add'.symm)

/-- At a root of a nonzero `p`, the jump of `p' * q / p` is the sign of `q`. -/
theorem cauchyJump_derivative_mul {p : R[X]} (hp : p ≠ 0) (q : R[X]) {a : R}
    (ha : p.eval a = 0) : cauchyJump p (derivative p * q) a = sign (q.eval a) := by
  first
  | have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
    have hd : derivative p ≠ 0 := by
      rw [Ne, derivative_eq_zero]
      intro h
      rw [eq_C_of_natDegree_eq_zero h, eval_C] at ha
      exact hp (by rw [eq_C_of_natDegree_eq_zero h, ha, C_0])
    by_cases hq : q.eval a = 0
    · rw [hq, sign_zero, SignType.coe_zero]
      by_cases hq0 : q = 0
      · simp [hq0]
      refine cauchyJump_of_rootMultiplicity_le ?_
      rw [rootMultiplicity_mul (mul_ne_zero hd hq0), derivative_rootMultiplicity_of_root ha]
      have := (rootMultiplicity_pos hq0).mpr hq
      omega
    have hq0 : q ≠ 0 := fun h => hq (by simp [h])
    have hsp : p.derivSignRight a * p.derivSignRight a = 1 := by
      have h0 : p.derivSignRight a ≠ 0 := by simpa using hp
      generalize p.derivSignRight a = u at *
      cases u <;> simp_all
    -- `a` is a simple pole of `p' * q / p`.
    have hpole : p.rootMultiplicity a - 1 < p.rootMultiplicity a ∧
        Odd (p.rootMultiplicity a - (p.rootMultiplicity a - 1)) :=
      ⟨Nat.sub_lt hm one_pos, by rw [Nat.sub_sub_self hm]; exact odd_one⟩
    rw [cauchyJump_def, rootMultiplicity_mul (mul_ne_zero hd hq0),
      derivative_rootMultiplicity_of_root ha, rootMultiplicity_eq_zero hq, add_zero]
    simp only [hpole, and_self, ite_true]
    rw [← mul_assoc, derivSignRight_mul, derivSignRight_mul,
      derivSignRight_derivative_of_isRoot ha, hsp, one_mul,
      derivSignRight_eq_sign_eval q hq]

/-- The index of `p' * q / p` on `s` is the sum of the signs of `q` at the distinct roots of
`p` in `s`. -/
theorem cauchyIndex_derivative_mul (p q : R[X]) (s : Set R) [DecidablePred (· ∈ s)] :
    cauchyIndex p (derivative p * q) s =
      ∑ x ∈ p.roots.toFinset with x ∈ s, (sign (q.eval x) : ℤ) := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    rw [cauchyIndex_eq_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx : p.eval x = 0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
    exact cauchyJump_derivative_mul hp q hx

/-- The whole-line index of `p' * q / p` is the Tarski query of `q` at the roots of `p`. -/
theorem cauchyIndex_derivative_mul_univ (p q : R[X]) :
    cauchyIndex p (derivative p * q) univ = tarskiQuery p q := by
  first
  | classical
    rw [cauchyIndex_derivative_mul, tarskiQuery_eq_sum]
    simp

/-- The index of `p' / p` on `s` is the number of distinct roots of `p` in `s`. -/
theorem cauchyIndex_derivative (p : R[X]) (s : Set R) [DecidablePred (· ∈ s)] :
    cauchyIndex p (derivative p) s = (p.roots.toFinset.filter (· ∈ s)).card := by
  first
  | simpa using cauchyIndex_derivative_mul p 1 s

end OrderedRing

section Field

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Reducing `q` modulo `p` does not change the jumps of `q / p`. -/
theorem cauchyJump_mod (p q : R[X]) (a : R) : cauchyJump p (q % p) a = cauchyJump p q a := by
  first
  | rw [EuclideanDomain.mod_eq_sub_mul_div, sub_eq_add_neg, ← mul_neg, cauchyJump_add_mul]

/-- Reducing `q` modulo `p` does not change the index of `q / p`. -/
theorem cauchyIndex_mod (p q : R[X]) (s : Set R) : cauchyIndex p (q % p) s = cauchyIndex p q s := by
  first
  | simp only [cauchyIndex_def, cauchyJump_mod]

end Field

end Polynomial
end -- closes the original EOF section from source line 58
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/CauchyIndex/Basic.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/CauchyIndex/Inversion.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-! # Inversion and Euclidean recurrence for Cauchy indices

The indices of `q / p` and `p / q` on a bounded interval add up to half the
change in the one-sided signs of `p * q`. This gives a Euclidean recurrence
without excluding poles or common roots at either endpoint.

An excluded endpoint uses the sign inside the interval; an included endpoint
uses the sign outside it. Thus the open interval uses the right-hand sign at
the left endpoint and the left-hand sign at the right endpoint. All four
bounded interval conventions are provided, including singleton closed intervals.
Zero polynomials and common factors are allowed throughout.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, §2.2.2 (the Cauchy index and its inversion formula).
-/

public section

namespace TauCeti

open _root_.Polynomial Set SignType

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private theorem inversion_of_eval_ne_zero {p q : R[X]} {a b : R} (hab : a < b)
    (ha : (p * q).eval a ≠ 0) (hb : (p * q).eval b ≠ 0) :
    2 * (cauchyIndex p q (Ioo a b) + cauchyIndex q p (Ioo a b)) =
      (sign ((p * q).eval b) : ℤ) - sign ((p * q).eval a) := by
  first
  | have hpq : p * q ≠ 0 := fun h => ha (by simp [h])
    rw [sign_eval_sub_sign_eval_eq_sum _ hab ha hb, cauchyIndex_def, cauchyIndex_def,
      ← finsum_mem_add_distrib' ((finite_support_cauchyJump p q).inter_of_right _)
        ((finite_support_cauchyJump q p).inter_of_right _), mul_finsum_mem]
    simp_rw [two_mul_cauchyJump_add_cauchyJump]
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext x
    simp only [mem_inter_iff, Finset.coe_filter, mem_ofPred_eq, Function.mem_support, mem_Ioo,
      Multiset.mem_toFinset, mem_roots hpq, IsRoot.def]
    refine ⟨fun h => ⟨⟨by_contra fun hx => h.2 ?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    rw [derivSignRight_eq_sign_eval _ hx, derivSignLeft_eq_sign_eval _ hx, sub_self]

/-- **Inversion on an open interval.** The endpoint signs are taken inside the interval,
so poles and common roots at the endpoints need no special cases. -/
theorem _root_.Polynomial.two_mul_cauchyIndex_add_cauchyIndex_Ioo (p q : R[X])
    {a b : R} (hab : a < b) :
    2 * (cauchyIndex p q (Ioo a b) + cauchyIndex q p (Ioo a b)) =
      ((p * q).derivSignLeft b : ℤ) - (p * q).derivSignRight a := by
  first
  | classical
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    -- Move both endpoints inward to nonroots, preserving the indices and endpoint signs.
    obtain ⟨u, hau, hu⟩ := [p, q].exists_signs_right a
    obtain ⟨l, hlb, hl⟩ := [p, q].exists_signs_left b
    obtain ⟨a', haa', ha'⟩ := exists_between (lt_min hau hab)
    obtain ⟨b', hb', hb'b⟩ := exists_between (max_lt hlb (ha'.trans_le (min_le_right _ _)))
    have ha'u : a' ∈ Ioo a u := ⟨haa', ha'.trans_le (min_le_left _ _)⟩
    have hb'l : b' ∈ Ioo l b := ⟨(le_max_left _ _).trans_lt hb', hb'b⟩
    have hindex (r s : R[X]) (hr : r ∈ [p, q]) (hr0 : r ≠ 0) :
        cauchyIndex r s (Ioo a b) = cauchyIndex r s (Ioo a' b') := by
      rw [cauchyIndex_def, cauchyIndex_def]
      apply finsum_mem_inter_support_eq'
      intro x hx
      constructor
      · intro hxab
        have ha'x : a' < x := by
          by_contra h
          exact hx (cauchyJump_of_eval_ne_zero s
            (eval_ne_zero_of_sign_eq_derivSignRight hr0
              (hu r hr x ⟨hxab.1, (not_lt.mp h).trans_lt ha'u.2⟩)))
        have hxb' : x < b' := by
          by_contra h
          exact hx (cauchyJump_of_eval_ne_zero s
            (eval_ne_zero_of_sign_eq_derivSignLeft hr0
              (hl r hr x ⟨hb'l.1.trans_le (not_lt.mp h), hxab.2⟩)))
        exact ⟨ha'x, hxb'⟩
      · exact fun hx => ⟨haa'.trans hx.1, hx.2.trans hb'b⟩
    have hpa := hu p (by simp) a' ha'u
    have hqa := hu q (by simp) a' ha'u
    have hpb := hl p (by simp) b' hb'l
    have hqb := hl q (by simp) b' hb'l
    rw [hindex p q (by simp) hp, hindex q p (by simp) hq,
      inversion_of_eval_ne_zero ((le_max_right _ _).trans_lt hb')
        (by simpa using (mul_ne_zero (eval_ne_zero_of_sign_eq_derivSignRight hp hpa)
          (eval_ne_zero_of_sign_eq_derivSignRight hq hqa)))
        (by simpa using (mul_ne_zero (eval_ne_zero_of_sign_eq_derivSignLeft hp hpb)
          (eval_ne_zero_of_sign_eq_derivSignLeft hq hqb)))]
    simp only [eval_mul, sign_mul, hpa, hqa, hpb, hqb, derivSignLeft_mul, derivSignRight_mul]

/-- Inversion on a left-open, right-closed interval uses right-hand signs at both endpoints. -/
theorem _root_.Polynomial.two_mul_cauchyIndex_add_cauchyIndex_Ioc (p q : R[X])
    {a b : R} (hab : a ≤ b) :
    2 * (cauchyIndex p q (Ioc a b) + cauchyIndex q p (Ioc a b)) =
      ((p * q).derivSignRight b : ℤ) - (p * q).derivSignRight a := by
  first
  | rcases hab.eq_or_lt with rfl | hab
    · simp
    have hi (r s : R[X]) :
        cauchyIndex r s (Ioc a b) = cauchyIndex r s (Ioo a b) + cauchyJump r s b := by
      rw [← Ioo_insert_right hab, insert_eq, union_comm,
        cauchyIndex_union _ _ (disjoint_singleton_right.mpr (by simp)), cauchyIndex_singleton]
    have h := two_mul_cauchyIndex_add_cauchyIndex_Ioo p q hab
    have hj := two_mul_cauchyJump_add_cauchyJump p q b
    rw [hi, hi]
    linarith

/-- Inversion on a left-closed, right-open interval uses left-hand signs at both endpoints. -/
theorem _root_.Polynomial.two_mul_cauchyIndex_add_cauchyIndex_Ico (p q : R[X])
    {a b : R} (hab : a ≤ b) :
    2 * (cauchyIndex p q (Ico a b) + cauchyIndex q p (Ico a b)) =
      ((p * q).derivSignLeft b : ℤ) - (p * q).derivSignLeft a := by
  first
  | rcases hab.eq_or_lt with rfl | hab
    · simp
    have hi (r s : R[X]) :
        cauchyIndex r s (Ico a b) = cauchyJump r s a + cauchyIndex r s (Ioo a b) := by
      rw [← Ioo_insert_left hab, insert_eq,
        cauchyIndex_union _ _ (disjoint_singleton_left.mpr (by simp)), cauchyIndex_singleton]
    have h := two_mul_cauchyIndex_add_cauchyIndex_Ioo p q hab
    have hj := two_mul_cauchyJump_add_cauchyJump p q a
    rw [hi, hi]
    linarith

/-- Inversion on a closed interval uses the signs outside it, including when it is a singleton. -/
theorem _root_.Polynomial.two_mul_cauchyIndex_add_cauchyIndex_Icc (p q : R[X])
    {a b : R} (hab : a ≤ b) :
    2 * (cauchyIndex p q (Icc a b) + cauchyIndex q p (Icc a b)) =
      ((p * q).derivSignRight b : ℤ) - (p * q).derivSignLeft a := by
  first
  | have hi (r s : R[X]) :
        cauchyIndex r s (Icc a b) = cauchyJump r s a + cauchyIndex r s (Ioc a b) := by
      rw [← Ioc_insert_left hab, insert_eq,
        cauchyIndex_union _ _ (disjoint_singleton_left.mpr (by simp)), cauchyIndex_singleton]
    have h := two_mul_cauchyIndex_add_cauchyIndex_Ioc p q hab
    have hj := two_mul_cauchyJump_add_cauchyJump p q a
    rw [hi, hi]
    linarith

/-- **Euclidean recurrence on an open interval**, allowing arbitrary endpoint roots. -/
theorem _root_.Polynomial.two_mul_cauchyIndex_Ioo (p q : R[X]) {a b : R} (hab : a < b) :
    2 * cauchyIndex p q (Ioo a b) =
      ((p * q).derivSignLeft b : ℤ) - (p * q).derivSignRight a -
        2 * cauchyIndex q (p % q) (Ioo a b) := by
  first
  | rw [cauchyIndex_mod, ← two_mul_cauchyIndex_add_cauchyIndex_Ioo p q hab]
    ring

/-- Euclidean recurrence on a left-open, right-closed interval. -/
theorem _root_.Polynomial.two_mul_cauchyIndex_Ioc (p q : R[X]) {a b : R} (hab : a ≤ b) :
    2 * cauchyIndex p q (Ioc a b) =
      ((p * q).derivSignRight b : ℤ) - (p * q).derivSignRight a -
        2 * cauchyIndex q (p % q) (Ioc a b) := by
  first
  | rw [cauchyIndex_mod, ← two_mul_cauchyIndex_add_cauchyIndex_Ioc p q hab]
    ring

/-- Euclidean recurrence on a left-closed, right-open interval. -/
theorem _root_.Polynomial.two_mul_cauchyIndex_Ico (p q : R[X]) {a b : R} (hab : a ≤ b) :
    2 * cauchyIndex p q (Ico a b) =
      ((p * q).derivSignLeft b : ℤ) - (p * q).derivSignLeft a -
        2 * cauchyIndex q (p % q) (Ico a b) := by
  first
  | rw [cauchyIndex_mod, ← two_mul_cauchyIndex_add_cauchyIndex_Ico p q hab]
    ring

/-- Euclidean recurrence on a closed interval, including singleton intervals. -/
theorem _root_.Polynomial.two_mul_cauchyIndex_Icc (p q : R[X]) {a b : R} (hab : a ≤ b) :
    2 * cauchyIndex p q (Icc a b) =
      ((p * q).derivSignRight b : ℤ) - (p * q).derivSignLeft a -
        2 * cauchyIndex q (p % q) (Icc a b) := by
  first
  | rw [cauchyIndex_mod, ← two_mul_cauchyIndex_add_cauchyIndex_Icc p q hab]
    ring

end TauCeti
end -- closes the original EOF section from source line 29
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/CauchyIndex/Inversion.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/BigOperators/Finset/Filter.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Filtered products

Weakening the condition `P` of a filtered product over `s` to `P i ∨ i = c`, for a point `c`
with `¬P c`, multiplies the product by the factor at `c` exactly when `c ∈ s`. This is the
bookkeeping that adds a closed endpoint to a sum over the points of a finite set in an open
interval.

For a family `u` of square roots of `1` with levels `k : ι → ℕ`, the products
`∏_{i ∈ s} u i ^ (k i - j)` for all `j` determine the products of the `u i` of each level `m ≥ 1`:
if they all equal one, so do the level products.

## Main results

* `Finset.prod_filter_or_eq_of_not`, `Finset.sum_filter_or_eq_of_not`: adjoining one point to
  the condition of a filtered product or sum.
* `Finset.prod_filter_eq_one_of_forall_prod_pow_tsub_eq_one`: the level products of square roots
  of `1` are trivial when all their truncated power products are.
-/

public section

namespace TauCeti

/-- Adjoining a point `c` with `¬P c` to the condition `P` of a filtered product over `s`
multiplies it by the factor at `c` exactly when `c ∈ s`. -/
@[to_additive /-- Adjoining a point `c` with `¬P c` to the condition `P` of a filtered sum over
`s` adds the term at `c` exactly when `c ∈ s`. -/]
theorem _root_.Finset.prod_filter_or_eq_of_not {ι M : Type*} [DecidableEq ι] [CommMonoid M]
    (s : Finset ι) (f : ι → M) (P : ι → Prop) [DecidablePred P] {c : ι} (hc : ¬P c) :
    ∏ i ∈ s with P i ∨ i = c, f i = (∏ i ∈ s with P i, f i) * if c ∈ s then f c else 1 := by
  first
  | rw [Finset.filter_or, Finset.prod_union (Finset.disjoint_filter.mpr fun i _ hi (hic : i = c) =>
      hc (hic ▸ hi)), Finset.filter_eq']
    split_ifs <;> simp

/-- If `u i ^ 2 = 1` whenever `0 < k i`, and `∏_{i ∈ s} u i ^ (k i - j) = 1` for every `j`, then
the product of the `u i` with `k i = m` is `1` for every `m ≥ 1`. -/
theorem _root_.Finset.prod_filter_eq_one_of_forall_prod_pow_tsub_eq_one {ι M : Type*}
    [CommMonoid M] (s : Finset ι) (k : ι → ℕ) (u : ι → M) (hu : ∀ i ∈ s, 0 < k i → u i ^ 2 = 1)
    (h : ∀ j, ∏ i ∈ s, u i ^ (k i - j) = 1) {m : ℕ} (hm : 0 < m) :
    ∏ i ∈ s with k i = m, u i = 1 := by
  first
    -- Multiplying the identities at `j = m - 1` and `j = m` isolates the product over `k i ≥ m`,
    -- and the product over `k i = m` is a quotient of two such.
  | have hT (m : ℕ) (hm : 0 < m) : ∏ i ∈ s with m ≤ k i, u i = 1 := by
      calc ∏ i ∈ s with m ≤ k i, u i = ∏ i ∈ s, u i ^ ((k i - (m - 1)) + (k i - m)) := by
            rw [Finset.prod_filter]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            split_ifs with hmi
            · rw [show k i - (m - 1) + (k i - m) = 2 * (k i - m) + 1 by omega, pow_succ, pow_mul,
                hu i hi (by omega), one_pow, one_mul]
            · rw [show k i - (m - 1) + (k i - m) = 0 by omega, pow_zero]
        _ = 1 := by simp only [pow_add, Finset.prod_mul_distrib, h, one_mul]
    have h₁ : (s.filter (m ≤ k ·)).filter (k · = m) = s.filter (k · = m) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun i _ ↦ by omega
    have h₂ : (s.filter (m ≤ k ·)).filter (fun i ↦ ¬k i = m) = s.filter (m + 1 ≤ k ·) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun i _ ↦ by omega
    have hsplit := Finset.prod_filter_mul_prod_filter_not (s.filter (m ≤ k ·)) (k · = m) u
    rwa [h₁, h₂, hT m hm, hT (m + 1) m.succ_pos, mul_one] at hsplit

end TauCeti
end -- closes the original EOF section from source line 30
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/BigOperators/Finset/Filter.lean -/

/- BEGIN SOURCE: TauCeti/Data/List/SignVariations.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Leading signs and variations of lists

The first nonzero sign determines the change in sign variations when a nonzero
entry is prepended to a list. Dually, the last nonzero sign `List.lastSign` and
the first nonzero sign of a second list decide whether concatenation creates one
extra variation at the junction (`List.signVariations_append`). Consequences are
invariance under reversal and splitting the count at any nonzero entry. Finally,
scaling every entry by a nonzero element of an ordered ring, or a list of signs by a nonzero
sign, preserves the count.

These are the append and scaling laws for variations of sign sequences used in
the Sturm and Descartes counting arguments; see Basu–Pollack–Roy, *Algorithms
in Real Algebraic Geometry*, Chapter 2.
-/

public section

namespace List

variable {R : Type*} [Zero R] [LinearOrder R]

/-- The sign of the first nonzero entry of a list, or `0` if every entry is zero. -/
def firstSign (l : List R) : SignType :=
  ((l.filter (fun v => decide (v ≠ 0))).head?.map SignType.sign).getD 0

@[simp, grind =]
theorem firstSign_nil : firstSign ([] : List R) = 0 := (rfl)

@[simp, grind =]
theorem firstSign_zero_cons (l : List R) : firstSign (0 :: l) = firstSign l := by
  first
  | simp [firstSign]

@[simp, grind =]
theorem firstSign_cons_of_ne_zero {a : R} (l : List R) (ha : a ≠ 0) :
    firstSign (a :: l) = SignType.sign a := by
  first
  | simp [firstSign, ha]

/-- Prepending an entry `a` adds one sign variation exactly when its sign is
opposite the sign of the next surviving entry. -/
theorem signVariations_cons {a : R} (l : List R) :
    List.signVariations (a :: l) =
      (if SignType.sign a * firstSign l = -1 then 1 else 0) + List.signVariations l := by
  first
  | by_cases ha : a = 0
    · subst a
      simp
    · induction l with
      | nil => simp [firstSign]
      | cons b l ih =>
        by_cases hb : b = 0
        · subst b
          simpa only [List.signVariations_cons_zero_cons, List.signVariations_zero_cons,
            firstSign_zero_cons] using ih
        · rw [firstSign_cons_of_ne_zero l hb, List.signVariations_cons_cons_of_ne_zero l ha hb]
          have ha' : SignType.sign a ≠ 0 := by simpa using ha
          have hb' : SignType.sign b ≠ 0 := by simpa using hb
          have h : (if SignType.sign a = SignType.sign b then (0 : ℕ) else 1) =
              (if SignType.sign a * SignType.sign b = -1 then 1 else 0) := by
            revert ha' hb'
            cases SignType.sign a <;> cases SignType.sign b <;> decide
          rw [h, Nat.add_comm]

@[simp, grind =]
theorem firstSign_singleton (a : R) : firstSign [a] = SignType.sign a := by
  first
  | by_cases ha : a = 0
    · simp [ha]
    · exact firstSign_cons_of_ne_zero [] ha

/-- A list has leading sign `0` exactly when all its entries vanish. -/
theorem firstSign_eq_zero_iff {l : List R} : firstSign l = 0 ↔ ∀ x ∈ l, x = 0 := by
  first
  | induction l with
    | nil => simp
    | cons a l ih =>
      by_cases ha : a = 0
      · simp [ha, ih]
      · simp [ha]

/-- The leading sign of a concatenation is that of the first list, unless the
first list vanishes identically. -/
theorem firstSign_append (l₁ l₂ : List R) :
    firstSign (l₁ ++ l₂) = if firstSign l₁ = 0 then firstSign l₂ else firstSign l₁ := by
  first
  | induction l₁ with
    | nil => simp
    | cons a l ih =>
      by_cases ha : a = 0
      · simp [ha, ih]
      · simp [firstSign_cons_of_ne_zero _ ha, ha]

/-- A list whose entries all vanish has no sign variations. -/
theorem signVariations_eq_zero_of_forall_eq_zero {l : List R} (h : ∀ x ∈ l, x = 0) :
    List.signVariations l = 0 := by
  first
  | induction l with
    | nil => simp
    | cons a l ih =>
      rw [h a mem_cons_self, signVariations_zero_cons]
      exact ih fun x hx => h x (mem_cons_of_mem a hx)

/-- The sign of the last nonzero entry of a list, or `0` if every entry is zero. -/
def lastSign (l : List R) : SignType :=
  firstSign l.reverse

@[simp, grind =]
theorem firstSign_reverse (l : List R) : firstSign l.reverse = lastSign l := (rfl)

@[simp, grind =]
theorem lastSign_reverse (l : List R) : lastSign l.reverse = firstSign l := by
  first
  | rw [← firstSign_reverse, reverse_reverse]

@[simp, grind =]
theorem lastSign_nil : lastSign ([] : List R) = 0 := (rfl)

@[simp, grind =]
theorem lastSign_singleton (a : R) : lastSign [a] = SignType.sign a := by
  first
  | rw [← firstSign_reverse, reverse_singleton, firstSign_singleton]

/-- A list has trailing sign `0` exactly when all its entries vanish. -/
theorem lastSign_eq_zero_iff {l : List R} : lastSign l = 0 ↔ ∀ x ∈ l, x = 0 := by
  first
  | simp [← firstSign_reverse, firstSign_eq_zero_iff]

/-- The trailing sign of a concatenation is that of the second list, unless the
second list vanishes identically. -/
theorem lastSign_append (l₁ l₂ : List R) :
    lastSign (l₁ ++ l₂) = if lastSign l₂ = 0 then lastSign l₁ else lastSign l₂ := by
  first
  | simp only [← firstSign_reverse, reverse_append, firstSign_append]

/-- Prepending an entry determines the trailing sign only when the rest of the
list vanishes identically. -/
theorem lastSign_cons (a : R) (l : List R) :
    lastSign (a :: l) = if lastSign l = 0 then SignType.sign a else lastSign l := by
  first
  | rw [← singleton_append, lastSign_append, lastSign_singleton]

/-- A list has trailing sign `0` exactly when it has leading sign `0`. -/
theorem lastSign_eq_zero_iff_firstSign_eq_zero {l : List R} :
    lastSign l = 0 ↔ firstSign l = 0 := by
  first
  | rw [lastSign_eq_zero_iff, firstSign_eq_zero_iff]

/-- Concatenating two lists adds their sign variations, plus one exactly when the
last nonzero entry of the first list and the first nonzero entry of the second
have opposite signs. -/
theorem signVariations_append (l₁ l₂ : List R) :
    List.signVariations (l₁ ++ l₂) =
      List.signVariations l₁ + (if lastSign l₁ * firstSign l₂ = -1 then 1 else 0) +
        List.signVariations l₂ := by
  first
  | induction l₁ with
    | nil => simp
    | cons a l ih =>
      by_cases hl : firstSign l = 0
      · simp [signVariations_cons, firstSign_append, lastSign_cons, ih, hl,
          lastSign_eq_zero_iff_firstSign_eq_zero.mpr hl,
          signVariations_eq_zero_of_forall_eq_zero (firstSign_eq_zero_iff.mp hl)]
      · simp [signVariations_cons, firstSign_append, lastSign_cons, ih, hl,
          lastSign_eq_zero_iff_firstSign_eq_zero.not.mpr hl]
        omega

/-- Reversing a list does not change its sign variations. -/
@[simp]
theorem signVariations_reverse (l : List R) :
    List.signVariations l.reverse = List.signVariations l := by
  first
  | induction l with
    | nil => simp
    | cons a l ih =>
      simp [signVariations_append, signVariations_cons, ih, mul_comm]
      omega

/-- The sign variations of a list split at any nonzero entry. -/
theorem signVariations_append_cons_of_ne_zero (l₁ l₂ : List R) {a : R} (ha : a ≠ 0) :
    List.signVariations (l₁ ++ a :: l₂) =
      List.signVariations (l₁ ++ [a]) + List.signVariations (a :: l₂) := by
  first
  | rw [signVariations_append, signVariations_append, firstSign_cons_of_ne_zero _ ha,
      firstSign_singleton, signVariations_singleton, add_zero]

end List

namespace List

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Multiplying every entry on the left by a nonzero constant preserves the sign
variations. -/
theorem signVariations_map_mul_left (l : List R) {c : R} (hc : c ≠ 0) :
    List.signVariations (l.map (c * ·)) = List.signVariations l := by
  first
  | rcases hc.lt_or_gt with hc | hc
    · exact signVariations_map_of_sign_eq_neg (fun x => by rw [sign_mul, sign_neg hc, neg_one_mul]) l
    · exact signVariations_map (fun x => by rw [sign_mul, sign_pos hc, one_mul]) l

/-- Multiplying every entry of a list of signs on the left by a nonzero sign preserves the sign
variations. -/
theorem signVariations_map_signType_mul_left (l : List SignType) {s : SignType} (hs : s ≠ 0) :
    List.signVariations (l.map (s * ·)) = List.signVariations l := by
  first
  | cases s
    · exact absurd rfl hs
    · exact signVariations_map_of_sign_eq_neg (by decide) l
    · exact signVariations_map (by decide) l

end List
end -- closes the original EOF section from source line 25
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/List/SignVariations.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/Signs.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Sign bookkeeping for abstract Sturm chains

Zero-skipping variations are unchanged when an interior zero has neighbors of
opposite signs. This bookkeeping works over a strictly ordered ring. The closing
constancy lemma uses the intermediate value property of a real closed field.

The variations `TauCeti.Sturm.signVariationsAt` of a polynomial list at a point inherit the
append, negation, scaling and zero-deletion laws of `List.signVariations`: they split at any
entry that does not vanish at the point, and are unchanged by negating every entry, by
multiplying every entry by a polynomial that does not vanish at the point, and by deleting the
entries that do.
-/

public section

namespace TauCeti.Sturm

open List

section Signs

variable {R : Type*} [Zero R] [LinearOrder R]

/-- A local sign-pattern relation between two lists: they agree entry by
entry except that a nonzero entry flanked by two opposite-sign neighbours may
collapse to `0`. Such a collapse is variation-neutral, so `List.signVariations` and
the leading sign are preserved (`SignRelation.signVariations_eq`). -/
private inductive SignRelation : List R → List R → Prop
  | nil : SignRelation [] []
  | same {x y : R} {l m : List R} (hx : x ≠ 0) (hy : y ≠ 0)
      (hs : SignType.sign x = SignType.sign y) (h : SignRelation l m) :
      SignRelation (x :: l) (y :: m)
  | collapse {x X x' : R} {l m : List R} {y y' : R}
      (hx : x ≠ 0) (hX : X ≠ 0) (hy' : y' ≠ 0)
      (hsx : SignType.sign x = SignType.sign x')
      (hsy : SignType.sign y = SignType.sign y')
      (hopp : SignType.sign x * SignType.sign y = -1)
      (h : SignRelation (y :: l) (y' :: m)) :
      SignRelation (x :: X :: y :: l) (x' :: 0 :: y' :: m)

private theorem sign_changes_of_opposite (u v w : SignType) (huw : u * w = -1) (hv : v ≠ 0) :
    (if u * v = -1 then (1 : ℕ) else 0) + (if v * w = -1 then 1 else 0) = 1 := by
  first
  | revert huw hv; revert u v w; decide

/-- Lists related by `SignRelation` have equal sign variations and equal leading signs. -/
private theorem SignRelation.signVariations_eq {L M : List R} (h : SignRelation L M) :
    List.signVariations L = List.signVariations M ∧ firstSign L = firstSign M := by
  first
  | induction h with
    | nil => exact ⟨rfl, rfl⟩
    | @same x y l m hx hy hs _ ih =>
      refine ⟨?_, ?_⟩
      · rw [signVariations_cons l, signVariations_cons m, ih.1, ih.2, hs]
      · rw [firstSign_cons_of_ne_zero l hx, firstSign_cons_of_ne_zero m hy, hs]
    | @collapse x X x' l m y y' hx hX hy' hsx hsy hopp h ih =>
      have hy : y ≠ 0 := by
        intro hy0; rw [hy0, sign_zero, mul_zero] at hopp; exact absurd hopp (by decide)
      have hx' : x' ≠ 0 := by
        intro hx0; rw [hx0, sign_zero] at hsx; exact hx (sign_eq_zero_iff.mp hsx)
      refine ⟨?_, ?_⟩
      · rw [signVariations_cons (X :: y :: l),
          firstSign_cons_of_ne_zero (y :: l) hX, signVariations_cons (y :: l),
          firstSign_cons_of_ne_zero l hy]
        rw [signVariations_cons (0 :: y' :: m),
          firstSign_zero_cons (y' :: m), firstSign_cons_of_ne_zero m hy',
          List.signVariations_zero_cons]
        rw [← add_assoc, ih.1]
        congr 1
        rw [← hsx, ← hsy, ite_eq_left hopp]
        exact sign_changes_of_opposite _ _ _ hopp (fun h => hX (sign_eq_zero_iff.mp h))
      · rw [firstSign_cons_of_ne_zero (X :: y :: l) hx,
          firstSign_cons_of_ne_zero (0 :: y' :: m) hx', hsx]

end Signs

section Polynomials

section Basic

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The zero-skipping variations of a polynomial list at a point. -/
noncomputable def signVariationsAt (cs : List (Polynomial R)) (x : R) : ℕ :=
  List.signVariations (cs.map (Polynomial.eval x))

/-- Variations are computed on the list of evaluations. -/
theorem signVariationsAt_def (cs : List (Polynomial R)) (x : R) :
    signVariationsAt cs x = List.signVariations (cs.map (Polynomial.eval x)) := (rfl)

@[simp, grind =]
theorem signVariationsAt_nil (x : R) : signVariationsAt [] x = 0 := by simp [signVariationsAt_def]

@[simp, grind =]
theorem signVariationsAt_singleton (p : Polynomial R) (x : R) : signVariationsAt [p] x = 0 := by
  first
  | simp [signVariationsAt_def]

/-- Prepending an evaluation contributes one variation exactly when its
sign is opposite to the first nonzero sign of the remaining evaluations. -/
theorem signVariationsAt_cons (cs : List (Polynomial R)) {p : Polynomial R} {x : R}
    : signVariationsAt (p :: cs) x =
      (if SignType.sign (p.eval x) * List.firstSign (cs.map (Polynomial.eval x)) = -1
        then 1 else 0) + signVariationsAt cs x := by
  first
  | rw [signVariationsAt_def, List.map_cons, List.signVariations_cons,
      signVariationsAt_def]

/-- Ordered coefficient embeddings preserve variations at the corresponding evaluation point. -/
@[simp]
theorem signVariationsAt_map {S : Type*} [Semiring S] [LinearOrder S]
    (cs : List (Polynomial R)) (f : R →+* S) (hf : StrictMono f) (x : R) :
    signVariationsAt (cs.map (Polynomial.map f)) (f x) = signVariationsAt cs x := by
  first
  | rw [signVariationsAt_def, signVariationsAt_def]
    apply List.signVariations_congr
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun p _ ↦ p.sign_eval_map f hf x

/-- The variations at `x` of a concatenation are those of the two parts, plus one exactly when
the last nonzero value of the first part and the first nonzero value of the second part have
opposite signs. -/
theorem signVariationsAt_append (cs ds : List (Polynomial R)) (x : R) :
    signVariationsAt (cs ++ ds) x =
      signVariationsAt cs x +
        (if List.lastSign (cs.map (Polynomial.eval x)) *
            List.firstSign (ds.map (Polynomial.eval x)) = -1 then 1 else 0) +
        signVariationsAt ds x := by
  first
  | simp only [signVariationsAt_def, List.map_append, List.signVariations_append]

/-- The variations at `x` split at any entry that does not vanish at `x`. -/
theorem signVariationsAt_append_cons_of_eval_ne_zero (cs ds : List (Polynomial R))
    {p : Polynomial R} {x : R} (hp : p.eval x ≠ 0) :
    signVariationsAt (cs ++ p :: ds) x =
      signVariationsAt (cs ++ [p]) x + signVariationsAt (p :: ds) x := by
  first
  | simpa only [signVariationsAt_def, List.map_append, List.map_cons, List.map_nil] using
      List.signVariations_append_cons_of_ne_zero _ _ hp

/-- Deleting the entries that vanish at `x` does not change the variations at `x`. -/
@[simp]
theorem signVariationsAt_filter_eval_ne_zero (cs : List (Polynomial R)) (x : R) :
    signVariationsAt (cs.filter fun p ↦ !decide (p.eval x = 0)) x = signVariationsAt cs x := by
  first
  | rw [signVariationsAt_def, signVariationsAt_def,
      ← List.signVariations_filter_ne_zero (cs.map _), List.filter_map]
    simp [Function.comp_def]

end Basic

section Neg

variable {R : Type*} [Ring R] [LinearOrder R] [AddLeftStrictMono R]

/-- Negating every entry does not change the variations at a point. -/
@[simp]
theorem signVariationsAt_map_neg (cs : List (Polynomial R)) (x : R) :
    signVariationsAt (cs.map Neg.neg) x = signVariationsAt cs x := by
  first
  | simpa only [signVariationsAt_def, List.map_map, Function.comp_def, Polynomial.eval_neg] using
      List.signVariations_map_of_sign_eq_neg Left.sign_neg (cs.map (Polynomial.eval x))

end Neg

section OrderedCommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Multiplying every entry by a polynomial that does not vanish at the point
preserves the sign variations at that point. -/
theorem signVariationsAt_map_mul (cs : List (Polynomial R)) {d : Polynomial R} {x : R}
    (hd : d.eval x ≠ 0) : signVariationsAt (cs.map (d * ·)) x = signVariationsAt cs x := by
  first
  | simp only [signVariationsAt_def]
    have heq : (cs.map (d * ·)).map (Polynomial.eval x) =
        (cs.map (Polynomial.eval x)).map (d.eval x * ·) := by simp [List.map_map, Function.comp_def]
    rw [heq, List.signVariations_map_mul_left _ hd]

end OrderedCommRing

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Evaluation hypotheses that persist when entries are removed from the front.
Nonvanishing of the first entry at `r` is supplied separately to the induction. -/
private structure EvalSigns (a r : R) (cs : List (Polynomial R)) : Prop where
  nonzero : ∀ q ∈ cs, q.eval a ≠ 0
  last : ∀ q, cs.getLast? = some q → q.eval r ≠ 0
  alternate : ∀ (i : ℕ) (q0 q1 q2 : Polynomial R), cs[i]? = some q0 →
    cs[i + 1]? = some q1 → cs[i + 2]? = some q2 → q1.eval r = 0 →
    q0.eval r * q2.eval r < 0
  same : ∀ q ∈ cs, q.eval r ≠ 0 → SignType.sign (q.eval a) = SignType.sign (q.eval r)

omit [IsStrictOrderedRing R] in
private theorem EvalSigns.tail {a r : R} {p : Polynomial R} {cs : List (Polynomial R)}
    (h : EvalSigns a r (p :: cs)) : EvalSigns a r cs where
  nonzero q hq := h.nonzero q (List.mem_cons_of_mem _ hq)
  last q hq := by
    first
    | cases cs with
      | nil => simp at hq
      | cons q0 rest => exact h.last q (by simpa using hq)
  alternate i q0 q1 q2 h0 h1 h2 :=
    h.alternate (i + 1) q0 q1 q2 (by simpa using h0) (by simpa using h1) (by simpa using h2)
  same q hq := h.same q (List.mem_cons_of_mem _ hq)

-- Induct along the list: a zero second entry collapses between opposite signs;
-- otherwise the first entries match and the induction continues on the tail.
private theorem signRelation_eval (a r : R) :
    ∀ (cs : List (Polynomial R)), EvalSigns a r cs →
      (∀ q, cs.head? = some q → q.eval r ≠ 0) →
      SignRelation (cs.map (Polynomial.eval a)) (cs.map (Polynomial.eval r))
  | [], _, _ => SignRelation.nil
  | [q0], h, hfront => by
      have hr : q0.eval r ≠ 0 := hfront q0 rfl
      exact SignRelation.same (h.nonzero q0 (by simp)) hr (h.same q0 (by simp) hr) SignRelation.nil
  | q0 :: q1 :: rest, h, hfront => by
      have hr0 : q0.eval r ≠ 0 := hfront q0 rfl
      have ha0 : q0.eval a ≠ 0 := h.nonzero q0 (by simp)
      by_cases hq1 : q1.eval r = 0
      · cases rest with
        | nil => exact absurd hq1 (h.last q1 (by simp))
        | cons q2 rest' =>
            have hoppR := h.alternate 0 q0 q1 q2 rfl rfl rfl hq1
            have hn0 := left_ne_zero_of_mul hoppR.ne
            have hn2 := right_ne_zero_of_mul hoppR.ne
            have hsx := h.same q0 (by simp) hn0
            have hsy := h.same q2 (by simp) hn2
            have hoppA : SignType.sign (q0.eval a) * SignType.sign (q2.eval a) = -1 := by
              first
              | rw [hsx, hsy, ← sign_mul, sign_eq_neg_one_iff]
                exact hoppR
            have hfront' : ∀ q, (q2 :: rest').head? = some q → q.eval r ≠ 0 := by
              first
              | intro q hq
                cases hq
                exact hn2
            have ih := signRelation_eval a r (q2 :: rest') h.tail.tail hfront'
            simp only [List.map_cons] at ih ⊢
            rw [hq1]
            exact SignRelation.collapse ha0 (h.nonzero q1 (by simp)) hn2 hsx hsy hoppA ih
      · have hfront' : ∀ q, (q1 :: rest).head? = some q → q.eval r ≠ 0 := by
          first
          | intro q hq
            cases hq
            exact hq1
        have ih := signRelation_eval a r (q1 :: rest) h.tail hfront'
        simp only [List.map_cons] at ih ⊢
        exact SignRelation.same ha0 hr0 (h.same q0 (by simp) hr0) ih

/-- Evaluations at `a` and `r` have the same variation count if no entry
vanishes at `a`, the first and last entries do not vanish at `r`, zeros at `r`
have nonvanishing opposite-sign neighbours, and the surviving signs agree. -/
theorem signVariationsAt_eq_of_alternate (cs : List (Polynomial R)) (a r : R)
    (hne : ∀ q ∈ cs, q.eval a ≠ 0)
    (hfront : ∀ q, cs.head? = some q → q.eval r ≠ 0)
    (hlast : ∀ q, cs.getLast? = some q → q.eval r ≠ 0)
    (halt : ∀ (i : ℕ) (q0 q1 q2 : Polynomial R), cs[i]? = some q0 →
      cs[i + 1]? = some q1 → cs[i + 2]? = some q2 → q1.eval r = 0 →
      q0.eval r * q2.eval r < 0)
    (hsame : ∀ q ∈ cs, q.eval r ≠ 0 →
      SignType.sign (q.eval a) = SignType.sign (q.eval r)) :
    signVariationsAt cs a = signVariationsAt cs r :=
  (signRelation_eval a r cs ⟨hne, hlast, halt, hsame⟩ hfront).signVariations_eq.1

end OrderedRing

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Variations are constant if no chain entry vanishes on the interval. -/
theorem signVariationsAt_const (cs : List (Polynomial R)) {a b : R} (hab : a ≤ b)
    (hz : ∀ q ∈ cs, ∀ x ∈ Set.Icc a b, q.eval x ≠ 0) :
    signVariationsAt cs a = signVariationsAt cs b := by
  first
  | apply List.signVariations_congr
    simp only [List.map_map]
    exact List.map_congr_left fun q hq => Polynomial.sign_eval_const q hab (hz q hq)

end Polynomials

end TauCeti.Sturm
end -- closes the original EOF section from source line 24
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/Signs.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/Local.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Local variation jumps for alternating polynomial chains

`IsAlternating` records the sign conditions of a chain whose last entry has no roots.
Interior zeros preserve sign variations. Crossing a simple root of the first
entry changes the variation by the sign of its derivative times the second entry.
These local identities supply the signed root sum in `Sturm.Sum`.
-/

public section

namespace TauCeti.Sturm

open _root_.Polynomial List

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A alternating chain has opposite neighbors at every interior zero and
no real zero in its last entry. These are the properties of a signed remainder
chain after its common polynomial factor has been removed. -/
structure IsAlternating (cs : List (Polynomial R)) : Prop where
  /-- Every entry is a nonzero polynomial. -/
  nonzero : ∀ q ∈ cs, q ≠ 0
  /-- The terminal polynomial has no root in the coefficient ring. -/
  last : ∀ q, cs.getLast? = some q → ∀ r, q.eval r ≠ 0
  /-- At an interior zero the adjacent values are nonzero and have opposite signs. -/
  alternate : ∀ (i : ℕ) (q0 q1 q2 : Polynomial R), cs[i]? = some q0 →
    cs[i + 1]? = some q1 → cs[i + 2]? = some q2 → ∀ r, q1.eval r = 0 →
    q0.eval r * q2.eval r < 0

namespace IsAlternating

omit [IsStrictOrderedRing R] in
theorem tail {p : Polynomial R} {cs : List (Polynomial R)} (h : IsAlternating (p :: cs)) :
    IsAlternating cs where
  nonzero q hq := h.nonzero q (List.mem_cons_of_mem _ hq)
  last q hq r := by
    first
    | cases cs with
      | nil => simp at hq
      | cons q0 rest => exact h.last q (by simpa using hq) r
  alternate i q0 q1 q2 h0 h1 h2 r hz :=
    h.alternate (i + 1) q0 q1 q2
      (by simpa using h0) (by simpa using h1) (by simpa using h2) r hz

/-- A alternating chain has the same variations at two points if no entry vanishes
at the first, the head does not vanish at the second, and all surviving signs agree. -/
theorem signVariationsAt_eq {cs : List (Polynomial R)} (h : IsAlternating cs) (a r : R)
    (hne : ∀ q ∈ cs, q.eval a ≠ 0)
    (hfront : ∀ q, cs.head? = some q → q.eval r ≠ 0)
    (hsame : ∀ q ∈ cs, q.eval r ≠ 0 →
      SignType.sign (q.eval a) = SignType.sign (q.eval r)) :
    signVariationsAt cs a = signVariationsAt cs r :=
  signVariationsAt_eq_of_alternate cs a r hne hfront (fun q hq => h.last q hq r)
    (fun i q0 q1 q2 h0 h1 h2 => h.alternate i q0 q1 q2 h0 h1 h2 r) hsame

omit [IsStrictOrderedRing R] in
/-- Consecutive entries of a alternating chain cannot both vanish. -/
theorem second_eval_ne_zero {p q : Polynomial R} {cs : List (Polynomial R)}
    (h : IsAlternating (p :: q :: cs)) {r : R} (hr : p.eval r = 0) : q.eval r ≠ 0 := by
  first
  | cases cs with
    | nil => exact h.last q (by simp) r
    | cons s cs =>
      intro hq
      exact left_ne_zero_of_mul (h.alternate 0 p q s rfl rfl rfl r hq).ne hr

end IsAlternating

end OrderedRing

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

namespace IsAlternating

/-- Crossing isolated interior zeros does not change variations. -/
theorem signVariationsAt_nonroot {cs : List (Polynomial R)} (h : IsAlternating cs) {a r b : R}
    (har : a < r) (hrb : r < b)
    (hfront : ∀ q, cs.head? = some q → q.eval r ≠ 0)
    (hz : ∀ q ∈ cs, ∀ x ∈ Set.Icc a b, x ≠ r → q.eval x ≠ 0) :
    signVariationsAt cs a = signVariationsAt cs r ∧
      signVariationsAt cs r = signVariationsAt cs b := by
  first
  | have hab := (har.trans hrb).le
    constructor
    · refine h.signVariationsAt_eq a r
        (fun q hq => hz q hq a ⟨le_rfl, hab⟩ har.ne) hfront ?_
      intro q hq hqr
      exact (q.signs_at_nonroot har hrb hqr (hz q hq)).1
    · symm
      refine h.signVariationsAt_eq b r
        (fun q hq => hz q hq b ⟨hab, le_rfl⟩ hrb.ne.symm) hfront ?_
      intro q hq hqr
      exact (q.signs_at_nonroot har hrb hqr (hz q hq)).2

/-- At a simple root of the head, the variation jump is the sign of the
product of the head derivative and the second entry. -/
theorem root_jump {p q : Polynomial R} {cs : List (Polynomial R)}
    (h : IsAlternating (p :: q :: cs)) {a r b : R} (har : a < r) (hrb : r < b)
    (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
    (hz : ∀ s ∈ p :: q :: cs, ∀ x ∈ Set.Icc a b, x ≠ r → s.eval x ≠ 0) :
    (signVariationsAt (p :: q :: cs) a : ℤ) - signVariationsAt (p :: q :: cs) b =
      (SignType.sign (p.derivative.eval r * q.eval r) : ℤ) := by
  first
  | have hq := h.second_eval_ne_zero hr
    have hab := (har.trans hrb).le
    have ht := h.tail.signVariationsAt_nonroot har hrb
      (fun s hs => by cases hs; simpa using hq)
      (fun s hs => hz s (List.mem_cons_of_mem _ hs))
    have hpz := hz p (by simp)
    obtain ⟨hpa, hpb⟩ := Polynomial.signs_at_root p har hrb hr hd hpz
    obtain ⟨hqa, hqb⟩ := q.signs_at_nonroot har hrb hq (hz q (by simp))
    have hqa0 := hz q (by simp) a ⟨le_rfl, hab⟩ har.ne
    have hqb0 := hz q (by simp) b ⟨hab, le_rfl⟩ hrb.ne.symm
    have ha : signVariationsAt (p :: q :: cs) a =
        (if -SignType.sign (p.derivative.eval r * q.eval r) = -1 then 1 else 0) +
        signVariationsAt (q :: cs) a := by
      rw [signVariationsAt_cons, List.map_cons, firstSign_cons_of_ne_zero _ hqa0,
        hpa, hqa, neg_mul, ← sign_mul]
    have hb : signVariationsAt (p :: q :: cs) b =
        (if SignType.sign (p.derivative.eval r * q.eval r) = -1 then 1 else 0) +
        signVariationsAt (q :: cs) b := by
      rw [signVariationsAt_cons, List.map_cons, firstSign_cons_of_ne_zero _ hqb0,
        hpb, hqb, ← sign_mul]
    rw [ha, hb, ht.1.trans ht.2, Nat.cast_add, Nat.cast_add]
    have numeric (s : SignType) :
        ((if -s = -1 then 1 else 0 : ℕ) : ℤ) -
          ((if s = -1 then 1 else 0 : ℕ) : ℤ) = (s : ℤ) := by
      cases s <;> decide
    have := numeric (SignType.sign (p.derivative.eval r * q.eval r))
    omega


end IsAlternating

end TauCeti.Sturm
end -- closes the original EOF section from source line 18
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/Local.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/Sequence.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Entries of a Sturm sequence

Reading a missing second entry as zero recovers the second input uniformly,
including the singleton sequence with zero second input. Each entry after the second is the
negated remainder of its two predecessors, and from the second entry on the degrees strictly
decrease. These facts let results about one Euclidean step be propagated along the whole
sequence.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Mapping coefficients through a field homomorphism maps every entry of the signed
Euclidean remainder sequence, including when either input is zero. -/
@[simp]
theorem sturmSeq_map {L : Type*} [Field L] [DecidableEq L]
    (p q : K[X]) (f : K →+* L) :
    sturmSeq (p.map f) (q.map f) = (sturmSeq p q).map (Polynomial.map f) := by
  first
  | induction p, q using sturmSeq.induct with
    | case1 q => simp
    | case2 p q hp ih =>
      rw [sturmSeq_cons (map_ne_zero hp), sturmSeq_cons hp, List.map_cons,
        ← Polynomial.map_neg, ← map_mod, ih]

/-- A nonzero-headed Sturm sequence has its second input as its second entry,
with zero representing the missing entry of a singleton sequence. -/
@[simp, grind =]
theorem getD_getElem?_sturmSeq {p : K[X]} (hp : p ≠ 0) (q : K[X]) :
    (sturmSeq p q)[1]?.getD 0 = q := by
  first
  | rw [← List.head?_tail]
    rw [sturmSeq_cons hp, List.tail_cons]
    by_cases hq : q = 0
    · simp only [hq, sturmSeq_zero_left, List.head?_nil, Option.getD_none]
    · simp only [head?_sturmSeq hq, Option.getD_some]

/-- An entry at index zero of a Sturm sequence is its first input. -/
theorem eq_of_getElem?_zero_sturmSeq {p q a : K[X]}
    (ha : (sturmSeq p q)[0]? = some a) : a = p := by
  first
  | have hp : p ≠ 0 := by rintro rfl; simp at ha
    simpa [sturmSeq_cons hp] using ha.symm

/-- An entry at index one of a Sturm sequence is its second input. -/
theorem eq_of_getElem?_one_sturmSeq {p q b : K[X]}
    (hb : (sturmSeq p q)[1]? = some b) : b = q := by
  first
  | have hp : p ≠ 0 := by rintro rfl; simp at hb
    have h := congrArg (fun o ↦ o.getD 0) hb
    simpa only [getD_getElem?_sturmSeq hp, Option.getD_some] using h.symm

/-- If a Sturm sequence has an entry at a successor index, it has a preceding entry. -/
theorem exists_getElem?_sturmSeq_of_succ {p q s : K[X]} {i : ℕ}
    (hs : (sturmSeq p q)[i + 1]? = some s) : ∃ a, (sturmSeq p q)[i]? = some a := by
  first
  | have hi := (List.getElem?_eq_some_iff.mp hs).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- Every entry of a Sturm sequence after the second is the negated remainder of its two
predecessors. -/
theorem eq_neg_mod_of_getElem?_sturmSeq {p q a b c : K[X]} {i : ℕ}
    (ha : (sturmSeq p q)[i]? = some a) (hb : (sturmSeq p q)[i + 1]? = some b)
    (hc : (sturmSeq p q)[i + 2]? = some c) : c = -a % b := by
  first
  | induction p, q using sturmSeq.induct generalizing i with
    | case1 q => simp at ha
    | case2 p q hp ih =>
      rw [sturmSeq_cons hp] at ha hb hc
      rcases i with _ | i
      · have hq : q ≠ 0 := by
          rintro rfl
          simp at hb
        have hr : -p % q ≠ 0 := by
          rintro hr
          simp [sturmSeq_cons hq, hr] at hc
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        simp only [List.getElem?_cons_succ, sturmSeq_cons hq, List.getElem?_cons_zero,
          Option.some.injEq] at hb
        simp only [List.getElem?_cons_succ, sturmSeq_cons hq, sturmSeq_cons hr,
          List.getElem?_cons_zero, Option.some.injEq] at hc
        rw [← ha, ← hb, ← hc]
      · exact ih ha hb hc

/-- From the second entry on, the degrees of the entries of a Sturm sequence strictly
decrease. The first two entries are unconstrained. -/
theorem natDegree_lt_of_getElem?_sturmSeq {p q s t : K[X]} {i : ℕ}
    (hs : (sturmSeq p q)[i + 1]? = some s) (ht : (sturmSeq p q)[i + 2]? = some t) :
    t.natDegree < s.natDegree := by
  first
  | induction p, q using sturmSeq.induct generalizing i with
    | case1 q => simp at hs
    | case2 p q hp ih =>
      rw [sturmSeq_cons hp] at hs ht
      rcases i with _ | i
      · have hq : q ≠ 0 := by
          rintro rfl
          simp at hs
        have hr : -p % q ≠ 0 := by
          rintro hr
          simp [sturmSeq_cons hq, hr] at ht
        simp only [List.getElem?_cons_succ, sturmSeq_cons hq, List.getElem?_cons_zero,
          Option.some.injEq] at hs
        simp only [List.getElem?_cons_succ, sturmSeq_cons hq, sturmSeq_cons hr,
          List.getElem?_cons_zero, Option.some.injEq] at ht
        rw [← hs, ← ht]
        exact natDegree_lt_natDegree hr (degree_mod_lt _ hq)
      · exact ih hs ht

/-- If the second input has degree at most that of the first, then so does every entry of the
Sturm sequence. -/
theorem natDegree_le_of_mem_sturmSeq {p q s : K[X]} (hs : s ∈ sturmSeq p q)
    (hq : q.natDegree ≤ p.natDegree) : s.natDegree ≤ p.natDegree := by
  first
  | induction p, q using sturmSeq.induct with
    | case1 q => simp at hs
    | case2 p q hp ih =>
      rw [sturmSeq_cons hp, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact le_rfl
      · by_cases hq0 : q = 0
        · simp [hq0] at hs
        · exact (ih hs (natDegree_le_natDegree (degree_mod_lt _ hq0).le)).trans hq

end Polynomial
end -- closes the original EOF section from source line 19
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/Sequence.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/SignedRemainders.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Positive-scaled signed remainder chains

The defining relations allow pseudo-remainder scaling. The terminal entry
may be nonconstant; no coprimality is imposed on the first two entries.

`Polynomial.sturmSeq` satisfies these relations. The relational formulation also
allows positive pseudo-remainder scalings without changing root sign sums.
-/

public section

namespace TauCeti.Sturm

open _root_.Polynomial

variable {R : Type*} [Field R] [LinearOrder R]

/-- A positively scaled signed remainder identity. -/
def IsRemainder (p q r : Polynomial R) : Prop :=
  ∃ a b : R, ∃ u : Polynomial R, 0 < a ∧ 0 < b ∧ C a * p = u * q - C b * r

/-- The algebraic relations of a signed remainder chain, including its exact
termination. Degree descent is needed to construct such a chain, but not to
verify its signed root-sum identity. -/
structure IsSignedRemainderSeq (cs : List (Polynomial R)) : Prop where
  /-- Every entry is a nonzero polynomial. -/
  nonzero : ∀ p ∈ cs, p ≠ 0
  /-- Successive triples satisfy a positively scaled signed remainder identity. -/
  relation : ∀ (i : ℕ) (p q r : Polynomial R), cs[i]? = some p →
    cs[i + 1]? = some q → cs[i + 2]? = some r → IsRemainder p q r
  /-- The final remainder vanishes, so the last entry divides its predecessor. -/
  terminal : ∀ pre p q, cs = pre ++ [p, q] → q ∣ p

namespace IsRemainder

/-- Construct the signed remainder relation from positive scalings and a polynomial identity. -/
theorem of_identity {p q r : Polynomial R} (a b : R) (u : Polynomial R)
    (ha : 0 < a) (hb : 0 < b) (heq : C a * p = u * q - C b * r) : IsRemainder p q r :=
  ⟨a, b, u, ha, hb, heq⟩

/-- A signed remainder relation supplies positive scalings and its polynomial identity. -/
theorem exists_identity {p q r : Polynomial R} (h : IsRemainder p q r) :
    ∃ a b : R, ∃ u : Polynomial R, 0 < a ∧ 0 < b ∧ C a * p = u * q - C b * r := h

/-- A common divisor of the two later entries divides the earlier entry. -/
theorem dvd {p q r d : Polynomial R} (h : IsRemainder p q r) (hq : d ∣ q) (hr : d ∣ r) :
    d ∣ p := by
  first
  | obtain ⟨a, b, u, ha, _, heq⟩ := h.exists_identity
    have hu : IsUnit (C a) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha.ne')
    apply hu.dvd_mul_left.mp
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hr _)

/-- Cancel a nonzero common polynomial factor from a signed remainder identity. -/
theorem cancel {d p q r : Polynomial R} (hd : d ≠ 0)
    (h : IsRemainder (d * p) (d * q) (d * r)) : IsRemainder p q r := by
  first
  | obtain ⟨a, b, u, ha, hb, heq⟩ := h.exists_identity
    refine IsRemainder.of_identity a b u ha hb (mul_left_cancel₀ hd ?_)
    calc
      d * (C a * p) = C a * (d * p) := by ring
      _ = u * (d * q) - C b * (d * r) := heq
      _ = d * (u * q - C b * r) := by ring

variable [IsStrictOrderedRing R]

/-- At a zero of the middle entry, the neighbors have opposite signs,
provided the right neighbor does not vanish. -/
theorem alternate {p q r : Polynomial R} (h : IsRemainder p q r) {x : R}
    (hq : q.eval x = 0) (hr : r.eval x ≠ 0) :
    p.eval x * r.eval x < 0 := by
  first
  | obtain ⟨a, b, u, ha, hb, heq⟩ := h.exists_identity
    have he := congrArg (Polynomial.eval x) heq
    simp only [eval_mul, eval_C, eval_sub, hq, mul_zero, zero_sub] at he
    rcases lt_or_gt_of_ne hr with hr | hr
    · have hp' : 0 < p.eval x := (mul_pos_iff_of_pos_left ha).mp (by
        rw [he]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hb hr))
      exact mul_neg_of_pos_of_neg hp' hr
    · have hn : a * p.eval x < 0 := by
        rw [he]; exact neg_neg_of_pos (mul_pos hb hr)
      have hp' : p.eval x < 0 := by
        by_contra! hp
        exact (mul_nonneg ha.le hp).not_gt hn
      exact mul_neg_of_neg_of_pos hp' hr

end IsRemainder

namespace IsSignedRemainderSeq

/-- A nonzero polynomial alone forms a signed remainder sequence. -/
theorem singleton {p : Polynomial R} (hp : p ≠ 0) : IsSignedRemainderSeq [p] where
  nonzero := by simpa
  relation i p0 p1 p2 _ _ h2 := by
    first
    | have hi : i + 2 < 1 := by
        simpa using (List.getElem?_eq_some_iff.mp h2).1
      omega
  terminal pre p0 p1 heq := by
    first
    | have := congrArg List.length heq
      simp only [List.length_cons, List.length_nil, List.length_append] at this
      omega

/-- A two-entry chain terminates when its second polynomial divides its first. -/
theorem pair {p q : Polynomial R} (hp : p ≠ 0) (hdvd : q ∣ p) :
    IsSignedRemainderSeq [p, q] where
  nonzero s hs := by
    first
    | have hq : q ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ hdvd))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hp
      · exact hq
  relation i p0 p1 p2 _ _ h2 := by
    first
    | have hi : i + 2 < 2 := by
        have := List.getElem?_eq_some_iff.mp h2
        simpa using this.1
      omega
  terminal pre p0 p1 heq := by
    first
    | have hlen : 2 = pre.length + 2 := by
        simpa only [List.length_cons, List.length_nil, List.length_append] using
          congrArg List.length heq
      have hpre : pre = [] := List.length_eq_zero_iff.mp (by omega)
      subst pre
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl, _⟩
      exact hdvd

/-- Prepend one signed recurrence to a chain. -/
theorem cons {p q r : Polynomial R} {cs : List (Polynomial R)}
    (hp : p ≠ 0) (hrel : IsRemainder p q r) (h : IsSignedRemainderSeq (q :: r :: cs)) :
    IsSignedRemainderSeq (p :: q :: r :: cs) where
  nonzero s hs := by
    first
    | rcases List.mem_cons.mp hs with rfl | hs
      · exact hp
      · exact h.nonzero s hs
  relation i p0 p1 p2 h0 h1 h2 := by
    first
    | cases i with
      | zero =>
        have he0 : p = p0 := by simpa using h0
        have he1 : q = p1 := by simpa using h1
        have he2 : r = p2 := by simpa using h2
        simpa [← he0, ← he1, ← he2] using hrel
      | succ i =>
        exact h.relation i p0 p1 p2 (by simpa using h0) (by simpa using h1) (by simpa using h2)
  terminal pre p0 p1 heq := by
    first
    | cases pre with
      | nil => simp at heq
      | cons s pre =>
        have ht : q :: r :: cs = pre ++ [p0, p1] := (List.cons.inj heq).2
        exact h.terminal pre p0 p1 ht

theorem tail {p : Polynomial R} {cs : List (Polynomial R)} (h : IsSignedRemainderSeq (p :: cs)) :
    IsSignedRemainderSeq cs where
  nonzero q hq := h.nonzero q (List.mem_cons_of_mem _ hq)
  relation i q0 q1 q2 h0 h1 h2 :=
    h.relation (i + 1) q0 q1 q2 (by simpa using h0) (by simpa using h1) (by simpa using h2)
  terminal pre q r heq := h.terminal (p :: pre) q r (by simp [heq])

/-- The terminal polynomial divides every chain entry. -/
theorem last_dvd {cs : List (Polynomial R)} (h : IsSignedRemainderSeq cs) {d : Polynomial R}
    (hd : cs.getLast? = some d) : ∀ p ∈ cs, d ∣ p := by
  first
  | induction cs with
    | nil => simp at hd
    | cons p cs ih =>
      cases cs with
      | nil =>
        have hpd : p = d := by simpa using hd
        subst p
        simp
      | cons q cs =>
        have hd' : (q :: cs).getLast? = some d := by simpa using hd
        have ht := ih h.tail hd'
        have hdp : d ∣ p := by
          cases cs with
          | nil => exact dvd_trans (ht q (by simp)) (h.terminal [] p q rfl)
          | cons r cs =>
            exact (h.relation 0 p q r rfl rfl rfl).dvd
              (ht q (by simp)) (ht r (by simp))
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hdp
        · exact ht s hs

/-- Dividing out a nonzero common factor preserves the signed chain conditions:
if `cs.map (d * ·)` is signed, so is `cs`. -/
theorem cancel {d : Polynomial R} {cs : List (Polynomial R)} (hd : d ≠ 0)
    (h : IsSignedRemainderSeq (cs.map (d * ·))) : IsSignedRemainderSeq cs where
  nonzero p hp hp0 := h.nonzero (d * p) (List.mem_map.mpr ⟨p, hp, rfl⟩) (by simp [hp0])
  relation i p q r h0 h1 h2 := IsRemainder.cancel hd (h.relation i (d * p) (d * q) (d * r)
    (by simp [List.getElem?_map, h0]) (by simp [List.getElem?_map, h1])
    (by simp [List.getElem?_map, h2]))
  terminal pre p q heq := (mul_dvd_mul_iff_left hd).mp
    (h.terminal (pre.map (d * ·)) (d * p) (d * q) (by simp [heq]))

variable [IsStrictOrderedRing R]

/-- A signed remainder chain with a root-free last entry is alternating. -/
theorem isAlternating {cs : List (Polynomial R)} (h : IsSignedRemainderSeq cs)
    (hlast : ∀ q, cs.getLast? = some q → ∀ x, q.eval x ≠ 0) : IsAlternating cs := by
  first
  | induction cs with
    | nil => exact ⟨h.nonzero, hlast, by simp⟩
    | cons p cs ih =>
      have ht : IsAlternating cs := ih h.tail (fun q hq x => by
        cases cs with
        | nil => simp at hq
        | cons s cs => exact hlast q (by simpa using hq) x)
      refine ⟨h.nonzero, hlast, ?_⟩
      intro i q0 q1 q2 h0 h1 h2 x hz
      cases i with
      | succ i =>
        exact ht.alternate i q0 q1 q2
          (by simpa using h0) (by simpa using h1) (by simpa using h2) x hz
      | zero =>
        have h0' : p = q0 := by simpa using h0
        subst q0
        cases cs with
        | nil => simp at h1
        | cons q cs =>
          have h1' : q = q1 := by simpa using h1
          subst q1
          cases cs with
          | nil => simp at h2
          | cons r cs =>
            have h2' : r = q2 := by simpa using h2
            subst q2
            exact (h.relation 0 p q r rfl rfl rfl).alternate hz (ht.second_eval_ne_zero hz)

/-- Mathlib's signed remainder sequence satisfies the algebraic chain conditions. -/
theorem sturmSeq (p q : R[X]) : IsSignedRemainderSeq (Polynomial.sturmSeq p q) := by
  first
  | classical
    induction p, q using Polynomial.sturmSeq.induct
    next q =>
      rw [sturmSeq_zero_left]
      exact ⟨by simp, by simp, by simp⟩
    next p q hp ih =>
      by_cases hq : q = 0
      · subst q
        rw [sturmSeq_zero_right, ite_eq_right hp]
        exact IsSignedRemainderSeq.singleton hp
      rw [sturmSeq_cons hp, sturmSeq_cons hq]
      by_cases hr : -p % q = 0
      · rw [hr, sturmSeq_zero_left]
        exact IsSignedRemainderSeq.pair hp (dvd_neg.mp (EuclideanDomain.mod_eq_zero.mp hr))
      · rw [sturmSeq_cons hr]
        refine IsSignedRemainderSeq.cons hp ?_ ?_
        · refine IsRemainder.of_identity 1 1 (p / q) zero_lt_one zero_lt_one ?_
          rw [map_one, one_mul, one_mul, neg_mod, sub_neg_eq_add]
          exact (EuclideanDomain.mod_add_div p q).symm.trans (by ring)
        · rwa [sturmSeq_cons hq, sturmSeq_cons hr] at ih

/-- Divide every entry by the terminal common factor. The resulting chain is
alternating and ends at `1`, even when the original terminal factor is nonconstant. -/
theorem exists_isAlternating {cs : List (Polynomial R)} (h : IsSignedRemainderSeq cs)
    {d : Polynomial R}
    (hd : cs.getLast? = some d) :
    ∃ ds : List (Polynomial R), cs = ds.map (d * ·) ∧
      ds.getLast? = some 1 ∧ IsSignedRemainderSeq ds ∧ IsAlternating ds := by
  first
  | have hdm : d ∈ cs := List.mem_of_getLast? hd
    have hd0 : d ≠ 0 := h.nonzero d hdm
    let ds := cs.map (· / d)
    have hmap : cs = ds.map (d * ·) := by
      symm
      rw [List.map_map]
      conv_rhs => rw [← List.map_id cs]
      exact List.map_congr_left (fun p hp => EuclideanDomain.mul_div_cancel' hd0 (h.last_dvd hd p hp))
    have hlast : ds.getLast? = some 1 := by
      simp [ds, List.getLast?_map, hd, EuclideanDomain.div_self hd0]
    have hs : IsSignedRemainderSeq ds := cancel hd0 (hmap ▸ h)
    refine ⟨ds, hmap, hlast, hs, hs.isAlternating ?_⟩
    intro q hq x
    rw [hlast] at hq
    cases hq
    simp

end IsSignedRemainderSeq

end TauCeti.Sturm
end -- closes the original EOF section from source line 20
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/SignedRemainders.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/Sum.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Signed root sums for alternating Sturm chains

The local jumps of a alternating chain telescope to a signed sum over the roots
of its first polynomial in an open interval. Only those roots must be simple;
the endpoints may be roots of interior entries, but not of the first entry.
-/

public section

namespace TauCeti.Sturm

open _root_.Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The finite union of the roots of all entries of a polynomial list. -/
private noncomputable def rootsFinset (cs : List (Polynomial R)) : Finset R :=
  cs.toFinset.biUnion (fun q => q.roots.toFinset)

omit [IsStrictOrderedRing R] in
private theorem mem_rootsFinset {cs : List (Polynomial R)} (hne : ∀ q ∈ cs, q ≠ 0) {x : R} :
    x ∈ rootsFinset cs ↔ ∃ q ∈ cs, q.eval x = 0 := by
  first
  | simp only [rootsFinset, Finset.mem_biUnion, List.mem_toFinset, Multiset.mem_toFinset]
    exact exists_congr fun q => and_congr_right fun hq => Polynomial.mem_roots (hne q hq)

namespace IsAlternating

variable [IsRealClosed R]

/-- Moving right from a nonroot of the head changes no variations until the
next chain zero, even if an interior entry vanishes at the endpoint. -/
private theorem eq_right {cs : List (Polynomial R)} (h : IsAlternating cs) {a c : R} (hac : a < c)
    (ha : ∀ p, cs.head? = some p → p.eval a ≠ 0)
    (hz : ∀ x, a < x → x ≤ c → x ∉ rootsFinset cs) :
    signVariationsAt cs a = signVariationsAt cs c := by
  first
  | symm
    refine h.signVariationsAt_eq c a ?_ ha ?_
    · intro q hq hqc
      exact hz c hac le_rfl ((mem_rootsFinset h.nonzero).mpr ⟨q, hq, hqc⟩)
    · intro q hq hqa
      symm
      apply Polynomial.sign_eval_const _ hac.le
      intro x hx hqx
      rcases hx.1.eq_or_lt with hax | hax
      · exact hqa (hax ▸ hqx)
      · exact hz x hax hx.2 ((mem_rootsFinset h.nonzero).mpr ⟨q, hq, hqx⟩)

/-- The corresponding left-endpoint identity. -/
private theorem eq_left {cs : List (Polynomial R)} (h : IsAlternating cs) {c b : R} (hcb : c < b)
    (hb : ∀ p, cs.head? = some p → p.eval b ≠ 0)
    (hz : ∀ x, c ≤ x → x < b → x ∉ rootsFinset cs) :
    signVariationsAt cs c = signVariationsAt cs b := by
  first
  | refine h.signVariationsAt_eq c b ?_ hb ?_
    · intro q hq hqc
      exact hz c le_rfl hcb ((mem_rootsFinset h.nonzero).mpr ⟨q, hq, hqc⟩)
    · intro q hq hqb
      apply Polynomial.sign_eval_const _ hcb.le
      intro x hx hqx
      rcases hx.2.eq_or_lt with hxb | hxb
      · exact hqb (hxb ▸ hqx)
      · exact hz x hx.1 hxb ((mem_rootsFinset h.nonzero).mpr ⟨q, hq, hqx⟩)

/-- The signed variation formula with endpoints away from every chain zero. -/
private theorem sum_sign_of_nonzero {p q : Polynomial R} {cs : List (Polynomial R)}
    (h : IsAlternating (p :: q :: cs))
    {a b : R} (hsimple : ∀ r, a < r → r < b → p.eval r = 0 → p.derivative.eval r ≠ 0)
    (hab : a < b) (ha : a ∉ rootsFinset (p :: q :: cs))
    (hb : b ∉ rootsFinset (p :: q :: cs)) :
    (signVariationsAt (p :: q :: cs) a : ℤ) - signVariationsAt (p :: q :: cs) b =
      ∑ r ∈ p.roots.toFinset.filter (fun r => a < r ∧ r < b),
        (SignType.sign (p.derivative.eval r * q.eval r) : ℤ) := by
  first
  | classical
    set chain := p :: q :: cs
    let w : R → ℤ := fun r => if p.eval r = 0 then
      (SignType.sign (p.derivative.eval r * q.eval r) : ℤ) else 0
    have hsum := Finset.sum_jumps (a₀ := a) (b₀ := b)
      (rootsFinset chain) (fun x => (signVariationsAt chain x : ℤ)) w
      (fun a b _ _ hab hn => by
        congr 1
        apply signVariationsAt_const chain hab.le
        intro s hs x hx hz
        exact hn x ((mem_rootsFinset h.nonzero).mpr ⟨s, hs, hz⟩) hx)
      (fun a r b haa hbb har hrb _ hn => by
        have hz : ∀ s ∈ chain, ∀ x ∈ Set.Icc a b, x ≠ r → s.eval x ≠ 0 := by
          intro s hs x hx hxr hsx
          exact hxr (hn x ((mem_rootsFinset h.nonzero).mpr ⟨s, hs, hsx⟩) hx)
        by_cases hr : p.eval r = 0
        · simpa [w, hr] using h.root_jump har hrb hr
            (hsimple r (haa.trans_lt har) (hrb.trans_le hbb) hr) hz
        · have hsame := h.signVariationsAt_nonroot har hrb (fun s hs => by cases hs; exact hr) hz
          simp only [w, chain, ite_eq_right hr, hsame.1.trans hsame.2, sub_self]) hab ha hb
    rw [hsum]
    let A := p.roots.toFinset.filter (fun r => a < r ∧ r < b)
    let B := (rootsFinset chain).filter (fun r => a < r ∧ r < b)
    have hAB : A ⊆ B := by
      intro r hr
      obtain ⟨hr, hi⟩ := Finset.mem_filter.mp hr
      have hpr : p.eval r = 0 := (Polynomial.mem_roots (h.nonzero p (by simp [chain]))).mp
        (Multiset.mem_toFinset.mp hr)
      exact Finset.mem_filter.mpr ⟨(mem_rootsFinset h.nonzero).mpr ⟨p, by simp [chain], hpr⟩, hi⟩
    have hrestrict : ∑ r ∈ A, w r = ∑ r ∈ B, w r := by
      apply Finset.sum_subset hAB
      intro r hr hn
      have hpr : p.eval r ≠ 0 := by
        intro hz
        apply hn
        exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (h.nonzero p (by simp [chain]))).mpr hz),
          (Finset.mem_filter.mp hr).2⟩
      simp [w, hpr]
    rw [← hrestrict]
    apply Finset.sum_congr rfl
    intro r hr
    have hpr : p.eval r = 0 := (Polynomial.mem_roots (h.nonzero p (by simp [chain]))).mp
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)
    simp [w, hpr]

/-- The signed Sturm formula on an interval whose endpoints are not roots of
the head polynomial. Interior entries may vanish at either endpoint. -/
theorem sum_sign {p q : Polynomial R} {cs : List (Polynomial R)}
    (h : IsAlternating (p :: q :: cs))
    {a b : R} (hsimple : ∀ r, a < r → r < b → p.eval r = 0 → p.derivative.eval r ≠ 0)
    (hab : a < b) (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    (signVariationsAt (p :: q :: cs) a : ℤ) - signVariationsAt (p :: q :: cs) b =
      ∑ r ∈ p.roots.toFinset.filter (fun r => a < r ∧ r < b),
        (SignType.sign (p.derivative.eval r * q.eval r) : ℤ) := by
  first
  | classical
    set chain := p :: q :: cs
    obtain ⟨m, ham, hmb⟩ := exists_between hab
    obtain ⟨c, hac, hcm, hc⟩ := Finset.exists_right_gap (rootsFinset chain) ham
    obtain ⟨d, hmd, hdb, hd⟩ := Finset.exists_left_gap (rootsFinset chain) hmb
    have hcd := hcm.trans hmd
    have hcZ : c ∉ rootsFinset chain := fun hz => (hc c hz hac).false
    have hdZ : d ∉ rootsFinset chain := fun hz => (hd d hz hdb).false
    have haV : signVariationsAt chain a = signVariationsAt chain c :=
      h.eq_right hac (fun s hs => by cases hs; exact ha)
        (fun x hax hxc hx => (hc x hx hax).not_ge hxc)
    have hbV : signVariationsAt chain d = signVariationsAt chain b :=
      h.eq_left hdb (fun s hs => by cases hs; exact hb)
        (fun x hdx hxb hx => (hd x hx hxb).not_ge hdx)
    have hfilters : p.roots.toFinset.filter (fun r => a < r ∧ r < b) =
        p.roots.toFinset.filter (fun r => c < r ∧ r < d) := by
      ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hr, har, hrb⟩
        have hrZ : r ∈ rootsFinset chain := (mem_rootsFinset h.nonzero).mpr
          ⟨p, by simp [chain], (Polynomial.mem_roots (h.nonzero p (by simp [chain]))).mp
            (Multiset.mem_toFinset.mp hr)⟩
        exact ⟨hr, hc r hrZ har, hd r hrZ hrb⟩
      · rintro ⟨hr, hcr, hrd⟩
        exact ⟨hr, hac.trans hcr, hrd.trans hdb⟩
    rw [hfilters]
    rw [haV, ← hbV]
    exact h.sum_sign_of_nonzero
      (fun r hcr hrd => hsimple r (hac.trans hcr) (hrd.trans hdb)) hcd hcZ hdZ

end IsAlternating

end TauCeti.Sturm
end -- closes the original EOF section from source line 18
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/Sum.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/Tarski.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Sturm–Tarski over an arbitrary real closed ordered field

`IsTarskiSeed` relates the second chain entry to `f * p'` modulo `p`.
`sum_sign` identifies the variation difference of a signed remainder chain
with the sum of query signs at the distinct roots in an open interval. Positive
pseudo-remainder scalings and a nonconstant terminal common factor are allowed,
and the head polynomial need not be squarefree. `IsTarskiSeed.sign_eq_of_mul`,
`IsTarskiSeed.eval_eq_zero_of_mul`, `IsTarskiSeed.derivative_eval_ne_zero_of_mul` and
`IsTarskiSeed.sign_mul_eq_of_mul` describe the query at the roots of a seed from which a
common factor of the head and second entry has been removed; `IsTarskiSeed.sign_eq` and
`IsTarskiSeed.eval_eq_zero` are the forms without a common factor.
The concrete `Polynomial.sturmSeq` specialization supplies sign sums and root
counts, and is the finite-interval basis for the infinite-endpoint formulas.

## References

For the classical sign-sum identity, see S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://mariefrancoiseroy.pages.math.cnrs.fr/bpr-ed2-posted3.pdf),
revised second edition, §2.2.2, Theorem 2.73 (Tarski’s theorem).
-/

public section

namespace TauCeti.Sturm

open _root_.Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The positive-scaled seed congruence between the second entry and `f * p'`
modulo `p`. Both scalings are explicit to cover signed pseudo-remainders.
A degree bound identifies the actual remainder, but is unnecessary for soundness. -/
def IsTarskiSeed (p f q : Polynomial R) : Prop :=
  IsRemainder (f * p.derivative) p (-q)

namespace IsTarskiSeed

omit [IsStrictOrderedRing R] in
/-- Construct a query seed from its positive-scaled congruence identity. -/
theorem of_identity {p f q : Polynomial R} (a b : R) (u : Polynomial R)
    (ha : 0 < a) (hb : 0 < b)
    (heq : C a * (f * p.derivative) = u * p + C b * q) : IsTarskiSeed p f q := by
  first
  | exact IsRemainder.of_identity a b u ha hb (by simpa using heq)

omit [IsStrictOrderedRing R] in
/-- A query seed supplies positive scalings and the congruence identity. -/
theorem exists_identity {p f q : Polynomial R} (h : IsTarskiSeed p f q) :
    ∃ a b : R, ∃ u : Polynomial R,
      0 < a ∧ 0 < b ∧ C a * (f * p.derivative) = u * p + C b * q := by
  first
  | obtain ⟨a, b, u, ha, hb, heq⟩ := IsRemainder.exists_identity h
    exact ⟨a, b, u, ha, hb, by simpa using heq⟩

/-- The unreduced derivative query is a valid Tarski seed. -/
theorem mul_derivative (p f : R[X]) : IsTarskiSeed p f (f * p.derivative) :=
  of_identity 1 1 0 zero_lt_one zero_lt_one (by simp)

/-- Reducing the derivative query modulo the head gives a valid Tarski seed. -/
theorem mod (p f : R[X]) : IsTarskiSeed p f ((f * p.derivative) % p) := by
  first
  | classical
    refine of_identity 1 1 ((f * p.derivative) / p) zero_lt_one zero_lt_one ?_
    rw [map_one, one_mul, one_mul]
    exact (EuclideanDomain.mod_add_div (f * p.derivative) p).symm.trans (by ring)

/-- Clearing every factor `X - C r` of a common factor `d` from the seed identity of
`d * p` and `d * q`. The scalar `k` is the multiplicity of `r` as a root of `d`, and `e` is the
cofactor of `(X - C r) ^ k` in `d`. -/
private theorem exists_identity_X_sub_C {d p f q : R[X]} (h : IsTarskiSeed (d * p) f (d * q))
    (hd : d ≠ 0) (r : R) :
    ∃ a b : R, ∃ u e : R[X], ∃ k : ℕ, 0 < a ∧ 0 < b ∧ e.eval r ≠ 0 ∧
      (d.eval r = 0 → k ≠ 0) ∧
      C a * f * (C (k : R) * (e * p) + (X - C r) * derivative (e * p)) =
        (X - C r) * (e * (u * p + C b * q)) := by
  first
  | obtain ⟨a, b, u, ha, hb, heq⟩ := h.exists_identity
    obtain ⟨e, hde, he⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd d hd r
    refine ⟨a, b, u, e, rootMultiplicity r d, ha, hb, fun h => he (dvd_iff_isRoot.mpr h),
      fun h => (rootMultiplicity_pos hd).mpr h |>.ne', ?_⟩
    -- Multiplying by `X - C r` turns the derivative of `(X - C r) ^ k * g` into a multiple
    -- of `(X - C r) ^ k`, which is then cancelled.
    have hpow (k : ℕ) (g : R[X]) : (X - C r) * derivative ((X - C r) ^ k * g) =
        (X - C r) ^ k * (C (k : R) * g + (X - C r) * derivative g) := by
      rcases k with _ | k
      · simp
      · rw [derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel]
        ring
    have hd' := hpow (rootMultiplicity r d) (e * p)
    -- Reassociate so that the opaque `derivative` atom matches `d * p` after `rw [hde]`.
    rw [← mul_assoc] at hd'
    rw [hde] at heq
    apply mul_left_cancel₀ (pow_ne_zero (rootMultiplicity r d) (X_sub_C_ne_zero r))
    linear_combination (X - C r) * heq - C a * f * hd'

/-- If `q` is a Tarski seed for the head `d * p` and query `f` after the common factor `d` is
removed from it, then at every root `r` of `p` the sign of `p' r * f r` is the sign of `q r`.
The point `r` may be a multiple root of `d * p`. -/
theorem sign_eq_of_mul {d p f q : R[X]} (h : IsTarskiSeed (d * p) f (d * q)) (hd : d ≠ 0) {r : R}
    (hr : p.eval r = 0) :
    SignType.sign (p.derivative.eval r * f.eval r) = SignType.sign (q.eval r) := by
  first
  | obtain ⟨a, b, u, e, k, ha, hb, he, -, heq⟩ := exists_identity_X_sub_C h hd r
    obtain ⟨s, rfl⟩ := dvd_iff_isRoot.mpr hr
    have hcancel : C a * f * (C (k : R) * (e * s) + derivative (e * ((X - C r) * s))) =
        e * (u * ((X - C r) * s) + C b * q) :=
      mul_left_cancel₀ (X_sub_C_ne_zero r) (by linear_combination heq)
    have hev := congrArg (eval r) hcancel
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_mul, eval_add,
      eval_sub, eval_C, eval_X, sub_self, sub_zero, zero_mul, mul_zero, zero_add, add_zero,
      one_mul] at hev
    have hk : (0 : R) < a * (k + 1) := by positivity
    have hbq : b * q.eval r = a * (k + 1) * (s.eval r * f.eval r) :=
      mul_left_cancel₀ he (by linear_combination -hev)
    have hs := congrArg SignType.sign hbq
    rw [sign_mul, sign_mul (a * (k + 1)), sign_pos hb, sign_pos hk, one_mul, one_mul] at hs
    simpa [derivative_mul] using hs.symm

/-- A root of the removed common factor `d` that is not a root of the reduced head `p` is a
zero of the query. -/
theorem eval_eq_zero_of_mul {d p f q : R[X]} (h : IsTarskiSeed (d * p) f (d * q)) (hd : d ≠ 0)
    {r : R} (hdr : d.eval r = 0) (hp : p.eval r ≠ 0) : f.eval r = 0 := by
  first
  | obtain ⟨a, b, u, e, k, ha, _, he, hk, heq⟩ := exists_identity_X_sub_C h hd r
    have hev := congrArg (eval r) heq
    simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, sub_self, zero_mul, add_zero] at hev
    simpa [ha.ne', hk hdr, he, hp] using hev

/-- At a root `r` of the reduced head `p` at which the reduced second entry `q` does not
vanish, `r` is a simple root of `p`. This holds even if `r` is a multiple root of `d * p`. -/
theorem derivative_eval_ne_zero_of_mul {d p f q : R[X]} (h : IsTarskiSeed (d * p) f (d * q))
    (hd : d ≠ 0) {r : R} (hr : p.eval r = 0) (hq : q.eval r ≠ 0) :
    p.derivative.eval r ≠ 0 := by
  first
  | intro hz
    have hs := h.sign_eq_of_mul hd hr
    rw [hz, zero_mul, sign_zero] at hs
    exact hq (sign_eq_zero_iff.mp hs.symm)

/-- At a root `r` of the reduced head `p` at which the reduced second entry `q` does not
vanish, the sign of `p' r * q r` is the sign of the query `f r`. -/
theorem sign_mul_eq_of_mul {d p f q : R[X]} (h : IsTarskiSeed (d * p) f (d * q)) (hd : d ≠ 0)
    {r : R} (hr : p.eval r = 0) (hq : q.eval r ≠ 0) :
    SignType.sign (p.derivative.eval r * q.eval r) = SignType.sign (f.eval r) := by
  first
  | have hd' : SignType.sign (p.derivative.eval r) ≠ 0 := by
      simpa using h.derivative_eval_ne_zero_of_mul hd hr hq
    have numeric : ∀ s t : SignType, s ≠ 0 → s * (s * t) = t := by decide
    rw [sign_mul, ← h.sign_eq_of_mul hd hr, sign_mul]
    exact numeric _ _ hd'

/-- At every root `r` of the head `p` of a Tarski seed, the sign of `p' r * f r` is the sign
of `q r`. The point `r` may be a multiple root of `p`. -/
theorem sign_eq {p f q : R[X]} (h : IsTarskiSeed p f q) {r : R} (hr : p.eval r = 0) :
    SignType.sign (p.derivative.eval r * f.eval r) = SignType.sign (q.eval r) :=
  IsTarskiSeed.sign_eq_of_mul (d := 1) (by simpa using h) one_ne_zero hr

/-- A zero query seed makes the query vanish at every root of the nonzero head. -/
theorem eval_eq_zero {p f : R[X]} (h : IsTarskiSeed p f 0) (hp : p ≠ 0) {r : R}
    (hr : p.eval r = 0) : f.eval r = 0 :=
  IsTarskiSeed.eval_eq_zero_of_mul (p := 1) (q := 0) (by simpa using h) hp hr (by simp)

/-- A valid query seed remains valid as the second entry of Mathlib's sequence,
including the singleton case. -/
theorem sturmSeq {p f q : R[X]} (h : IsTarskiSeed p f q) :
    IsTarskiSeed p f ((Polynomial.sturmSeq p q).tail.head?.getD 0) := by
  first
  | classical
    by_cases hp : p = 0
    · subst p
      simpa using mul_derivative (0 : R[X]) f
    simpa only [List.head?_tail, getD_getElem?_sturmSeq hp] using h

end IsTarskiSeed

/-- Removing a common factor preserves the query sum: its lost roots have zero query sign. -/
private theorem IsTarskiSeed.sum_roots_mul {d p0 f q0 : R[X]}
    (hseed : IsTarskiSeed (d * p0) f (d * q0)) (hd : d ≠ 0) (hp0 : p0 ≠ 0) (P : R → Prop)
    [DecidablePred P] :
    (∑ r ∈ p0.roots.toFinset.filter P, (SignType.sign (f.eval r) : ℤ)) =
      ∑ r ∈ (d * p0).roots.toFinset.filter P, (SignType.sign (f.eval r) : ℤ) := by
  first
  | classical
    have hpne : d * p0 ≠ 0 := mul_ne_zero hd hp0
    apply Finset.sum_subset
    · intro r hr
      obtain ⟨hr, hi⟩ := Finset.mem_filter.mp hr
      have hr0 : p0.eval r = 0 := (mem_roots hp0).mp (Multiset.mem_toFinset.mp hr)
      exact Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hpne).mpr (by simp [hr0])), hi⟩
    · intro r hr hn
      obtain ⟨hr, hi⟩ := Finset.mem_filter.mp hr
      have hpr : (d * p0).eval r = 0 := (mem_roots hpne).mp (Multiset.mem_toFinset.mp hr)
      have hpr0 : p0.eval r ≠ 0 := by
        intro hz
        exact hn (Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr hz), hi⟩)
      have hdr : d.eval r = 0 := by
        rw [eval_mul] at hpr
        exact (mul_eq_zero.mp hpr).resolve_right hpr0
      rw [hseed.eval_eq_zero_of_mul hd hdr hpr0, sign_zero]
      rfl

/-- A zero query seed makes the query vanish at every root of the nonzero head, so its
sign sum is zero on any finite set of such roots. -/
theorem IsTarskiSeed.sum_sign_eq_zero {p f : Polynomial R} (hseed : IsTarskiSeed p f 0)
    (hp : p ≠ 0) (Z : Finset R) (hZ : ∀ r ∈ Z, p.eval r = 0) :
    ∑ r ∈ Z, (SignType.sign (f.eval r) : ℤ) = 0 := by
  first
  | apply Finset.sum_eq_zero
    intro r hr
    rw [hseed.eval_eq_zero hp (hZ r hr), sign_zero]
    rfl

variable [IsRealClosed R]

/-- **Sturm–Tarski**, for a positively scaled signed remainder chain. The last
entry may be a nonconstant common factor. Roots at which the query vanishes
contribute zero, and roots of interior entries at the endpoints are allowed.
The roots of the head polynomial may be multiple. -/
private theorem sum_sign_cons {p f q : Polynomial R} {cs : List (Polynomial R)}
    (h : IsSignedRemainderSeq (p :: q :: cs)) (hseed : IsTarskiSeed p f q)
    {a b : R} (hab : a < b) (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    (signVariationsAt (p :: q :: cs) a : ℤ) - signVariationsAt (p :: q :: cs) b =
      ∑ r ∈ p.roots.toFinset.filter (fun r => a < r ∧ r < b),
        (SignType.sign (f.eval r) : ℤ) := by
  first
  | classical
    -- Remove the terminal common factor, apply the alternating-chain formula,
    -- then restore roots of the common factor, whose query contributions vanish.
    obtain ⟨d, hd⟩ : ∃ d, (p :: q :: cs).getLast? = some d :=
      ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    have hd0 : d ≠ 0 := h.nonzero d (List.mem_of_getLast? hd)
    obtain ⟨ds, hmap, _, _, hreg⟩ := h.exists_isAlternating hd
    cases ds with
    | nil => simp at hmap
    | cons p0 ds =>
      cases ds with
      | nil => simp at hmap
      | cons q0 ds =>
        have hp : p = d * p0 := by
          have := hmap
          simp only [List.map_cons, List.cons.injEq] at this
          exact this.1
        have hq : q = d * q0 := by
          have := hmap
          simp only [List.map_cons, List.cons.injEq] at this
          exact this.2.1
        subst hp hq
        have ha0 : d.eval a ≠ 0 ∧ p0.eval a ≠ 0 := by simpa [eval_mul] using ha
        have hb0 : d.eval b ≠ 0 ∧ p0.eval b ≠ 0 := by simpa [eval_mul] using hb
        have hV (x : R) (hx : d.eval x ≠ 0) :
            signVariationsAt (d * p0 :: d * q0 :: cs) x = signVariationsAt (p0 :: q0 :: ds) x := by
          rw [hmap]
          exact signVariationsAt_map_mul _ hx
        rw [hV a ha0.1, hV b hb0.1,
          hreg.sum_sign (fun r _ _ hr => hseed.derivative_eval_ne_zero_of_mul hd0 hr
            (hreg.second_eval_ne_zero hr)) hab ha0.2 hb0.2]
        have hp0 : p0 ≠ 0 := hreg.nonzero p0 (by simp)
        calc
          _ = ∑ r ∈ p0.roots.toFinset.filter (fun r => a < r ∧ r < b),
              (SignType.sign (f.eval r) : ℤ) := by
            apply Finset.sum_congr rfl
            intro r hr
            have hr0 := (mem_roots hp0).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)
            rw [hseed.sign_mul_eq_of_mul hd0 hr0 (hreg.second_eval_ne_zero hr0)]
          _ = _ := hseed.sum_roots_mul hd0 hp0 _

/-- **Sturm–Tarski** for any nonempty signed remainder chain, including a singleton.
The seed is the second entry, or zero when the chain has only its head.
The head polynomial may have multiple roots. -/
theorem sum_sign {p f : Polynomial R} {cs : List (Polynomial R)}
    (h : IsSignedRemainderSeq (p :: cs)) (hseed : IsTarskiSeed p f (cs.head?.getD 0))
    {a b : R} (hab : a < b) (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    (signVariationsAt (p :: cs) a : ℤ) - signVariationsAt (p :: cs) b =
      ∑ r ∈ p.roots.toFinset.filter (fun r => a < r ∧ r < b),
        (SignType.sign (f.eval r) : ℤ) := by
  first
  | classical
    cases cs with
    | nil =>
      simpa using (hseed.sum_sign_eq_zero (h.nonzero p (by simp)) _
        (fun r hr => isRoot_of_mem_roots
          (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1))).symm
    | cons q cs => exact sum_sign_cons h hseed hab ha hb

/-- Sturm–Tarski directly for Mathlib's concrete signed remainder sequence. -/
theorem sum_sign_sturmSeq (p f : R[X]) {a b : R} (hab : a < b) (ha : p.eval a ≠ 0)
    (hb : p.eval b ≠ 0) :
    (signVariationsAt (sturmSeq p (f * p.derivative)) a : ℤ) -
        signVariationsAt (sturmSeq p (f * p.derivative)) b =
      ∑ r ∈ p.roots.toFinset.filter (fun r => a < r ∧ r < b),
        (SignType.sign (f.eval r) : ℤ) := by
  first
  | classical
    have hp : p ≠ 0 := fun h => ha (by simp [h])
    have hsigned := IsSignedRemainderSeq.sturmSeq p (f * p.derivative)
    have hseed := (IsTarskiSeed.mul_derivative p f).sturmSeq
    rw [sturmSeq_cons hp] at hsigned hseed ⊢
    exact sum_sign hsigned hseed hab ha hb

/-- Classical Sturm counting of distinct roots in `(a, b)`, counted without
multiplicity. Neither endpoint may be a root. -/
theorem card_roots_toFinset (p : R[X]) {a b : R} (hab : a < b) (ha : p.eval a ≠ 0)
    (hb : p.eval b ≠ 0) :
    (signVariationsAt (sturmSeq p p.derivative) a : ℤ) -
        signVariationsAt (sturmSeq p p.derivative) b =
      (p.roots.toFinset.filter (fun r => a < r ∧ r < b)).card := by
  first
  | simpa using sum_sign_sturmSeq p 1 hab ha hb

end TauCeti.Sturm
end -- closes the original EOF section from source line 32
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/Tarski.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/OneSided.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-! # Sturm–Tarski with one-sided endpoints

`TauCeti.Sturm.signVariationsRight cs a` and `TauCeti.Sturm.signVariationsLeft cs a` count the
sign variations of a polynomial list immediately to the right and to the left of `a`. They are
computed algebraically from the one-sided signs `Polynomial.derivSignRight` and
`Polynomial.derivSignLeft`, and are realized by evaluation at every point of a small enough interval
on the corresponding side of `a`. They satisfy the append, negation and zero-deletion laws of
`List.signVariations`, and multiplying every entry by a common nonzero polynomial does not change
them, even at a root of that polynomial. So a common factor of the two inputs of
`Polynomial.sturmSeq` does not change its one-sided variations anywhere.

With these, Sturm–Tarski holds on every bounded interval, with no condition on the endpoints.
Write `V(a⁺)` and `V(b⁻)` for the right-hand variations at `a` and the left-hand variations at
`b` of a signed remainder chain whose head is `p` and whose second entry is the seed of the
query `f`. For `a < b`, the difference `V(a⁺) - V(b⁻)` is the sum of the signs of `f` at the
distinct roots of `p` in `(a, b)`, even when `a` or `b` is a root of `p` or of another chain
entry. A root `c` of `p` contributes the sign of `f` at `c` to a closed endpoint, and this
contribution is the drop `V(c⁻) - V(c⁺)` in variations across `c`. The formulas for
`(a, b]`, `[a, b)` and `[a, b]` add these endpoint contributions explicitly to `V(a⁺) - V(b⁻)`.
Specializing to `Polynomial.sturmSeq` and to the query `1` counts distinct roots.

## Main declarations

* `TauCeti.Sturm.signVariationsRight`, `TauCeti.Sturm.signVariationsLeft`: one-sided
  variations.
* `TauCeti.Sturm.signVariationsRight_append`, `TauCeti.Sturm.signVariationsRight_map_neg`,
  `TauCeti.Sturm.signVariationsRight_map_mul`, `TauCeti.Sturm.signVariationsRight_filter_ne_zero`
  and their left-hand analogues: the append, negation, scaling and zero-deletion laws.
* `TauCeti.Sturm.sum_sign_Ioo`: Sturm–Tarski on `(a, b)` as `V(a⁺) - V(b⁻)`.
* `TauCeti.Sturm.signVariationsLeft_sub_signVariationsRight`: the contribution of a point.
* `TauCeti.Sturm.sum_sign_Ioc`, `TauCeti.Sturm.sum_sign_Ico`, `TauCeti.Sturm.sum_sign_Icc`:
  Sturm–Tarski on half-open and closed intervals.
* `TauCeti.Sturm.card_roots_toFinset_Ioo` and its half-open and closed analogues: Sturm's
  count of distinct roots.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, §2.2.2 (Tarski's theorem) and Chapter 10.
-/

public section

namespace TauCeti.Sturm

open _root_.Polynomial Set SignType

section Basic

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- The sign variations of a polynomial list immediately to the right of `a`: the variations
of the right-hand signs `Polynomial.derivSignRight` of its entries at `a`. -/
noncomputable def signVariationsRight (cs : List R[X]) (a : R) : ℕ :=
  List.signVariations (cs.map (·.derivSignRight a))

/-- The sign variations of a polynomial list immediately to the left of `a`: the variations
of the left-hand signs `Polynomial.derivSignLeft` of its entries at `a`. -/
noncomputable def signVariationsLeft (cs : List R[X]) (a : R) : ℕ :=
  List.signVariations (cs.map (·.derivSignLeft a))

theorem signVariationsRight_def (cs : List R[X]) (a : R) :
    signVariationsRight cs a = List.signVariations (cs.map (·.derivSignRight a)) := (rfl)

theorem signVariationsLeft_def (cs : List R[X]) (a : R) :
    signVariationsLeft cs a = List.signVariations (cs.map (·.derivSignLeft a)) := (rfl)

@[simp, grind =]
theorem signVariationsRight_nil (a : R) : signVariationsRight ([] : List R[X]) a = 0 := by
  first
  | simp [signVariationsRight_def]

@[simp, grind =]
theorem signVariationsLeft_nil (a : R) : signVariationsLeft ([] : List R[X]) a = 0 := by
  first
  | simp [signVariationsLeft_def]

@[simp, grind =]
theorem signVariationsRight_singleton (p : R[X]) (a : R) : signVariationsRight [p] a = 0 := by
  first
  | simp [signVariationsRight_def]

@[simp, grind =]
theorem signVariationsLeft_singleton (p : R[X]) (a : R) : signVariationsLeft [p] a = 0 := by
  first
  | simp [signVariationsLeft_def]

/-- Evaluation at a point where every entry has its right-hand sign at `a` realizes the
right-hand variations at `a`. -/
theorem signVariationsAt_eq_right {cs : List R[X]} {a x : R}
    (h : ∀ p ∈ cs, sign (p.eval x) = p.derivSignRight a) :
    signVariationsAt cs x = signVariationsRight cs a := by
  first
  | rw [signVariationsAt_def, signVariationsRight_def,
      ← List.signVariations_map_sign (cs.map (eval x)), List.map_map]
    exact congrArg _ (List.map_congr_left h)

/-- Evaluation at a point where every entry has its left-hand sign at `a` realizes the
left-hand variations at `a`. -/
theorem signVariationsAt_eq_left {cs : List R[X]} {a x : R}
    (h : ∀ p ∈ cs, sign (p.eval x) = p.derivSignLeft a) :
    signVariationsAt cs x = signVariationsLeft cs a := by
  first
  | rw [signVariationsAt_def, signVariationsLeft_def,
      ← List.signVariations_map_sign (cs.map (eval x)), List.map_map]
    exact congrArg _ (List.map_congr_left h)

/-- If no entry vanishes at `a`, the right-hand variations are the variations at `a`. -/
theorem signVariationsRight_eq_signVariationsAt {cs : List R[X]} {a : R}
    (h : ∀ p ∈ cs, p.eval a ≠ 0) : signVariationsRight cs a = signVariationsAt cs a :=
  (signVariationsAt_eq_right fun p hp => (derivSignRight_eq_sign_eval p (h p hp)).symm).symm

/-- If no entry vanishes at `a`, the left-hand variations are the variations at `a`. -/
theorem signVariationsLeft_eq_signVariationsAt {cs : List R[X]} {a : R}
    (h : ∀ p ∈ cs, p.eval a ≠ 0) : signVariationsLeft cs a = signVariationsAt cs a :=
  (signVariationsAt_eq_left fun p hp => (derivSignLeft_eq_sign_eval p (h p hp)).symm).symm

/-- Ordered coefficient embeddings preserve variations immediately to the right of a point. -/
@[simp]
theorem signVariationsRight_map {S : Type*} [CommRing S] [LinearOrder S]
    (cs : List R[X]) (f : R →+* S) (hf : StrictMono f) (x : R) :
    signVariationsRight (cs.map (Polynomial.map f)) (f x) = signVariationsRight cs x := by
  first
  | simp only [signVariationsRight_def, List.map_map, Function.comp_def, derivSignRight_map _ f hf]

/-- Ordered coefficient embeddings preserve variations immediately to the left of a point. -/
@[simp]
theorem signVariationsLeft_map {S : Type*} [CommRing S] [LinearOrder S]
    (cs : List R[X]) (f : R →+* S) (hf : StrictMono f) (x : R) :
    signVariationsLeft (cs.map (Polynomial.map f)) (f x) = signVariationsLeft cs x := by
  first
  | simp only [signVariationsLeft_def, List.map_map, Function.comp_def, derivSignLeft_map _ f hf]

/-- The right-hand variations at `a` of a concatenation are those of the two parts, plus one
exactly when the last nonzero right-hand sign of the first part is opposite to the first nonzero
right-hand sign of the second part. -/
theorem signVariationsRight_append (cs ds : List R[X]) (a : R) :
    signVariationsRight (cs ++ ds) a =
      signVariationsRight cs a +
        (if List.lastSign (cs.map (·.derivSignRight a)) *
            List.firstSign (ds.map (·.derivSignRight a)) = -1 then 1 else 0) +
        signVariationsRight ds a := by
  first
  | simp only [signVariationsRight_def, List.map_append, List.signVariations_append]

/-- The left-hand variations at `a` of a concatenation are those of the two parts, plus one
exactly when the last nonzero left-hand sign of the first part is opposite to the first nonzero
left-hand sign of the second part. -/
theorem signVariationsLeft_append (cs ds : List R[X]) (a : R) :
    signVariationsLeft (cs ++ ds) a =
      signVariationsLeft cs a +
        (if List.lastSign (cs.map (·.derivSignLeft a)) *
            List.firstSign (ds.map (·.derivSignLeft a)) = -1 then 1 else 0) +
        signVariationsLeft ds a := by
  first
  | simp only [signVariationsLeft_def, List.map_append, List.signVariations_append]

/-- Negating every entry does not change the right-hand variations at a point. -/
@[simp]
theorem signVariationsRight_map_neg [AddLeftMono R] (cs : List R[X]) (a : R) :
    signVariationsRight (cs.map Neg.neg) a = signVariationsRight cs a := by
  first
  | simpa only [signVariationsRight_def, List.map_map, Function.comp_def, derivSignRight_neg] using
      List.signVariations_map_of_sign_eq_neg (f := Neg.neg) (by decide) (cs.map (·.derivSignRight a))

/-- Negating every entry does not change the left-hand variations at a point. -/
@[simp]
theorem signVariationsLeft_map_neg [AddLeftMono R] (cs : List R[X]) (a : R) :
    signVariationsLeft (cs.map Neg.neg) a = signVariationsLeft cs a := by
  first
  | simpa only [signVariationsLeft_def, List.map_map, Function.comp_def, derivSignLeft_neg] using
      List.signVariations_map_of_sign_eq_neg (f := Neg.neg) (by decide) (cs.map (·.derivSignLeft a))

end Basic

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The right-hand variations at `a` split at any nonzero entry. -/
theorem signVariationsRight_append_cons_of_ne_zero (cs ds : List R[X]) {p : R[X]} (hp : p ≠ 0)
    (a : R) :
    signVariationsRight (cs ++ p :: ds) a =
      signVariationsRight (cs ++ [p]) a + signVariationsRight (p :: ds) a := by
  first
  | simpa only [signVariationsRight_def, List.map_append, List.map_cons, List.map_nil] using
      List.signVariations_append_cons_of_ne_zero _ _ ((derivSignRight_eq_zero_iff p a).not.2 hp)

/-- The left-hand variations at `a` split at any nonzero entry. -/
theorem signVariationsLeft_append_cons_of_ne_zero (cs ds : List R[X]) {p : R[X]} (hp : p ≠ 0)
    (a : R) :
    signVariationsLeft (cs ++ p :: ds) a =
      signVariationsLeft (cs ++ [p]) a + signVariationsLeft (p :: ds) a := by
  first
  | simpa only [signVariationsLeft_def, List.map_append, List.map_cons, List.map_nil] using
      List.signVariations_append_cons_of_ne_zero _ _ ((derivSignLeft_eq_zero_iff p a).not.2 hp)

/-- Deleting the zero entries does not change the right-hand variations. -/
@[simp]
theorem signVariationsRight_filter_ne_zero (cs : List R[X]) (a : R) :
    signVariationsRight (cs.filter fun p ↦ !decide (p = 0)) a = signVariationsRight cs a := by
  first
  | rw [signVariationsRight_def, signVariationsRight_def,
      ← List.signVariations_filter_ne_zero (cs.map _), List.filter_map]
    simp [Function.comp_def]

/-- Deleting the zero entries does not change the left-hand variations. -/
@[simp]
theorem signVariationsLeft_filter_ne_zero (cs : List R[X]) (a : R) :
    signVariationsLeft (cs.filter fun p ↦ !decide (p = 0)) a = signVariationsLeft cs a := by
  first
  | rw [signVariationsLeft_def, signVariationsLeft_def,
      ← List.signVariations_filter_ne_zero (cs.map _), List.filter_map]
    simp [Function.comp_def]

/-- Multiplying every entry by a common nonzero polynomial does not change the right-hand
variations at any point, even one where that polynomial vanishes. -/
theorem signVariationsRight_map_mul (cs : List R[X]) {d : R[X]} (hd : d ≠ 0) (a : R) :
    signVariationsRight (cs.map (d * ·)) a = signVariationsRight cs a := by
  first
  | simpa only [signVariationsRight_def, List.map_map, Function.comp_def, derivSignRight_mul] using
      List.signVariations_map_signType_mul_left (cs.map (·.derivSignRight a))
        ((derivSignRight_eq_zero_iff d a).not.2 hd)

/-- Multiplying every entry by a common nonzero polynomial does not change the left-hand
variations at any point, even one where that polynomial vanishes. -/
theorem signVariationsLeft_map_mul (cs : List R[X]) {d : R[X]} (hd : d ≠ 0) (a : R) :
    signVariationsLeft (cs.map (d * ·)) a = signVariationsLeft cs a := by
  first
  | simpa only [signVariationsLeft_def, List.map_map, Function.comp_def, derivSignLeft_mul] using
      List.signVariations_map_signType_mul_left (cs.map (·.derivSignLeft a))
        ((derivSignLeft_eq_zero_iff d a).not.2 hd)

end OrderedRing

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Multiplying both inputs by a common nonzero polynomial does not change the right-hand
variations of their signed remainder sequence. -/
@[simp]
theorem signVariationsRight_sturmSeq_mul_left {r : R[X]} (hr : r ≠ 0) (p q : R[X]) (a : R) :
    signVariationsRight (sturmSeq (r * p) (r * q)) a = signVariationsRight (sturmSeq p q) a := by
  first
  | rw [sturmSeq_mul_left hr, signVariationsRight_map_mul _ hr]

/-- Multiplying both inputs by a common nonzero polynomial does not change the left-hand
variations of their signed remainder sequence. -/
@[simp]
theorem signVariationsLeft_sturmSeq_mul_left {r : R[X]} (hr : r ≠ 0) (p q : R[X]) (a : R) :
    signVariationsLeft (sturmSeq (r * p) (r * q)) a = signVariationsLeft (sturmSeq p q) a := by
  first
  | rw [sturmSeq_mul_left hr, signVariationsLeft_map_mul _ hr]

/-- The right-hand variations at `a` are the variations at every point of a small enough
interval to the right of `a`. -/
theorem exists_signVariationsRight (cs : List R[X]) (a : R) :
    ∃ u, a < u ∧ ∀ x ∈ Ioo a u, signVariationsAt cs x = signVariationsRight cs a := by
  first
  | obtain ⟨u, hau, hu⟩ := cs.exists_signs_right a
    exact ⟨u, hau, fun x hx => signVariationsAt_eq_right fun p hp => hu p hp x hx⟩

/-- The left-hand variations at `a` are the variations at every point of a small enough
interval to the left of `a`. -/
theorem exists_signVariationsLeft (cs : List R[X]) (a : R) :
    ∃ l, l < a ∧ ∀ x ∈ Ioo l a, signVariationsAt cs x = signVariationsLeft cs a := by
  first
  | obtain ⟨l, hla, hl⟩ := cs.exists_signs_left a
    exact ⟨l, hla, fun x hx => signVariationsAt_eq_left fun p hp => hl p hp x hx⟩

variable [IsRealClosed R]

section Chain

variable {p f : R[X]} {cs : List R[X]}

/-- **Sturm–Tarski with one-sided endpoints.** For a signed remainder chain with head `p` and
query seed `f`, and any `a < b`, the right-hand variations at `a` minus the left-hand
variations at `b` is the sum of the signs of `f` at the distinct roots of `p` in `(a, b)`.
The endpoints may be roots of any chain entry. -/
theorem sum_sign_Ioo (h : IsSignedRemainderSeq (p :: cs))
    (hseed : IsTarskiSeed p f (cs.head?.getD 0)) {a b : R} (hab : a < b) :
    (signVariationsRight (p :: cs) a : ℤ) - signVariationsLeft (p :: cs) b =
      ∑ r ∈ p.roots.toFinset with a < r ∧ r < b, (sign (f.eval r) : ℤ) := by
  first
  | have hp : p ≠ 0 := h.nonzero p (by simp)
    -- Move the endpoints inwards to nearby points `a' < b'` realizing the one-sided signs.
    -- Then `p` has no roots in `(a, a']` or `[b', b)`, and `sum_sign` applies on `(a', b')`.
    obtain ⟨u, hau, hu⟩ := (p :: cs).exists_signs_right a
    obtain ⟨l, hlb, hl⟩ := (p :: cs).exists_signs_left b
    obtain ⟨a', haa', ha'⟩ := exists_between (lt_min hau hab)
    obtain ⟨b', hb', hb'b⟩ := exists_between (max_lt hlb (ha'.trans_le (min_le_right _ _)))
    have hpu (x : R) (hx : x ∈ Ioo a u) : p.eval x ≠ 0 :=
      eval_ne_zero_of_sign_eq_derivSignRight hp (hu p (by simp) x hx)
    have hpl (x : R) (hx : x ∈ Ioo l b) : p.eval x ≠ 0 :=
      eval_ne_zero_of_sign_eq_derivSignLeft hp (hl p (by simp) x hx)
    have ha'u : a' ∈ Ioo a u := ⟨haa', ha'.trans_le (min_le_left _ _)⟩
    have hb'l : b' ∈ Ioo l b := ⟨(le_max_left _ _).trans_lt hb', hb'b⟩
    have hfilter : p.roots.toFinset.filter (fun r => a < r ∧ r < b) =
        p.roots.toFinset.filter (fun r => a' < r ∧ r < b') := by
      refine Finset.filter_congr fun r hr => ?_
      have hr0 : p.eval r = 0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp hr)
      refine ⟨fun ⟨har, hrb⟩ => ⟨lt_of_not_ge fun hra' => hpu r ⟨har, hra'.trans_lt ha'u.2⟩ hr0,
        lt_of_not_ge fun hb'r => hpl r ⟨hb'l.1.trans_le hb'r, hrb⟩ hr0⟩,
        fun ⟨ha'r, hrb'⟩ => ⟨haa'.trans ha'r, hrb'.trans hb'b⟩⟩
    rw [hfilter, ← signVariationsAt_eq_right fun q hq => hu q hq a' ha'u,
      ← signVariationsAt_eq_left fun q hq => hl q hq b' hb'l]
    exact sum_sign h hseed ((le_max_right _ _).trans_lt hb') (hpu a' ha'u) (hpl b' hb'l)

/-- **The contribution of a point.** For a signed remainder chain with head `p` and query seed
`f`, the variations drop across `a` by the sign of `f` at `a` if `a` is a root of `p`, and do
not change otherwise. -/
theorem signVariationsLeft_sub_signVariationsRight (h : IsSignedRemainderSeq (p :: cs))
    (hseed : IsTarskiSeed p f (cs.head?.getD 0)) (a : R) :
    (signVariationsLeft (p :: cs) a : ℤ) - signVariationsRight (p :: cs) a =
      if p.eval a = 0 then (sign (f.eval a) : ℤ) else 0 := by
  first
  | have hp : p ≠ 0 := h.nonzero p (by simp)
    -- Compare with Sturm–Tarski on an interval around `a` containing no other root of `p`.
    obtain ⟨l, hla, hl⟩ := (p :: cs).exists_signs_left a
    obtain ⟨u, hau, hu⟩ := (p :: cs).exists_signs_right a
    obtain ⟨l', hll', hl'a⟩ := exists_between hla
    obtain ⟨u', hau', hu'u⟩ := exists_between hau
    have hpl (x : R) (hx : x ∈ Ioo l a) : p.eval x ≠ 0 :=
      eval_ne_zero_of_sign_eq_derivSignLeft hp (hl p (by simp) x hx)
    have hpu (x : R) (hx : x ∈ Ioo a u) : p.eval x ≠ 0 :=
      eval_ne_zero_of_sign_eq_derivSignRight hp (hu p (by simp) x hx)
    have hfilter : p.roots.toFinset.filter (fun r => l' < r ∧ r < u') =
        p.roots.toFinset.filter (fun r => False ∨ r = a) := by
      refine Finset.filter_congr fun r hr => ?_
      have hr0 : p.eval r = 0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp hr)
      refine ⟨fun ⟨hl'r, hru'⟩ => .inr ?_, ?_⟩
      · rcases lt_trichotomy r a with hra | rfl | har
        · exact absurd hr0 (hpl r ⟨hll'.trans hl'r, hra⟩)
        · rfl
        · exact absurd hr0 (hpu r ⟨har, hru'.trans hu'u⟩)
      · rintro (h | rfl)
        exacts [h.elim, ⟨hl'a, hau'⟩]
    have hs := sum_sign h hseed (hl'a.trans hau') (hpl l' ⟨hll', hl'a⟩) (hpu u' ⟨hau', hu'u⟩)
    rw [signVariationsAt_eq_left fun q hq => hl q hq l' ⟨hll', hl'a⟩,
      signVariationsAt_eq_right fun q hq => hu q hq u' ⟨hau', hu'u⟩, hfilter,
      Finset.sum_filter_or_eq_of_not _ _ _ not_false] at hs
    simpa [mem_roots hp] using hs

/-- **Sturm–Tarski on `(a, b]`.** The contribution of the closed endpoint `b` is added
explicitly to the open-interval formula. -/
theorem sum_sign_Ioc (h : IsSignedRemainderSeq (p :: cs))
    (hseed : IsTarskiSeed p f (cs.head?.getD 0)) {a b : R} (hab : a ≤ b) :
    (signVariationsRight (p :: cs) a : ℤ) - signVariationsLeft (p :: cs) b +
        (if p.eval b = 0 then (sign (f.eval b) : ℤ) else 0) =
      ∑ r ∈ p.roots.toFinset with a < r ∧ r ≤ b, (sign (f.eval r) : ℤ) := by
  first
  | rcases hab.lt_or_eq with hab | rfl
    · have hIoc (r : R) : a < r ∧ r ≤ b ↔ (a < r ∧ r < b) ∨ r = b := by
        rw [← mem_Ioc, ← Ioo_insert_right hab, mem_insert_iff, mem_Ioo, or_comm]
      rw [Finset.filter_congr fun r _ => hIoc r,
        Finset.sum_filter_or_eq_of_not _ _ _ fun h => h.2.false,
        sum_sign_Ioo h hseed hab]
      simp [mem_roots (h.nonzero p (by simp))]
    · rw [← signVariationsLeft_sub_signVariationsRight h hseed a,
        Finset.filter_false_of_mem fun r _ h => h.1.not_ge h.2]
      simp

/-- **Sturm–Tarski on `[a, b)`.** The contribution of the closed endpoint `a` is added
explicitly to the open-interval formula. -/
theorem sum_sign_Ico (h : IsSignedRemainderSeq (p :: cs))
    (hseed : IsTarskiSeed p f (cs.head?.getD 0)) {a b : R} (hab : a ≤ b) :
    (signVariationsRight (p :: cs) a : ℤ) - signVariationsLeft (p :: cs) b +
        (if p.eval a = 0 then (sign (f.eval a) : ℤ) else 0) =
      ∑ r ∈ p.roots.toFinset with a ≤ r ∧ r < b, (sign (f.eval r) : ℤ) := by
  first
  | rcases hab.lt_or_eq with hab | rfl
    · have hIco (r : R) : a ≤ r ∧ r < b ↔ (a < r ∧ r < b) ∨ r = a := by
        rw [← mem_Ico, ← Ioo_insert_left hab, mem_insert_iff, mem_Ioo, or_comm]
      rw [Finset.filter_congr fun r _ => hIco r,
        Finset.sum_filter_or_eq_of_not _ _ _ fun h => h.1.false,
        sum_sign_Ioo h hseed hab]
      simp [mem_roots (h.nonzero p (by simp))]
    · rw [← signVariationsLeft_sub_signVariationsRight h hseed a,
        Finset.filter_false_of_mem fun r _ h => h.2.not_ge h.1]
      simp

/-- **Sturm–Tarski on `[a, b]`.** The contributions of both closed endpoints are added
explicitly to the open-interval formula. For `a = b` this is the contribution of a point. -/
theorem sum_sign_Icc (h : IsSignedRemainderSeq (p :: cs))
    (hseed : IsTarskiSeed p f (cs.head?.getD 0)) {a b : R} (hab : a ≤ b) :
    (signVariationsRight (p :: cs) a : ℤ) - signVariationsLeft (p :: cs) b +
        (if p.eval a = 0 then (sign (f.eval a) : ℤ) else 0) +
        (if p.eval b = 0 then (sign (f.eval b) : ℤ) else 0) =
      ∑ r ∈ p.roots.toFinset with a ≤ r ∧ r ≤ b, (sign (f.eval r) : ℤ) := by
  first
  | have hIcc (r : R) : a ≤ r ∧ r ≤ b ↔ (a < r ∧ r ≤ b) ∨ r = a := by
      rw [← mem_Icc, ← Ioc_insert_left hab, mem_insert_iff, mem_Ioc, or_comm]
    rw [Finset.filter_congr fun r _ => hIcc r,
      Finset.sum_filter_or_eq_of_not _ _ _ fun h => h.1.false, ← sum_sign_Ioc h hseed hab]
    simp [mem_roots (h.nonzero p (by simp))]
    ring

end Chain

section SturmSeq

variable {a b : R}

/-- One-sided Sturm–Tarski on `(a, b)` for Mathlib's signed remainder sequence. -/
theorem sum_sign_sturmSeq_Ioo (p f : R[X]) (hab : a < b) :
    (signVariationsRight (sturmSeq p (f * p.derivative)) a : ℤ) -
        signVariationsLeft (sturmSeq p (f * p.derivative)) b =
      ∑ r ∈ p.roots.toFinset with a < r ∧ r < b, (sign (f.eval r) : ℤ) := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    have hsigned := IsSignedRemainderSeq.sturmSeq p (f * p.derivative)
    have hseed := (IsTarskiSeed.mul_derivative p f).sturmSeq
    rw [sturmSeq_cons hp] at hsigned hseed ⊢
    exact sum_sign_Ioo hsigned hseed hab

/-- One-sided Sturm–Tarski on `(a, b]` for Mathlib's signed remainder sequence. -/
theorem sum_sign_sturmSeq_Ioc {p : R[X]} (hp : p ≠ 0) (f : R[X]) (hab : a ≤ b) :
    (signVariationsRight (sturmSeq p (f * p.derivative)) a : ℤ) -
        signVariationsLeft (sturmSeq p (f * p.derivative)) b +
        (if p.eval b = 0 then (sign (f.eval b) : ℤ) else 0) =
      ∑ r ∈ p.roots.toFinset with a < r ∧ r ≤ b, (sign (f.eval r) : ℤ) := by
  first
  | have hsigned := IsSignedRemainderSeq.sturmSeq p (f * p.derivative)
    have hseed := (IsTarskiSeed.mul_derivative p f).sturmSeq
    rw [sturmSeq_cons hp] at hsigned hseed ⊢
    exact sum_sign_Ioc hsigned hseed hab

/-- One-sided Sturm–Tarski on `[a, b)` for Mathlib's signed remainder sequence. -/
theorem sum_sign_sturmSeq_Ico {p : R[X]} (hp : p ≠ 0) (f : R[X]) (hab : a ≤ b) :
    (signVariationsRight (sturmSeq p (f * p.derivative)) a : ℤ) -
        signVariationsLeft (sturmSeq p (f * p.derivative)) b +
        (if p.eval a = 0 then (sign (f.eval a) : ℤ) else 0) =
      ∑ r ∈ p.roots.toFinset with a ≤ r ∧ r < b, (sign (f.eval r) : ℤ) := by
  first
  | have hsigned := IsSignedRemainderSeq.sturmSeq p (f * p.derivative)
    have hseed := (IsTarskiSeed.mul_derivative p f).sturmSeq
    rw [sturmSeq_cons hp] at hsigned hseed ⊢
    exact sum_sign_Ico hsigned hseed hab

/-- One-sided Sturm–Tarski on `[a, b]` for Mathlib's signed remainder sequence. -/
theorem sum_sign_sturmSeq_Icc {p : R[X]} (hp : p ≠ 0) (f : R[X]) (hab : a ≤ b) :
    (signVariationsRight (sturmSeq p (f * p.derivative)) a : ℤ) -
        signVariationsLeft (sturmSeq p (f * p.derivative)) b +
        (if p.eval a = 0 then (sign (f.eval a) : ℤ) else 0) +
        (if p.eval b = 0 then (sign (f.eval b) : ℤ) else 0) =
      ∑ r ∈ p.roots.toFinset with a ≤ r ∧ r ≤ b, (sign (f.eval r) : ℤ) := by
  first
  | have hsigned := IsSignedRemainderSeq.sturmSeq p (f * p.derivative)
    have hseed := (IsTarskiSeed.mul_derivative p f).sturmSeq
    rw [sturmSeq_cons hp] at hsigned hseed ⊢
    exact sum_sign_Icc hsigned hseed hab

/-- Sturm's count of the distinct roots in `(a, b)`, with no condition on the endpoints. -/
theorem card_roots_toFinset_Ioo (p : R[X]) (hab : a < b) :
    (signVariationsRight (sturmSeq p p.derivative) a : ℤ) -
        signVariationsLeft (sturmSeq p p.derivative) b =
      (p.roots.toFinset.filter fun r => a < r ∧ r < b).card := by
  first
  | simpa using sum_sign_sturmSeq_Ioo p 1 hab

/-- Sturm's count of the distinct roots in `(a, b]`. -/
theorem card_roots_toFinset_Ioc {p : R[X]} (hp : p ≠ 0) (hab : a ≤ b) :
    (signVariationsRight (sturmSeq p p.derivative) a : ℤ) -
        signVariationsLeft (sturmSeq p p.derivative) b +
        (if p.eval b = 0 then 1 else 0) =
      (p.roots.toFinset.filter fun r => a < r ∧ r ≤ b).card := by
  first
  | simpa using sum_sign_sturmSeq_Ioc hp 1 hab

/-- Sturm's count of the distinct roots in `[a, b)`. -/
theorem card_roots_toFinset_Ico {p : R[X]} (hp : p ≠ 0) (hab : a ≤ b) :
    (signVariationsRight (sturmSeq p p.derivative) a : ℤ) -
        signVariationsLeft (sturmSeq p p.derivative) b +
        (if p.eval a = 0 then 1 else 0) =
      (p.roots.toFinset.filter fun r => a ≤ r ∧ r < b).card := by
  first
  | simpa using sum_sign_sturmSeq_Ico hp 1 hab

/-- Sturm's count of the distinct roots in `[a, b]`. -/
theorem card_roots_toFinset_Icc {p : R[X]} (hp : p ≠ 0) (hab : a ≤ b) :
    (signVariationsRight (sturmSeq p p.derivative) a : ℤ) -
        signVariationsLeft (sturmSeq p p.derivative) b +
        (if p.eval a = 0 then 1 else 0) + (if p.eval b = 0 then 1 else 0) =
      (p.roots.toFinset.filter fun r => a ≤ r ∧ r ≤ b).card := by
  first
  | simpa using sum_sign_sturmSeq_Icc hp 1 hab

end SturmSeq

end TauCeti.Sturm
end -- closes the original EOF section from source line 54
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/OneSided.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Eval/Infinity.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Polynomial signs at infinity over an ordered field

A coefficient bound makes the leading term dominate all lower terms.
The bound belongs to the field itself; no Archimedean assumption is used.
-/

public section

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Beyond a field-valued coefficient bound, a polynomial has the sign
of its leading coefficient. -/
theorem exists_sign_atTop (p : R[X]) : ∃ B : R, ∀ x, B < x →
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  first
  | classical
    by_cases hn : p.natDegree = 0
    · refine ⟨0, fun x _ => ?_⟩
      rw [eq_C_of_natDegree_eq_zero hn]
      simp
    have hdegree : 1 ≤ p.natDegree := Nat.one_le_iff_ne_zero.mpr hn
    have hp : p ≠ 0 := fun h => hn (by simp [h])
    have hlc : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
    let S := ∑ i ∈ Finset.range p.natDegree, |p.coeff i|
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg (p.coeff i)
    refine ⟨1 + S / |p.leadingCoeff|, fun x hx => ?_⟩
    have hx1 : 1 < x := lt_of_le_of_lt
      (le_add_of_nonneg_right (div_nonneg hS hlc.le)) hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hdom : S < |p.leadingCoeff| * x := by
      rw [mul_comm]
      apply (div_lt_iff₀ hlc).mp
      linarith
    let t := ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i
    have ht : |t| ≤ S * x ^ (p.natDegree - 1) := by
      calc
        |t| ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i * x ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * x ^ (p.natDegree - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow, abs_of_pos hx0]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx1.le (by simpa using Nat.le_pred_of_lt (Finset.mem_range.mp hi)))
            (abs_nonneg _)
        _ = S * x ^ (p.natDegree - 1) := (Finset.sum_mul _ _ _).symm
    have hsmall : |t| < |p.leadingCoeff| * x ^ p.natDegree := by
      have h := mul_lt_mul_of_pos_right hdom (pow_pos hx0 (p.natDegree - 1))
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hdegree] at h
      exact ht.trans_lt h
    have heval : p.eval x = t + p.leadingCoeff * x ^ p.natDegree := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]
    rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hneg | hpos
    · rw [abs_of_neg hneg] at hsmall
      rw [sign_neg hneg, heval]
      apply sign_neg
      have := le_abs_self t
      nlinarith
    · rw [abs_of_pos hpos] at hsmall
      rw [sign_pos hpos, heval]
      apply sign_pos
      have := neg_abs_le t
      nlinarith

/-- Below some field-valued bound, the sign gains the degree-parity factor. -/
theorem exists_sign_atBot (p : R[X]) : ∃ B : R, ∀ x, x < B →
    SignType.sign (p.eval x) = SignType.sign (p.leadingCoeff * (-1) ^ p.natDegree) := by
  first
  | obtain ⟨B, hB⟩ := exists_sign_atTop (p.comp (-X))
    refine ⟨-B, fun x hx => ?_⟩
    have hs := hB (-x) (by linarith)
    simpa only [eval_comp, eval_neg, eval_X, neg_neg,
      leadingCoeff_comp (by simp : (-X : R[X]).natDegree ≠ 0),
      leadingCoeff_neg, leadingCoeff_X] using hs

end Polynomial

namespace List

open Polynomial Filter

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A uniform right bound for the leading-coefficient signs of a polynomial list. -/
theorem exists_signs_atTop (cs : List (Polynomial R)) : ∃ B : R,
    ∀ p ∈ cs, ∀ x, B < x → SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  first
  | have he : ∀ᶠ x in atTop, ∀ p ∈ cs,
        SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
      apply cs.finite_toSet.eventually_all.mpr
      intro p _
      obtain ⟨B, hB⟩ := exists_sign_atTop p
      exact (eventually_gt_atTop B).mono fun x hx => hB x hx
    obtain ⟨B, hB⟩ := eventually_atTop.mp he
    exact ⟨B, fun p hp x hx => hB x hx.le p hp⟩

/-- A uniform left bound for the degree-parity signs of a polynomial list. -/
theorem exists_signs_atBot (cs : List (Polynomial R)) : ∃ B : R,
    ∀ p ∈ cs, ∀ x, x < B →
      SignType.sign (p.eval x) = SignType.sign (p.leadingCoeff * (-1) ^ p.natDegree) := by
  first
  | have he : ∀ᶠ x in atBot, ∀ p ∈ cs,
        SignType.sign (p.eval x) = SignType.sign (p.leadingCoeff * (-1) ^ p.natDegree) := by
      apply cs.finite_toSet.eventually_all.mpr
      intro p _
      obtain ⟨B, hB⟩ := exists_sign_atBot p
      exact (eventually_lt_atBot B).mono fun x hx => hB x hx
    obtain ⟨B, hB⟩ := eventually_atBot.mp he
    exact ⟨B, fun p hp x hx => hB x hx.le p hp⟩

end List
end -- closes the original EOF section from source line 23
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Eval/Infinity.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/Infinity.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Sturm–Tarski with infinite endpoints

Leading coefficients and degree parity compute the sign variations at both
infinities. These satisfy the append, negation and zero-deletion laws of
`List.signVariations`, and are unchanged by multiplying every entry by a common
nonzero polynomial. Together with one-sided signs at finite endpoints, they give
half-line and whole-field Sturm–Tarski identities for signed remainder chains
and for `Polynomial.sturmSeq`, including root counts. Finite endpoints may be
roots of any chain entry.
-/

public section

namespace TauCeti.Sturm

open _root_.Polynomial

section Semiring

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- Sign variations at positive infinity. -/
noncomputable def signVariationsAtTop (cs : List (Polynomial R)) : ℕ :=
  List.signVariations (cs.map Polynomial.leadingCoeff)

/-- Unfold positive-infinity variations as variations of the leading coefficients. -/
theorem signVariationsAtTop_def (cs : List (Polynomial R)) :
    signVariationsAtTop cs = List.signVariations (cs.map Polynomial.leadingCoeff) := (rfl)

@[simp, grind =]
theorem signVariationsAtTop_nil : signVariationsAtTop ([] : List R[X]) = 0 := by
  first
  | simp [signVariationsAtTop_def]

@[simp, grind =]
theorem signVariationsAtTop_singleton (p : R[X]) : signVariationsAtTop [p] = 0 := by
  first
  | simp [signVariationsAtTop_def]

/-- Matching the leading-coefficient signs realizes positive-infinity variations. -/
theorem signVariationsAt_eq_atTop {cs : List (Polynomial R)} {x : R}
    (h : ∀ p ∈ cs, SignType.sign (p.eval x) = SignType.sign p.leadingCoeff) :
    signVariationsAt cs x = signVariationsAtTop cs := by
  first
  | rw [signVariationsAt_def, signVariationsAtTop_def]
    apply List.signVariations_congr
    simp only [List.map_map]
    exact List.map_congr_left h

/-- Ordered coefficient embeddings preserve variations at positive infinity. -/
@[simp]
theorem signVariationsAtTop_map {S : Type*} [Semiring S] [LinearOrder S]
    (cs : List R[X]) (f : R →+* S) (hf : StrictMono f) :
    signVariationsAtTop (cs.map (Polynomial.map f)) = signVariationsAtTop cs := by
  first
  | rw [signVariationsAtTop_def, signVariationsAtTop_def]
    apply List.signVariations_congr
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun p _ ↦ by
      rw [leadingCoeff_map_of_injective hf.injective]
      exact hf.sign_comp _

/-- The variations at positive infinity of a concatenation are those of the two parts, plus one
exactly when the last nonzero leading coefficient of the first part and the first nonzero leading
coefficient of the second part have opposite signs. -/
theorem signVariationsAtTop_append (cs ds : List R[X]) :
    signVariationsAtTop (cs ++ ds) =
      signVariationsAtTop cs +
        (if List.lastSign (cs.map leadingCoeff) * List.firstSign (ds.map leadingCoeff) = -1
          then 1 else 0) +
        signVariationsAtTop ds := by
  first
  | simp only [signVariationsAtTop_def, List.map_append, List.signVariations_append]

/-- The variations at positive infinity split at any nonzero entry. -/
theorem signVariationsAtTop_append_cons_of_ne_zero (cs ds : List R[X]) {p : R[X]} (hp : p ≠ 0) :
    signVariationsAtTop (cs ++ p :: ds) =
      signVariationsAtTop (cs ++ [p]) + signVariationsAtTop (p :: ds) := by
  first
  | simpa only [signVariationsAtTop_def, List.map_append, List.map_cons, List.map_nil] using
      List.signVariations_append_cons_of_ne_zero _ _ (leadingCoeff_ne_zero.2 hp)

/-- Deleting the zero entries does not change the variations at positive infinity. -/
@[simp]
theorem signVariationsAtTop_filter_ne_zero (cs : List R[X]) :
    signVariationsAtTop (cs.filter fun p ↦ !decide (p = 0)) = signVariationsAtTop cs := by
  first
  | rw [signVariationsAtTop_def, signVariationsAtTop_def,
      ← List.signVariations_filter_ne_zero (cs.map _), List.filter_map]
    simp [Function.comp_def]

end Semiring

section Ring

variable {R : Type*} [Ring R] [LinearOrder R]

/-- Sign variations at negative infinity. -/
noncomputable def signVariationsAtBot (cs : List (Polynomial R)) : ℕ :=
  List.signVariations (cs.map (fun p => p.leadingCoeff * (-1) ^ p.natDegree))

/-- Unfold negative-infinity variations using leading coefficients and degree parity. -/
theorem signVariationsAtBot_def (cs : List (Polynomial R)) :
    signVariationsAtBot cs =
      List.signVariations (cs.map (fun p => p.leadingCoeff * (-1) ^ p.natDegree)) := (rfl)

@[simp, grind =]
theorem signVariationsAtBot_nil : signVariationsAtBot ([] : List R[X]) = 0 := by
  first
  | simp [signVariationsAtBot_def]

@[simp, grind =]
theorem signVariationsAtBot_singleton (p : R[X]) : signVariationsAtBot [p] = 0 := by
  first
  | simp [signVariationsAtBot_def]

/-- Matching the parity-adjusted leading signs realizes negative-infinity variations. -/
theorem signVariationsAt_eq_atBot {cs : List (Polynomial R)} {x : R}
    (h : ∀ p ∈ cs,
      SignType.sign (p.eval x) = SignType.sign (p.leadingCoeff * (-1) ^ p.natDegree)) :
    signVariationsAt cs x = signVariationsAtBot cs := by
  first
  | rw [signVariationsAt_def, signVariationsAtBot_def]
    apply List.signVariations_congr
    simp only [List.map_map]
    exact List.map_congr_left h

/-- Ordered coefficient embeddings preserve variations at negative infinity. -/
@[simp]
theorem signVariationsAtBot_map {S : Type*} [Ring S] [LinearOrder S]
    (cs : List R[X]) (f : R →+* S) (hf : StrictMono f) :
    signVariationsAtBot (cs.map (Polynomial.map f)) = signVariationsAtBot cs := by
  first
  | rw [signVariationsAtBot_def, signVariationsAtBot_def]
    apply List.signVariations_congr
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun p _ ↦ by
      rw [leadingCoeff_map_of_injective hf.injective, natDegree_map_eq_of_injective hf.injective]
      simpa only [map_mul, map_pow, map_neg, map_one] using
        hf.sign_comp (p.leadingCoeff * (-1) ^ p.natDegree)

/-- The variations at negative infinity of a concatenation are those of the two parts, plus one
exactly when the last nonzero parity-adjusted leading coefficient of the first part and the first
nonzero one of the second part have opposite signs. -/
theorem signVariationsAtBot_append (cs ds : List R[X]) :
    signVariationsAtBot (cs ++ ds) =
      signVariationsAtBot cs +
        (if List.lastSign (cs.map fun p ↦ p.leadingCoeff * (-1) ^ p.natDegree) *
            List.firstSign (ds.map fun p ↦ p.leadingCoeff * (-1) ^ p.natDegree) = -1
          then 1 else 0) +
        signVariationsAtBot ds := by
  first
  | simp only [signVariationsAtBot_def, List.map_append, List.signVariations_append]

/-- The variations at negative infinity split at any nonzero entry. -/
theorem signVariationsAtBot_append_cons_of_ne_zero (cs ds : List R[X]) {p : R[X]} (hp : p ≠ 0) :
    signVariationsAtBot (cs ++ p :: ds) =
      signVariationsAtBot (cs ++ [p]) + signVariationsAtBot (p :: ds) := by
  first
  | simpa only [signVariationsAtBot_def, List.map_append, List.map_cons, List.map_nil] using
      List.signVariations_append_cons_of_ne_zero _ _
        ((isUnit_neg_one.pow _).mul_left_eq_zero.not.2 (leadingCoeff_ne_zero.2 hp))

/-- Deleting the zero entries does not change the variations at negative infinity. -/
@[simp]
theorem signVariationsAtBot_filter_ne_zero (cs : List R[X]) :
    signVariationsAtBot (cs.filter fun p ↦ !decide (p = 0)) = signVariationsAtBot cs := by
  first
  | rw [signVariationsAtBot_def, signVariationsAtBot_def,
      ← List.signVariations_filter_ne_zero (cs.map _), List.filter_map]
    simp [Function.comp_def, (isUnit_neg_one.pow _).mul_left_eq_zero]

/-- Negating every entry does not change the variations at positive infinity. -/
@[simp]
theorem signVariationsAtTop_map_neg [AddLeftStrictMono R] (cs : List R[X]) :
    signVariationsAtTop (cs.map Neg.neg) = signVariationsAtTop cs := by
  first
  | simpa only [signVariationsAtTop_def, List.map_map, Function.comp_def, leadingCoeff_neg] using
      List.signVariations_map_of_sign_eq_neg Left.sign_neg (cs.map leadingCoeff)

/-- Negating every entry does not change the variations at negative infinity. -/
@[simp]
theorem signVariationsAtBot_map_neg [AddLeftStrictMono R] (cs : List R[X]) :
    signVariationsAtBot (cs.map Neg.neg) = signVariationsAtBot cs := by
  first
  | simpa only [signVariationsAtBot_def, List.map_map, Function.comp_def, leadingCoeff_neg,
      natDegree_neg, neg_mul] using
      List.signVariations_map_of_sign_eq_neg Left.sign_neg
        (cs.map fun p ↦ p.leadingCoeff * (-1) ^ p.natDegree)

variable [IsStrictOrderedRing R]

/-- Multiplying every entry by a common nonzero polynomial does not change the variations at
positive infinity. -/
theorem signVariationsAtTop_map_mul (cs : List R[X]) {d : R[X]} (hd : d ≠ 0) :
    signVariationsAtTop (cs.map (d * ·)) = signVariationsAtTop cs := by
  first
  | simpa only [signVariationsAtTop_def, List.map_map, Function.comp_def, leadingCoeff_mul] using
      List.signVariations_map_mul_left (cs.map leadingCoeff) (leadingCoeff_ne_zero.2 hd)

/-- Multiplying every entry by a common nonzero polynomial does not change the variations at
negative infinity. -/
theorem signVariationsAtBot_map_mul (cs : List R[X]) {d : R[X]} (hd : d ≠ 0) :
    signVariationsAtBot (cs.map (d * ·)) = signVariationsAtBot cs := by
  first
  | have h (p : R[X]) : (d * p).leadingCoeff * (-1) ^ (d * p).natDegree =
        d.leadingCoeff * (-1) ^ d.natDegree * (p.leadingCoeff * (-1) ^ p.natDegree) := by
      rcases eq_or_ne p 0 with rfl | hp
      · simp
      rw [leadingCoeff_mul, natDegree_mul hd hp, pow_add]
      rcases neg_one_pow_eq_or R d.natDegree with h | h <;> simp [h, mul_assoc]
    simpa only [signVariationsAtBot_def, List.map_map, Function.comp_def, h] using
      List.signVariations_map_mul_left (cs.map fun p ↦ p.leadingCoeff * (-1) ^ p.natDegree)
        ((isUnit_neg_one.pow _).mul_left_eq_zero.not.2 (leadingCoeff_ne_zero.2 hd))

end Ring

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Multiplying both inputs by a common nonzero polynomial does not change the variations at
positive infinity of their signed remainder sequence. -/
@[simp]
theorem signVariationsAtTop_sturmSeq_mul_left {r : R[X]} (hr : r ≠ 0) (p q : R[X]) :
    signVariationsAtTop (sturmSeq (r * p) (r * q)) = signVariationsAtTop (sturmSeq p q) := by
  first
  | rw [sturmSeq_mul_left hr, signVariationsAtTop_map_mul _ hr]

/-- Multiplying both inputs by a common nonzero polynomial does not change the variations at
negative infinity of their signed remainder sequence. -/
@[simp]
theorem signVariationsAtBot_sturmSeq_mul_left {r : R[X]} (hr : r ≠ 0) (p q : R[X]) :
    signVariationsAtBot (sturmSeq (r * p) (r * q)) = signVariationsAtBot (sturmSeq p q) := by
  first
  | rw [sturmSeq_mul_left hr, signVariationsAtBot_map_mul _ hr]

/-- The variation count stabilizes at positive infinity, even for lists containing zero. -/
theorem exists_signVariationsAtTop (cs : List (Polynomial R)) :
    ∃ B : R, ∀ x, B < x → signVariationsAt cs x = signVariationsAtTop cs := by
  first
  | obtain ⟨B, hB⟩ := List.exists_signs_atTop cs
    exact ⟨B, fun x hx => signVariationsAt_eq_atTop (fun p hp => hB p hp x hx)⟩

/-- The variation count stabilizes at negative infinity, even for lists containing zero. -/
theorem exists_signVariationsAtBot (cs : List (Polynomial R)) :
    ∃ B : R, ∀ x, x < B → signVariationsAt cs x = signVariationsAtBot cs := by
  first
  | obtain ⟨B, hB⟩ := List.exists_signs_atBot cs
    exact ⟨B, fun x hx => signVariationsAt_eq_atBot (fun p hp => hB p hp x hx)⟩

/-- Far enough to the right, finite evaluation realizes the infinity signs and
lies beyond every chain root. The bound belongs to the ordered field itself. -/
theorem exists_atTop (cs : List (Polynomial R)) (hne : ∀ p ∈ cs, p ≠ 0) :
    ∃ B : R, (∀ x, B < x → signVariationsAt cs x = signVariationsAtTop cs) ∧
      ∀ p ∈ cs, ∀ r, p.eval r = 0 → r ≤ B := by
  first
  | obtain ⟨B, hB⟩ := List.exists_signs_atTop cs
    refine ⟨B, ?_, ?_⟩
    · exact fun x hx => signVariationsAt_eq_atTop (fun p hp => hB p hp x hx)
    · intro p hp r hr
      by_contra! hBr
      have hs := hB p hp r hBr
      rw [hr, sign_zero] at hs
      exact leadingCoeff_ne_zero.mpr (hne p hp) (sign_eq_zero_iff.mp hs.symm)

/-- Far enough to the left, finite evaluation realizes the negative-infinity
variations, and every chain root lies above the bound. -/
theorem exists_atBot (cs : List (Polynomial R)) (hne : ∀ p ∈ cs, p ≠ 0) :
    ∃ B : R, (∀ x, x < B → signVariationsAt cs x = signVariationsAtBot cs) ∧
      ∀ p ∈ cs, ∀ r, p.eval r = 0 → B ≤ r := by
  first
  | obtain ⟨B, hB⟩ := List.exists_signs_atBot cs
    refine ⟨B, ?_, ?_⟩
    · exact fun x hx => signVariationsAt_eq_atBot (fun p hp => hB p hp x hx)
    · intro p hp r hr
      by_contra! hrB
      have hs := hB p hp r hrB
      rw [hr, sign_zero] at hs
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr (hne p hp))
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (sign_eq_zero_iff.mp hs.symm)

variable [IsRealClosed R]

/-- Sturm–Tarski on `(a, ∞)`, using right-hand variations at any finite endpoint. -/
theorem sum_sign_Ioi {p f : Polynomial R} {cs : List (Polynomial R)}
    (h : IsSignedRemainderSeq (p :: cs)) (hseed : IsTarskiSeed p f (cs.head?.getD 0))
    (a : R) :
    (signVariationsRight (p :: cs) a : ℤ) - signVariationsAtTop (p :: cs) =
      ∑ r ∈ p.roots.toFinset.filter (a < ·), (SignType.sign (f.eval r) : ℤ) := by
  first
  | classical
    obtain ⟨B, hB, hR⟩ := exists_atTop _ h.nonzero
    let b := max a B + 1
    have hab : a < b := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hBb : B < b := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hroots : ∀ r ∈ p.roots.toFinset, r < b := fun r hr =>
      (hR p (by simp) r (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr))).trans_lt hBb
    have hf : p.roots.toFinset.filter (fun r => a < r ∧ r < b) = p.roots.toFinset.filter (a < ·) := by
      apply Finset.filter_congr
      intro r hr
      simp [hroots r hr]
    have hne : ∀ q ∈ p :: cs, q.eval b ≠ 0 :=
      fun q hq hz => (hR q hq b hz).not_gt hBb
    have ht := sum_sign_Ioo h hseed hab
    rwa [signVariationsLeft_eq_signVariationsAt hne, hB b hBb, hf] at ht

/-- Sturm–Tarski on `(-∞, b)`, using left-hand variations at any finite endpoint. -/
theorem sum_sign_Iio {p f : Polynomial R} {cs : List (Polynomial R)}
    (h : IsSignedRemainderSeq (p :: cs)) (hseed : IsTarskiSeed p f (cs.head?.getD 0))
    (b : R) :
    (signVariationsAtBot (p :: cs) : ℤ) - signVariationsLeft (p :: cs) b =
      ∑ r ∈ p.roots.toFinset.filter (· < b), (SignType.sign (f.eval r) : ℤ) := by
  first
  | classical
    obtain ⟨B, hB, hR⟩ := exists_atBot _ h.nonzero
    let a := min b B - 1
    have hab : a < b := lt_of_lt_of_le (sub_one_lt _) (min_le_left _ _)
    have haB : a < B := lt_of_lt_of_le (sub_one_lt _) (min_le_right _ _)
    have hroots : ∀ r ∈ p.roots.toFinset, a < r := fun r hr =>
      haB.trans_le (hR p (by simp) r (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)))
    have hf : p.roots.toFinset.filter (fun r => a < r ∧ r < b) = p.roots.toFinset.filter (· < b) := by
      apply Finset.filter_congr
      intro r hr
      simp [hroots r hr]
    have hne : ∀ q ∈ p :: cs, q.eval a ≠ 0 :=
      fun q hq hz => (hR q hq a hz).not_gt haB
    have ht := sum_sign_Ioo h hseed hab
    rwa [signVariationsRight_eq_signVariationsAt hne, hB a haB, hf] at ht

/-- Sturm–Tarski on the whole real closed field. -/
theorem sum_sign_univ {p f : Polynomial R} {cs : List (Polynomial R)}
    (h : IsSignedRemainderSeq (p :: cs)) (hseed : IsTarskiSeed p f (cs.head?.getD 0)) :
    (signVariationsAtBot (p :: cs) : ℤ) - signVariationsAtTop (p :: cs) =
      ∑ r ∈ p.roots.toFinset, (SignType.sign (f.eval r) : ℤ) := by
  first
  | classical
    obtain ⟨B, hB, hR⟩ := exists_atBot _ h.nonzero
    let a := B - 1
    have haB : a < B := sub_one_lt _
    have hroots : ∀ r ∈ p.roots.toFinset, a < r := fun r hr =>
      haB.trans_le (hR p (by simp) r (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)))
    have hf : p.roots.toFinset.filter (a < ·) = p.roots.toFinset := Finset.filter_true_of_mem hroots
    have hne : ∀ q ∈ p :: cs, q.eval a ≠ 0 :=
      fun q hq hz => (hR q hq a hz).not_gt haB
    have ht := sum_sign_Ioi h hseed a
    rwa [signVariationsRight_eq_signVariationsAt hne, hB a haB, hf] at ht


/-- Sturm–Tarski for Mathlib's sequence on `(a, ∞)`, even when `a` is a root. -/
theorem sum_sign_sturmSeq_Ioi {p : R[X]} (hp : p ≠ 0) (f : R[X]) (a : R) :
    (signVariationsRight (sturmSeq p (f * p.derivative)) a : ℤ) -
        signVariationsAtTop (sturmSeq p (f * p.derivative)) =
      ∑ r ∈ p.roots.toFinset.filter (a < ·), (SignType.sign (f.eval r) : ℤ) := by
  first
  | classical
    have hsigned := IsSignedRemainderSeq.sturmSeq p (f * p.derivative)
    have hseed := (IsTarskiSeed.mul_derivative p f).sturmSeq
    rw [sturmSeq_cons hp] at hsigned hseed ⊢
    exact sum_sign_Ioi hsigned hseed a

/-- Sturm–Tarski for Mathlib's sequence on `(-∞, b)`, even when `b` is a root. -/
theorem sum_sign_sturmSeq_Iio {p : R[X]} (hp : p ≠ 0) (f : R[X]) (b : R) :
    (signVariationsAtBot (sturmSeq p (f * p.derivative)) : ℤ) -
        signVariationsLeft (sturmSeq p (f * p.derivative)) b =
      ∑ r ∈ p.roots.toFinset.filter (· < b), (SignType.sign (f.eval r) : ℤ) := by
  first
  | classical
    have hsigned := IsSignedRemainderSeq.sturmSeq p (f * p.derivative)
    have hseed := (IsTarskiSeed.mul_derivative p f).sturmSeq
    rw [sturmSeq_cons hp] at hsigned hseed ⊢
    exact sum_sign_Iio hsigned hseed b

/-- Sturm–Tarski for Mathlib's signed remainder sequence on the whole real closed field. -/
theorem sum_sign_sturmSeq_univ (p f : R[X]) :
    (signVariationsAtBot (sturmSeq p (f * p.derivative)) : ℤ) -
        signVariationsAtTop (sturmSeq p (f * p.derivative)) =
      ∑ r ∈ p.roots.toFinset, (SignType.sign (f.eval r) : ℤ) := by
  first
  | classical
    by_cases hp : p = 0
    · simp [hp]
    have hsigned := IsSignedRemainderSeq.sturmSeq p (f * p.derivative)
    have hseed := (IsTarskiSeed.mul_derivative p f).sturmSeq
    rw [sturmSeq_cons hp] at hsigned hseed ⊢
    exact sum_sign_univ hsigned hseed

/-- Sturm counting of distinct roots in `(a, ∞)`, with no restriction on the endpoint. -/
theorem card_roots_toFinset_Ioi {p : R[X]} (hp : p ≠ 0) (a : R) :
    (signVariationsRight (sturmSeq p p.derivative) a : ℤ) -
        signVariationsAtTop (sturmSeq p p.derivative) =
      (p.roots.toFinset.filter (a < ·)).card := by
  first
  | classical
    simpa using sum_sign_sturmSeq_Ioi hp 1 a

/-- Sturm counting of distinct roots in `(-∞, b)`, with no restriction on the endpoint. -/
theorem card_roots_toFinset_Iio {p : R[X]} (hp : p ≠ 0) (b : R) :
    (signVariationsAtBot (sturmSeq p p.derivative) : ℤ) -
        signVariationsLeft (sturmSeq p p.derivative) b =
      (p.roots.toFinset.filter (· < b)).card := by
  first
  | classical
    simpa using sum_sign_sturmSeq_Iio hp 1 b

/-- Classical Sturm counting of all distinct roots of a nonzero polynomial. For `p = 0` both
sides are zero: `sturmSeq 0 _ = []` and `Polynomial.roots 0 = 0` by convention. -/
theorem card_roots_toFinset_univ (p : R[X]) :
    (signVariationsAtBot (sturmSeq p p.derivative) : ℤ) -
        signVariationsAtTop (sturmSeq p p.derivative) =
      p.roots.toFinset.card := by
  first
  | simpa using sum_sign_sturmSeq_univ p 1

end TauCeti.Sturm
end -- closes the original EOF section from source line 22
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/Infinity.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/Variation.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Variations of a Sturm sequence at a point

The variation of a signed Euclidean remainder sequence is the number used in
Sturm's root-counting formula. Mathlib's `Polynomial.sturmSeq` supplies the
sequence and `TauCeti.Sturm.signVariationsAt` counts its evaluated sign changes.
At a zero of the nonzero second polynomial where the first is nonzero, the first and third
values are opposite, so deleting the zero reveals exactly one sign change. This file
records that local calculation alongside the sequence recurrence. The existing
empty-list and singleton variation lemmas supply the zero cases. The calculation works over
any ordered field; it does not require real closedness.
Negating both inputs or multiplying them by a polynomial nonzero at the
evaluation point leaves the variation unchanged, while a common root makes it zero.
The evaluated variation uses the existing `TauCeti.Sturm.signVariationsAt` API
on `Polynomial.sturmSeq p q`.
-/

public section

namespace TauCeti.Sturm

open _root_.Polynomial

variable {K : Type*} [Field K] [LinearOrder K]

/-- Evaluation of the first entry gives the recursion for Sturm variations. -/
private theorem signVariationsAt_sturmSeq_cons {p : K[X]} (hp : p ≠ 0) (q : K[X]) (x : K) :
    signVariationsAt (sturmSeq p q) x =
      (p.eval x :: (sturmSeq q (-p % q)).map (fun r => r.eval x)).signVariations := by
  first
  | simp only [signVariationsAt_def, sturmSeq_cons hp, List.map_cons]

/-- A zero first value is deleted when counting Sturm variations. -/
theorem signVariationsAt_sturmSeq_eq_of_eval_eq_zero {p q : K[X]} {x : K}
    (hp : p.eval x = 0) :
    signVariationsAt (sturmSeq p q) x = signVariationsAt (sturmSeq q (-p % q)) x := by
  first
  | by_cases hp0 : p = 0
    · simp only [hp0, neg_zero, EuclideanDomain.zero_mod, sturmSeq_zero_left, sturmSeq_zero_right]
      split_ifs <;> simp only [signVariationsAt_nil, signVariationsAt_singleton]
    · rw [signVariationsAt_sturmSeq_cons hp0]
      simp only [hp, List.signVariations_zero_cons, signVariationsAt_def]

/-- When the first two evaluations are nonzero, a Sturm variation step adds
one exactly when their signs differ. -/
theorem signVariationsAt_sturmSeq_eq_add_of_eval_ne_zero {p q : K[X]} {x : K}
    (hp : p.eval x ≠ 0) (hq : q.eval x ≠ 0) :
    signVariationsAt (sturmSeq p q) x = signVariationsAt (sturmSeq q (-p % q)) x +
      (if SignType.sign (p.eval x) = SignType.sign (q.eval x) then 0 else 1) := by
  first
  | have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    rw [signVariationsAt_sturmSeq_cons hp0, signVariationsAt_sturmSeq_cons hq0, sturmSeq_cons hq0,
      List.map_cons, List.signVariations_cons_cons_of_ne_zero _ hp hq]

/-- At a zero of the nonzero second polynomial that is not a zero of the first,
the first Sturm variation step contributes exactly one sign change. -/
theorem signVariationsAt_sturmSeq_eq_add_one_of_eval_ne_zero_of_eval_eq_zero
    [AddLeftStrictMono K] {p q : K[X]} {x : K}
    (hp : p.eval x ≠ 0) (hq0 : q ≠ 0) (hq : q.eval x = 0) :
    signVariationsAt (sturmSeq p q) x = signVariationsAt (sturmSeq q (-p % q)) x + 1 := by
  first
  | have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    rw [signVariationsAt_sturmSeq_cons hp0, signVariationsAt_sturmSeq_cons hq0,
      sturmSeq_cons hq0]
    have hr : (-p % q).eval x = -p.eval x := by
      rw [mod_def, ← eval_neg]
      exact eval₂_modByMonic_eq_self_of_root (by simp [hq])
    have hr0 : -p % q ≠ 0 := by
      intro hz
      apply neg_ne_zero.mpr hp
      rw [← hr, hz, eval_zero]
    rw [sturmSeq_cons hr0]
    simp only [List.map_cons, hq, hr]
    rw [List.signVariations_cons_zero_cons, List.signVariations_zero_cons,
      List.signVariations_cons_cons_of_ne_zero _ hp (neg_ne_zero.mpr hp)]
    have hs : SignType.sign (p.eval x) ≠ SignType.sign (-p.eval x) := by
      rw [Left.sign_neg]
      exact mt SignType.self_eq_neg_iff.mp (sign_ne_zero.mpr hp)
    simp only [hs, ite_false]

/-- Multiplying both inputs by a common polynomial does not alter their
Sturm variation away from its roots. -/
@[simp] theorem signVariationsAt_sturmSeq_mul_left [IsStrictOrderedRing K]
    {r : K[X]} (p q : K[X]) {x : K}
    (hrx : r.eval x ≠ 0) :
    signVariationsAt (sturmSeq (r * p) (r * q)) x = signVariationsAt (sturmSeq p q) x := by
  first
  | have hr : r ≠ 0 := by rintro rfl; simp at hrx
    rw [sturmSeq_mul_left hr]
    exact signVariationsAt_map_mul (sturmSeq p q) hrx

/-- Negating both inputs preserves their Sturm variation. -/
@[simp] theorem signVariationsAt_sturmSeq_neg_neg [AddLeftStrictMono K]
    (p q : K[X]) (x : K) :
    signVariationsAt (sturmSeq (-p) (-q)) x = signVariationsAt (sturmSeq p q) x := by
  first
  | have hseq := sturmSeq_mul_left (r := -(1 : K[X])) (by simp) p q
    simp only [neg_one_mul] at hseq
    rw [hseq, signVariationsAt_map_neg]

/-- A common root of the two input polynomials annihilates every entry of
their Sturm sequence, so its variation at that point is zero. -/
@[simp] theorem signVariationsAt_sturmSeq_eq_zero_of_eval_eq_zero_of_eval_eq_zero
    {p q : K[X]} {x : K}
    (hp : p.eval x = 0) (hq : q.eval x = 0) : signVariationsAt (sturmSeq p q) x = 0 := by
  first
  | have hpd : X - C x ∣ p := dvd_iff_isRoot.mpr hp
    have hqd : X - C x ∣ q := dvd_iff_isRoot.mpr hq
    have hz (s : K[X]) (hs : s ∈ sturmSeq p q) : s.eval x = 0 :=
      (dvd_iff_isRoot.mp (dvd_of_mem_sturmSeq hpd hqd hs))
    rw [← signVariationsAt_filter_eval_ne_zero, List.filter_eq_nil_iff.mpr, signVariationsAt_nil]
    simpa using hz

end TauCeti.Sturm
end -- closes the original EOF section from source line 28
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/Variation.lean -/

/- BEGIN SOURCE: TauCeti/Data/SignType/Parity.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Sign changes twisted by powers of `-1`

Sturm-type counts compare the signs of consecutive entries at `+∞` and at `-∞`. At `-∞` a
leading sign `s` of a degree-`m` polynomial becomes `s * (-1) ^ m`. For nonzero signs `s` and
`t`, the sign-change indicator of the twisted pair minus that of the original pair is `s * t`
when `m + n` is odd and `0` otherwise.

## Main results

* `SignType.ite_mul_neg_one_pow_sub_ite`: the difference of the two sign-change indicators.
-/

public section

namespace TauCeti

/-- Comparing the nonzero signs `s * (-1) ^ m` and `t * (-1) ^ n` instead of `s` and `t`
changes the sign-change indicator by `s * t` exactly when `m + n` is odd. -/
theorem _root_.SignType.ite_mul_neg_one_pow_sub_ite (m n : ℕ) {s t : SignType} (hs : s ≠ 0)
    (ht : t ≠ 0) :
    ((if s * (-1) ^ m = t * (-1) ^ n then 0 else 1 : ℕ) : ℤ) -
        ((if s = t then 0 else 1 : ℕ) : ℤ) =
      if Odd (m + n) then (s : ℤ) * t else 0 := by
  first
  | rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn <;>
      simp only [hm.neg_one_pow, hn.neg_one_pow, Nat.odd_add, hm, hn, mul_one, mul_neg] <;>
      cases s <;> cases t <;> simp_all [Nat.not_odd_iff_even.mpr, Nat.not_even_iff_odd.mpr]

end TauCeti
end -- closes the original EOF section from source line 24
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/SignType/Parity.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Sturm/CauchyIndex/Sequence.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-! # Computing Cauchy indices by Sturm sequences

The Cauchy index of an arbitrary quotient `q / p` is the difference of the
sign variations of `Polynomial.sturmSeq p q` at the two endpoints. On the
whole line these variations depend only on leading coefficients and degree
parities. The numerator need not be a multiple of the derivative of the
denominator, and common factors and multiple roots are allowed.

Write `V(a⁻)` and `V(a⁺)` for the left-hand and right-hand variations of the
Sturm sequence at `a`, and `V(-∞)`, `V(+∞)` for its variations at infinity.
The jump of `q / p` at `a` is the local contribution `V(a⁻) - V(a⁺)`
(`Polynomial.cauchyJump_eq_sub_signVariations`). So every interval is handled
by one rule, whether or not its endpoints are roots of `p` or `q`: an included
endpoint contributes the variations just outside the interval, and an excluded
endpoint the variations just inside it. For instance the index on `(a, b)` is
`V(a⁺) - V(b⁻)`, on `[a, b]` it is `V(a⁻) - V(b⁺)`, and on `(a, ∞)` it is
`V(a⁺) - V(+∞)`.

This connects signed Euclidean remainder sequences to Cauchy indices, so
coefficient formulas for the sequences can compute indices and Tarski queries.
In particular, one Euclidean step changes the whole-line index of `q / p` only
by the contribution of the leading coefficients of `p` and `q`
(`Polynomial.cauchyIndex_univ_eq_add_cauchyIndex_neg_mod`), and the Tarski query
`TaQ(q, p)` is the drop in variations at infinity of the Sturm sequence of `p` and
`p' * q` (`Polynomial.tarskiQuery_eq_signVariationsAtBot_sub_signVariationsAtTop`).

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, §2.2.2 (the Cauchy index and signed remainder sequences).
The sequence used here is Mathlib's `Polynomial.sturmSeq`, by Tomaz Mascarenhas,
Pedro Saccomani, and Sarah Pereira.
-/

public section

namespace TauCeti

open _root_.Polynomial Set SignType Sturm

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- The Cauchy index of `q / p` between endpoints where every entry of its
Sturm sequence is nonzero is the drop in evaluated sign variations. -/
private theorem cauchyIndex_Ioo_aux (p q : R[X]) {a b : R} (hab : a < b)
    (ha : ∀ r ∈ sturmSeq p q, r.eval a ≠ 0)
    (hb : ∀ r ∈ sturmSeq p q, r.eval b ≠ 0) :
    cauchyIndex p q (Ioo a b) =
      (signVariationsAt (sturmSeq p q) a : ℤ) - signVariationsAt (sturmSeq p q) b := by
  first
  | classical
    induction p, q using sturmSeq.induct with
    | case1 q => simp
    | case2 p q hp ih =>
      by_cases hq : q = 0
      · simp [hq, hp]
      have hat : ∀ r ∈ sturmSeq q (-p % q), r.eval a ≠ 0 := by
        intro r hr
        exact ha r (by rw [sturmSeq_cons hp]; simp [hr])
      have hbt : ∀ r ∈ sturmSeq q (-p % q), r.eval b ≠ 0 := by
        intro r hr
        exact hb r (by rw [sturmSeq_cons hp]; simp [hr])
      have hpa := ha p (mem_sturmSeq_self hp)
      have hpb := hb p (mem_sturmSeq_self hp)
      have hqa := hat q (mem_sturmSeq_self hq)
      have hqb := hbt q (mem_sturmSeq_self hq)
      have hrec := two_mul_cauchyIndex_Ioo p q hab
      rw [derivSignLeft_eq_sign_eval _ (by simpa using mul_ne_zero hpb hqb),
        derivSignRight_eq_sign_eval _ (by simpa using mul_ne_zero hpa hqa)] at hrec
      have ht := ih hat hbt
      rw [neg_mod, cauchyIndex_neg_right] at ht
      rw [signVariationsAt_sturmSeq_eq_add_of_eval_ne_zero hpa hqa,
        signVariationsAt_sturmSeq_eq_add_of_eval_ne_zero hpb hqb]
      have hs :
          2 * ((if sign (p.eval a) = sign (q.eval a) then 0 else 1 : ℤ) -
            (if sign (p.eval b) = sign (q.eval b) then 0 else 1 : ℤ)) =
          (sign ((p * q).eval b) : ℤ) - sign ((p * q).eval a) := by
        simp only [eval_mul, sign_mul, SignType.coe_mul]
        have step (s t : SignType) (hs : s ≠ 0) (ht : t ≠ 0) :
            2 * (if s = t then 0 else 1 : ℤ) = 1 - (s : ℤ) * t := by
          cases s <;> cases t <;> simp_all
        rw [mul_sub, step _ _ (sign_ne_zero.mpr hpa) (sign_ne_zero.mpr hqa),
          step _ _ (sign_ne_zero.mpr hpb) (sign_ne_zero.mpr hqb)]
        ring
      simp only [neg_mod]
      push_cast
      linarith only [hrec, ht, hs]

/-- On an arbitrary open interval, the Cauchy index is the right-hand variation
at the left endpoint minus the left-hand variation at the right endpoint.
Either endpoint may be a pole or a common root. -/
theorem _root_.Polynomial.cauchyIndex_eq_sub_signVariations_Ioo (p q : R[X]) {a b : R}
    (hab : a < b) :
    cauchyIndex p q (Ioo a b) =
      (signVariationsRight (sturmSeq p q) a : ℤ) - signVariationsLeft (sturmSeq p q) b := by
  first
  | classical
    by_cases hp : p = 0
    · simp [hp]
    let cs := sturmSeq p q
    have hnonzero : ∀ r ∈ cs, r ≠ 0 := fun _ hr => ne_zero_of_mem_sturmSeq hr
    obtain ⟨u, hau, hu⟩ := cs.exists_signs_right a
    obtain ⟨l, hlb, hl⟩ := cs.exists_signs_left b
    obtain ⟨a', haa', ha'⟩ := exists_between (lt_min hau hab)
    obtain ⟨b', hb', hb'b⟩ := exists_between (max_lt hlb (ha'.trans_le (min_le_right _ _)))
    have ha'u : a' ∈ Ioo a u := ⟨haa', ha'.trans_le (min_le_left _ _)⟩
    have hb'l : b' ∈ Ioo l b := ⟨(le_max_left _ _).trans_lt hb', hb'b⟩
    have hpu (x : R) (hx : x ∈ Ioo a u) : p.eval x ≠ 0 :=
      eval_ne_zero_of_sign_eq_derivSignRight hp (hu p (mem_sturmSeq_self hp) x hx)
    have hpl (x : R) (hx : x ∈ Ioo l b) : p.eval x ≠ 0 :=
      eval_ne_zero_of_sign_eq_derivSignLeft hp (hl p (mem_sturmSeq_self hp) x hx)
    have hindex : cauchyIndex p q (Ioo a b) = cauchyIndex p q (Ioo a' b') := by
      rw [cauchyIndex_eq_sum, cauchyIndex_eq_sum]
      symm
      apply Finset.sum_subset
      · intro r hr
        simp only [Finset.mem_filter, mem_Ioo] at hr ⊢
        exact ⟨hr.1, haa'.trans hr.2.1, hr.2.2.trans hb'b⟩
      · intro r hr hr'
        have hrab := (Finset.mem_filter.mp hr).2
        have hrout : ¬ (a' < r ∧ r < b') := by
          simpa only [Finset.mem_filter, (Finset.mem_filter.mp hr).1, mem_Ioo, true_and] using hr'
        apply cauchyJump_of_eval_ne_zero
        rcases le_or_gt r a' with hra' | ha'r
        · exact hpu r ⟨hrab.1, hra'.trans_lt ha'u.2⟩
        · exact hpl r ⟨hb'l.1.trans_le (not_lt.mp fun hrb' => hrout ⟨ha'r, hrb'⟩), hrab.2⟩
    rw [hindex, cauchyIndex_Ioo_aux p q ((le_max_right _ _).trans_lt hb')
      (fun r hr => eval_ne_zero_of_sign_eq_derivSignRight (hnonzero r hr) (hu r hr a' ha'u))
      (fun r hr => eval_ne_zero_of_sign_eq_derivSignLeft (hnonzero r hr) (hl r hr b' hb'l)),
      signVariationsAt_eq_right (fun r hr => hu r hr a' ha'u),
      signVariationsAt_eq_left (fun r hr => hl r hr b' hb'l)]

/-- **The jump as a local contribution.** The jump of `q / p` at `a` is the drop in the
one-sided variations of its Sturm sequence across `a`. This holds at every point, including
common roots of `p` and `q` and points that are not roots of `p`. -/
theorem _root_.Polynomial.cauchyJump_eq_sub_signVariations (p q : R[X]) (a : R) :
    cauchyJump p q a =
      (signVariationsLeft (sturmSeq p q) a : ℤ) - signVariationsRight (sturmSeq p q) a := by
  first
  | have h := cauchyIndex_Ioo_eq_add (p := p) (q := q) (sub_one_lt a) (lt_add_one a)
    rw [cauchyIndex_eq_sub_signVariations_Ioo _ _ ((sub_one_lt a).trans (lt_add_one a)),
      cauchyIndex_eq_sub_signVariations_Ioo _ _ (sub_one_lt a),
      cauchyIndex_eq_sub_signVariations_Ioo _ _ (lt_add_one a)] at h
    linarith only [h]

/-- On `(a, b]` the Cauchy index is the drop in right-hand variations from `a` to `b`. The
closed endpoint uses the variations on the far side of `b`. -/
theorem _root_.Polynomial.cauchyIndex_eq_sub_signVariations_Ioc (p q : R[X]) {a b : R}
    (hab : a ≤ b) :
    cauchyIndex p q (Ioc a b) =
      (signVariationsRight (sturmSeq p q) a : ℤ) - signVariationsRight (sturmSeq p q) b := by
  first
  | rcases hab.lt_or_eq with hab | rfl
    · rw [← Ioo_insert_right hab, cauchyIndex_insert _ _ (by simp),
        cauchyIndex_eq_sub_signVariations_Ioo _ _ hab, cauchyJump_eq_sub_signVariations]
      ring
    · simp

/-- On `[a, b]` the Cauchy index is the left-hand variations at `a` minus the right-hand
variations at `b`. For `a = b` this is the jump at `a`. -/
theorem _root_.Polynomial.cauchyIndex_eq_sub_signVariations_Icc (p q : R[X]) {a b : R}
    (hab : a ≤ b) :
    cauchyIndex p q (Icc a b) =
      (signVariationsLeft (sturmSeq p q) a : ℤ) - signVariationsRight (sturmSeq p q) b := by
  first
  | rw [← Ioc_insert_left hab, cauchyIndex_insert _ _ (by simp),
      cauchyIndex_eq_sub_signVariations_Ioc _ _ hab, cauchyJump_eq_sub_signVariations]
    ring

/-- On `[a, b)` the Cauchy index is the drop in left-hand variations from `a` to `b`. -/
theorem _root_.Polynomial.cauchyIndex_eq_sub_signVariations_Ico (p q : R[X]) {a b : R}
    (hab : a ≤ b) :
    cauchyIndex p q (Ico a b) =
      (signVariationsLeft (sturmSeq p q) a : ℤ) - signVariationsLeft (sturmSeq p q) b := by
  first
  | have h := cauchyIndex_eq_sub_signVariations_Icc p q hab
    rw [← Ico_insert_right hab, cauchyIndex_insert _ _ (by simp),
      cauchyJump_eq_sub_signVariations] at h
    linarith only [h]

/-- On `(a, ∞)` the Cauchy index is the right-hand variations at `a` minus the variations
at `+∞`. -/
theorem _root_.Polynomial.cauchyIndex_eq_sub_signVariations_Ioi (p q : R[X]) (a : R) :
    cauchyIndex p q (Ioi a) =
      (signVariationsRight (sturmSeq p q) a : ℤ) - signVariationsAtTop (sturmSeq p q) := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    obtain ⟨B, hB, hR⟩ := exists_atTop (sturmSeq p q) (fun _ hr => ne_zero_of_mem_sturmSeq hr)
    set b := max a B + 1
    have hab : a < b := (le_max_left _ _).trans_lt (lt_add_one _)
    have hBb : B < b := (le_max_right _ _).trans_lt (lt_add_one _)
    -- Every root of `p` lies below `b`, so only `(a, b)` contributes.
    have hindex : cauchyIndex p q (Ioi a) = cauchyIndex p q (Ioo a b) :=
      cauchyIndex_congr_of_isRoot q fun r hr =>
        ⟨fun h => ⟨h, (hR p (mem_sturmSeq_self hp) r hr).trans_lt hBb⟩, And.left⟩
    rw [hindex, cauchyIndex_eq_sub_signVariations_Ioo p q hab,
      signVariationsLeft_eq_signVariationsAt fun r hr hz => (hR r hr b hz).not_gt hBb, hB b hBb]

/-- On `[a, ∞)` the Cauchy index is the left-hand variations at `a` minus the variations
at `+∞`. -/
theorem _root_.Polynomial.cauchyIndex_eq_sub_signVariations_Ici (p q : R[X]) (a : R) :
    cauchyIndex p q (Ici a) =
      (signVariationsLeft (sturmSeq p q) a : ℤ) - signVariationsAtTop (sturmSeq p q) := by
  first
  | rw [← Ioi_insert, cauchyIndex_insert _ _ (by simp), cauchyIndex_eq_sub_signVariations_Ioi,
      cauchyJump_eq_sub_signVariations]
    ring

/-- On `(-∞, b)` the Cauchy index is the variations at `-∞` minus the left-hand variations
at `b`. -/
theorem _root_.Polynomial.cauchyIndex_eq_sub_signVariations_Iio (p q : R[X]) (b : R) :
    cauchyIndex p q (Iio b) =
      (signVariationsAtBot (sturmSeq p q) : ℤ) - signVariationsLeft (sturmSeq p q) b := by
  first
  | by_cases hp : p = 0
    · simp [hp]
    obtain ⟨A, hA, hR⟩ := exists_atBot (sturmSeq p q) (fun _ hr => ne_zero_of_mem_sturmSeq hr)
    set a := min A b - 1
    have hab : a < b := (sub_one_lt _).trans_le (min_le_right _ _)
    have haA : a < A := (sub_one_lt _).trans_le (min_le_left _ _)
    -- Every root of `p` lies above `a`, so only `(a, b)` contributes.
    have hindex : cauchyIndex p q (Iio b) = cauchyIndex p q (Ioo a b) :=
      cauchyIndex_congr_of_isRoot q fun r hr =>
        ⟨fun h => ⟨haA.trans_le (hR p (mem_sturmSeq_self hp) r hr), h⟩, And.right⟩
    rw [hindex, cauchyIndex_eq_sub_signVariations_Ioo p q hab,
      signVariationsRight_eq_signVariationsAt fun r hr hz => (hR r hr a hz).not_gt haA, hA a haA]

/-- On `(-∞, b]` the Cauchy index is the variations at `-∞` minus the right-hand variations
at `b`. -/
theorem _root_.Polynomial.cauchyIndex_eq_sub_signVariations_Iic (p q : R[X]) (b : R) :
    cauchyIndex p q (Iic b) =
      (signVariationsAtBot (sturmSeq p q) : ℤ) - signVariationsRight (sturmSeq p q) b := by
  first
  | rw [← Iio_insert, cauchyIndex_insert _ _ (by simp), cauchyIndex_eq_sub_signVariations_Iio,
      cauchyJump_eq_sub_signVariations]
    ring

/-- The Cauchy index of `q / p` on the whole ordered real closed field is
computed by the degree-parity and leading-coefficient variations of its Sturm
sequence. No squarefreeness or coprimality assumption is needed. For a zero
denominator both sides are zero by convention. -/
theorem _root_.Polynomial.cauchyIndex_eq_sub_signVariations_univ (p q : R[X]) :
    cauchyIndex p q univ =
      (signVariationsAtBot (sturmSeq p q) : ℤ) - signVariationsAtTop (sturmSeq p q) := by
  first
  | rw [← Iic_union_Ioi (a := (0 : R)), cauchyIndex_union _ _ (Iic_disjoint_Ioi le_rfl),
      cauchyIndex_eq_sub_signVariations_Iic, cauchyIndex_eq_sub_signVariations_Ioi]
    ring

/-- **Sturm–Tarski on the whole line.** The Tarski query of `q` at the distinct roots of `p` is
the drop in sign variations from `-∞` to `+∞` of the Sturm sequence of `p` and `p' * q`. No
squarefreeness assumption is needed. For `p = 0` both sides are zero. -/
theorem _root_.Polynomial.tarskiQuery_eq_signVariationsAtBot_sub_signVariationsAtTop
    (p q : R[X]) :
    tarskiQuery p q =
      (signVariationsAtBot (sturmSeq p (derivative p * q)) : ℤ) -
        signVariationsAtTop (sturmSeq p (derivative p * q)) := by
  first
  | rw [← cauchyIndex_derivative_mul_univ, cauchyIndex_eq_sub_signVariations_univ]

/-- The Euclidean recurrence for the whole-line Cauchy index. Passing from `q / p` to
`-(p % q) / q` changes the index by `sign p.leadingCoeff * sign q.leadingCoeff` when the degrees
of `p` and `q` have opposite parities, and leaves it unchanged otherwise. -/
theorem _root_.Polynomial.cauchyIndex_univ_eq_add_cauchyIndex_neg_mod {p q : R[X]} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    cauchyIndex p q univ =
      (if Odd (p.natDegree + q.natDegree) then
        (sign p.leadingCoeff : ℤ) * sign q.leadingCoeff else 0) +
        cauchyIndex q (-(p % q)) univ := by
  first
  | classical
    have hp' : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    have hq' : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
    rw [cauchyIndex_eq_sub_signVariations_univ, cauchyIndex_eq_sub_signVariations_univ,
      sturmSeq_cons hp, neg_mod, sturmSeq_cons hq]
    simp only [signVariationsAtTop_def, signVariationsAtBot_def, List.map_cons]
    rw [List.signVariations_cons_cons_of_ne_zero _ (by simpa using hp') (by simpa using hq'),
      List.signVariations_cons_cons_of_ne_zero _ hp' hq']
    simp only [sign_mul, sign_pow, Left.sign_neg, sign_one]
    rw [← SignType.ite_mul_neg_one_pow_sub_ite _ _ (sign_ne_zero.mpr hp') (sign_ne_zero.mpr hq')]
    push_cast
    ring

end TauCeti
end -- closes the original EOF section from source line 48
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Sturm/CauchyIndex/Sequence.lean -/

/- BEGIN SOURCE: TauCeti/LinearAlgebra/Matrix/Congruence.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Traces and determinant pencils under rectangular congruence

For a rectangular matrix `M`, congruence `A ↦ M * A * Mᵀ` can be moved across a trace pairing
or a determinant pencil `det (1 + c • (B * _))` by congruating the test matrix `B` with the
transpose instead. These identities transport Wishart trace transforms along congruence. The file
also records the scalar regrouping that produces a congruence in the first place: expanding the
two weights of a doubly indexed family along the rows of `M` replaces the weight matrix by its
congruate. The basis substitution `r ↦ r + a + b` has determinant one when `r` differs
from `a` and `b`; its action on a bilinear form is computed entrywise below.

## Main results

* `Matrix.trace_mul_congruence` — `trace (B * (M * A * Mᵀ)) = trace ((Mᵀ * B * M) * A)`.
* `Matrix.sum_sum_smul_congruence` — expanding the weights of `∑ x y, A x y • T x y` along the
  rows of `M` congruates `A`.
* `Matrix.det_one_add_smul_transpose_mul_mul`,
  `Matrix.det_one_sub_smul_transpose_mul_mul` — the corresponding determinant pencil identities,
  instances of the Weinstein--Aronszajn identity `Matrix.det_one_add_mul_comm`.
* `Matrix.submatrix_one_mul_mul_submatrix_one` — congruence by a selection matrix is the
  corresponding submatrix.
* `Matrix.det_one_add_vecMulVec_single_add_single` and
  `Matrix.one_add_vecMulVec_single_add_single_mul_mul_transpose_apply` — the determinant and
  entries of congruence under the basis substitution `r ↦ r + a + b`.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, chapters 2–3.
-/

public section

namespace Matrix

/-- Moving a rectangular congruence across a trace pairing transposes the congruence matrix.
No symmetry hypotheses on `A` or `B` are needed. -/
theorem trace_mul_congruence {m n R : Type*} [Fintype m] [Fintype n]
    [NonUnitalCommSemiring R]
    (B : Matrix m m R) (M : Matrix m n R) (A : Matrix n n R) :
    (B * (M * A * Mᵀ)).trace = ((Mᵀ * B * M) * A).trace := by
  first
  | simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B * M * A) Mᵀ

/-- The Weinstein--Aronszajn identity in the form used by a rectangular congruence: the
determinant pencil can be computed either before or after applying the congruence. -/
theorem det_one_add_smul_transpose_mul_mul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] (c : R) (B : Matrix m m R)
    (M : Matrix m n R) (A : Matrix n n R) :
    det (1 + c • ((Mᵀ * B * M) * A)) = det (1 + c • (B * (M * A * Mᵀ))) := by
  first
  | calc
      det (1 + c • ((Mᵀ * B * M) * A)) = det (1 + Mᵀ * (c • (B * M * A))) := by
        simp only [Matrix.mul_assoc, Matrix.mul_smul]
      _ = det (1 + (c • (B * M * A)) * Mᵀ) :=
        Matrix.det_one_add_mul_comm Mᵀ (c • (B * M * A))
      _ = det (1 + c • (B * (M * A * Mᵀ))) := by
        simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- The subtractive form of `Matrix.det_one_add_smul_transpose_mul_mul`. This is the form of the
determinant pencil occurring in Wishart moment-generating functions. -/
theorem det_one_sub_smul_transpose_mul_mul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] (c : R) (B : Matrix m m R)
    (M : Matrix m n R) (A : Matrix n n R) :
    det (1 - c • ((Mᵀ * B * M) * A)) = det (1 - c • (B * (M * A * Mᵀ))) := by
  first
  | simpa only [sub_eq_add_neg, neg_smul] using
      det_one_add_smul_transpose_mul_mul (-c) B M A

/-- **Congruence by a selection matrix reads off a submatrix.** The matrix
`(1 : Matrix n n R).submatrix f id` keeps the rows named by `f` and its transpose
`(1 : Matrix n n R).submatrix id f` keeps the columns, so congruating with it keeps exactly the
rows and columns named by `f`. -/
@[simp]
theorem submatrix_one_mul_mul_submatrix_one {m n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (f : m → n) (A : Matrix n n R) :
    (1 : Matrix n n R).submatrix f id * A * (1 : Matrix n n R).submatrix id f =
      A.submatrix f f := by
  first
  | ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **Congruence from a double expansion of the weights.** Pushing a matrix `M` through both
indices of a doubly indexed family `T` in a module turns the weight matrix `A` into the congruate
`M * A * Mᵀ`. The family is arbitrary, so the regrouping serves both a bivector in a tensor square
and two slots of a larger tensor power, where those two slots cannot be split off as a tensor
square. -/
theorem sum_sum_smul_congruence {m n R P : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    [AddCommMonoid P] [Module R P] (M : Matrix m n R) (A : Matrix n n R) (T : m → m → P) :
    ∑ x : n, ∑ y : n, A x y • ∑ a : m, ∑ b : m, (M a x * M b y) • T a b =
      ∑ a : m, ∑ b : m, (M * A * Mᵀ) a b • T a b := by
  first
  | have hcoef : ∀ a b : m, ∑ x : n, ∑ y : n, A x y * (M a x * M b y) = (M * A * Mᵀ) a b := by
      intro a b
      rw [Matrix.mul_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.transpose_apply]
      ring
    calc ∑ x : n, ∑ y : n, A x y • ∑ a : m, ∑ b : m, (M a x * M b y) • T a b
        = ∑ x : n, ∑ y : n, ∑ a : m, ∑ b : m, (A x y * (M a x * M b y)) • T a b := by
          simp only [Finset.smul_sum, smul_smul]
      -- move the two outer sums past the two inner ones, one adjacent swap at a time
      _ = ∑ x : n, ∑ a : m, ∑ y : n, ∑ b : m, (A x y * (M a x * M b y)) • T a b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : m, ∑ x : n, ∑ y : n, ∑ b : m, (A x y * (M a x * M b y)) • T a b := Finset.sum_comm
      _ = ∑ a : m, ∑ x : n, ∑ b : m, ∑ y : n, (A x y * (M a x * M b y)) • T a b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : m, ∑ b : m, ∑ x : n, ∑ y : n, (A x y * (M a x * M b y)) • T a b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : m, ∑ b : m, (M * A * Mᵀ) a b • T a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [← Finset.sum_smul]
          rw [hcoef a b]

section BasisSubstitution

variable {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]

/-- Replacing the basis vector `r` by `r + a + b` is unimodular. -/
theorem det_one_add_vecMulVec_single_add_single {r a b : κ} (ha : r ≠ a) (hb : r ≠ b) :
    (1 + vecMulVec (Pi.single r (1 : R)) (Pi.single a 1 + Pi.single b 1)).det = 1 := by
  first
  | rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_single]
    simp [Ne.symm ha, Ne.symm hb]

/-- The entries of a bilinear form after replacing the basis vector `r` by `r + a + b`. -/
theorem one_add_vecMulVec_single_add_single_mul_mul_transpose_apply
    (M : Matrix κ κ R) (r a b x y : κ) :
    ((1 + vecMulVec (Pi.single r 1) (Pi.single a 1 + Pi.single b 1)) * M *
        (1 + vecMulVec (Pi.single r 1) (Pi.single a 1 + Pi.single b 1))ᵀ : Matrix κ κ R) x y =
      M x y + (if x = r then M a y + M b y else 0) + (if y = r then M x a + M x b else 0) +
        (if x = r ∧ y = r then M a a + M a b + M b a + M b b else 0) := by
  first
  | simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, transpose_add,
      transpose_one, transpose_vecMulVec, vecMulVec_mul, mul_vecMulVec, Matrix.add_apply,
      vecMulVec_apply, add_vecMul, mulVec_add, single_one_vecMul, mulVec_single_one,
      Pi.add_apply, Matrix.row, Matrix.col, Pi.single_apply, mul_one]
    split_ifs <;> simp_all
    ring

end BasisSubstitution

end Matrix
end -- closes the original EOF section from source line 42
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/LinearAlgebra/Matrix/Congruence.lean -/

/- BEGIN SOURCE: TauCeti/LinearAlgebra/Matrix/CornerMinor.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The corner minor of a doubly singular matrix

The *corner minor* of a square matrix `A` indexed by `Fin (n + 1)` is the determinant of the
submatrix obtained by deleting its last row and its last column, that is, the determinant of
`A.submatrix Fin.castSucc Fin.castSucc`. Unlike the determinant it is not a conjugation
invariant in general. It becomes one on a matrix that is annihilated on the right by a column
vector `u` and on the left by a row vector `w`, as soon as the conjugating matrix fixes `u` and
`w` as well and the last coordinates of `u` and `w` are units: this is
`Matrix.det_submatrix_castSucc_conj`.

The mechanism is that `u` and `w` give `A` a factorisation through the corner minor's own index
type `Fin n`: the identity with its last row replaced by `w` carries `A` into the image of the
inclusion `Fin n ↪ Fin (n + 1)`, and the identity with its last column replaced by `u` does the
same on the other side. A conjugation `A ↦ N * A * N⁻¹` by a matrix fixing `u` and `w` therefore
multiplies the corner minor by `N.det` on one side and by `N.det⁻¹` on the other.

The rectangular deletion and inclusion matrices and the row and column framing matrices are
recorded first under `[Zero R] [One R]`, followed by their interaction with matrix
multiplication under `[NonAssocSemiring R]`. The sparse Laplace expansions along the last row
and column, the description of the corner minor as an ordinary determinant after replacing the
last column by the last standard basis vector, and the conjugation invariance formula are
proved under `[CommRing R]`.

The intended source of such a matrix is `burau b - 1` for a braid `b`, where `u` is the all-ones
vector and `w` is the geometric vector `(1, t, …, t ^ n)`.

## Main results

* `Matrix.det_eq_mul_det_submatrix_castSucc_of_row` and
  `Matrix.det_eq_mul_det_submatrix_castSucc_of_col`: the determinant of a matrix whose last row,
  or whose last column, vanishes off the diagonal is the corner entry times the corner minor.
* `Matrix.det_eq_det_submatrix_castSucc_of_apply_last`: the determinant of a matrix whose last
  row is that of the identity is its corner minor.
* `Matrix.det_updateCol_last_single`: replacing the last column by the last standard basis vector
  turns the determinant into the corner minor.
* `Matrix.submatrix_mul_of_mulVec_single`: deleting the last row and column commutes with a
  product when the left factor fixes the last standard basis vector.
* `Matrix.det_updateCol_last_smul_col_sub_single_of_det_sub_one_eq_zero`: a determinant formula
  for replacing the last column of `M - 1` by a linear combination of the last columns of `M`
  and `1`.
* `Matrix.det_submatrix_castSucc_conj`: the corner minor of `N * A * N⁻¹` equals that of `A`,
  when `A` is annihilated by `u` on the right and by `w` on the left and `N` fixes both.
-/

public section

namespace Matrix

variable {n : ℕ} {R : Type*}

section ZeroOne

variable [Zero R] [One R]

/-! ### The two rectangular matrices that delete and restore the last coordinate -/

/-- The `n × (n + 1)` matrix that deletes the last coordinate. -/
private def projCastSucc (n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin n) (Fin (n + 1)) R :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).submatrix Fin.castSucc id

/-- The `(n + 1) × n` matrix that includes the first `n` coordinates. -/
private def inclCastSucc (n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (n + 1)) (Fin n) R :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).submatrix id Fin.castSucc

private theorem projCastSucc_apply (a : Fin n) (b : Fin (n + 1)) :
    projCastSucc n R a b = if a.castSucc = b then 1 else 0 := by
  first
  | rw [projCastSucc, Matrix.submatrix_apply, Matrix.one_apply]
    rfl

private theorem inclCastSucc_apply (a : Fin (n + 1)) (b : Fin n) :
    inclCastSucc n R a b = if a = b.castSucc then 1 else 0 := by
  first
  | rw [inclCastSucc, Matrix.submatrix_apply, Matrix.one_apply]
    rfl

/-! ### The two square matrices built from the annihilating vectors -/

/-- The identity with its last row replaced by `w`. -/
private def rowFrame (w : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).updateRow (Fin.last n) w

/-- The identity with its last column replaced by `u`. -/
private def colFrame (u : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).updateCol (Fin.last n) u

private theorem rowFrame_castSucc (w : Fin (n + 1) → R) (a : Fin n) (b : Fin (n + 1)) :
    rowFrame w a.castSucc b = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc b := by
  first
  | rw [rowFrame, Matrix.updateRow_ne (Fin.castSucc_lt_last a).ne]

private theorem colFrame_castSucc (u : Fin (n + 1) → R) (a : Fin (n + 1)) (b : Fin n) :
    colFrame u a b.castSucc = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a b.castSucc := by
  first
  | rw [colFrame, Matrix.updateCol_ne (Fin.castSucc_lt_last b).ne]

private theorem submatrix_rowFrame (w : Fin (n + 1) → R) :
    (rowFrame w).submatrix Fin.castSucc Fin.castSucc = 1 := by
  first
  | ext a b
    rw [Matrix.submatrix_apply, rowFrame_castSucc]
    simp [Matrix.one_apply]

private theorem submatrix_colFrame (u : Fin (n + 1) → R) :
    (colFrame u).submatrix Fin.castSucc Fin.castSucc = 1 := by
  first
  | ext a b
    rw [Matrix.submatrix_apply, colFrame_castSucc]
    simp [Matrix.one_apply]

end ZeroOne

section NonAssocSemiring

variable [NonAssocSemiring R]

/-- Deleting the last row and column of a product is the product of the deletions, provided the
left factor has the last standard basis vector as its last column. -/
theorem submatrix_mul_of_mulVec_single (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hX : X *ᵥ Pi.single (Fin.last n) 1 = Pi.single (Fin.last n) 1) :
    (X * Y).submatrix Fin.castSucc Fin.castSucc =
      X.submatrix Fin.castSucc Fin.castSucc * Y.submatrix Fin.castSucc Fin.castSucc := by
  first
  | have hcol : X.col (Fin.last n) = Pi.single (Fin.last n) 1 := by
      rw [← Matrix.mulVec_single_one]
      exact hX
    have hentry : ∀ i : Fin (n + 1),
        X i (Fin.last n) = (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) i :=
      fun i => congrFun hcol i
    ext u v
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hentry,
      Pi.single_eq_of_ne (Fin.castSucc_lt_last u).ne, zero_mul, add_zero]
    rfl

private theorem projCastSucc_mul {m : Type*} (A : Matrix (Fin (n + 1)) m R) :
    projCastSucc n R * A = A.submatrix Fin.castSucc id := by
  first
  | have h := Matrix.one_submatrix_mul Fin.castSucc (Equiv.refl (Fin (n + 1))) A
    simpa [projCastSucc] using h

private theorem mul_inclCastSucc {m : Type*} (A : Matrix m (Fin (n + 1)) R) :
    A * inclCastSucc n R = A.submatrix id Fin.castSucc := by
  first
  | have h := Matrix.mul_submatrix_one (Equiv.refl (Fin (n + 1))) Fin.castSucc A
    simpa [inclCastSucc] using h

private theorem projCastSucc_mul_mul_inclCastSucc (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    projCastSucc n R * A * inclCastSucc n R = A.submatrix Fin.castSucc Fin.castSucc := by
  first
  | simpa only [projCastSucc, inclCastSucc] using
      Matrix.submatrix_one_mul_mul_submatrix_one Fin.castSucc A

private theorem projCastSucc_mul_rowFrame (w : Fin (n + 1) → R) :
    projCastSucc n R * rowFrame w = projCastSucc n R := by
  first
  | rw [projCastSucc_mul]
    ext a b
    rw [Matrix.submatrix_apply, rowFrame_castSucc]
    rfl

private theorem colFrame_mul_inclCastSucc (u : Fin (n + 1) → R) :
    colFrame u * inclCastSucc n R = inclCastSucc n R := by
  first
  | rw [mul_inclCastSucc]
    ext a b
    rw [Matrix.submatrix_apply, colFrame_castSucc]
    rfl

private theorem rowFrame_mul (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {w : Fin (n + 1) → R}
    (hw : w ᵥ* A = 0) :
    rowFrame w * A = inclCastSucc n R * (projCastSucc n R * A) := by
  first
  | rw [projCastSucc_mul]
    ext i k
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · have h1 : (rowFrame w * A) (Fin.last n) k = (w ᵥ* A) k := by
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, rowFrame, Matrix.updateRow_self]
      have h2 : ∀ j : Fin n, inclCastSucc n R (Fin.last n) j = 0 := fun j => by
        rw [inclCastSucc_apply]
        simp [(Fin.castSucc_lt_last j).ne']
      rw [h1, hw, Pi.zero_apply, Matrix.mul_apply]
      simp [h2]
    · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      have h2 : ∀ j : Fin n, inclCastSucc n R i.castSucc j = if i = j then 1 else 0 := fun j => by
        rw [inclCastSucc_apply]
        simp [Fin.castSucc_inj]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [rowFrame_castSucc, h2, Matrix.one_apply, ite_mul, zero_mul, one_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.submatrix_apply, id]

private theorem mul_colFrame (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {u : Fin (n + 1) → R}
    (hu : A *ᵥ u = 0) :
    A * colFrame u = A * inclCastSucc n R * projCastSucc n R := by
  first
  | rw [mul_inclCastSucc]
    ext i k
    rcases eq_or_ne k (Fin.last n) with rfl | hk
    · have h1 : (A * colFrame u) i (Fin.last n) = (A *ᵥ u) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, colFrame, Matrix.updateCol_self]
      have h2 : ∀ j : Fin n, projCastSucc n R j (Fin.last n) = 0 := fun j => by
        rw [projCastSucc_apply]
        simp [(Fin.castSucc_lt_last j).ne]
      rw [h1, hu, Pi.zero_apply, Matrix.mul_apply]
      simp [h2]
    · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hk
      have h2 : ∀ j : Fin n, projCastSucc n R j k.castSucc = if j = k then 1 else 0 := fun j => by
        rw [projCastSucc_apply]
        simp [Fin.castSucc_inj]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [colFrame_castSucc, h2, Matrix.one_apply, mul_ite, mul_zero, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.submatrix_apply, id]

end NonAssocSemiring

variable [CommRing R]

/-- Laplace expansion along the last row of a matrix whose last row vanishes off the diagonal. -/
theorem det_eq_mul_det_submatrix_castSucc_of_row (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ j, j ≠ Fin.last n → A (Fin.last n) j = 0) :
    A.det = A (Fin.last n) (Fin.last n) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  first
  | rw [Matrix.det_succ_row A (Fin.last n),
      Finset.sum_eq_single (Fin.last n) (fun j _ hj => by rw [h j hj]; ring) (by simp)]
    rw [Fin.succAbove_last, Fin.val_last, Even.neg_one_pow ⟨n, rfl⟩, one_mul]

/-- Laplace expansion along the last column of a matrix whose last column vanishes off the
diagonal. -/
theorem det_eq_mul_det_submatrix_castSucc_of_col (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ i, i ≠ Fin.last n → A i (Fin.last n) = 0) :
    A.det = A (Fin.last n) (Fin.last n) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  first
  | rw [← Matrix.det_transpose A, det_eq_mul_det_submatrix_castSucc_of_row Aᵀ h,
      Matrix.transpose_apply, ← Matrix.transpose_submatrix, Matrix.det_transpose]

/-- The determinant of a matrix whose last row is that of the identity is its corner minor. -/
theorem det_eq_det_submatrix_castSucc_of_apply_last {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : A (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n)) :
    A.det = (A.submatrix Fin.castSucc Fin.castSucc).det := by
  first
  | rw [det_eq_mul_det_submatrix_castSucc_of_row A fun j hj ↦ by rw [h, one_apply_ne' hj], h,
      one_apply_eq, one_mul]

/-- Replacing the last column of a matrix by the last standard basis vector turns its determinant
into its corner minor. -/
theorem det_updateCol_last_single (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (A.updateCol (Fin.last n) (Pi.single (Fin.last n) 1)).det =
      (A.submatrix Fin.castSucc Fin.castSucc).det := by
  first
  | rw [det_eq_mul_det_submatrix_castSucc_of_col _ fun i hi => by
        rw [Matrix.updateCol_self, Pi.single_eq_of_ne hi],
      Matrix.updateCol_self, Pi.single_eq_same, one_mul]
    congr 1
    ext a b
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply,
      Matrix.updateCol_ne (Fin.castSucc_lt_last b).ne]

/-- The determinant of a matrix `M - 1` whose last column has been replaced by
`c • M.col (last) - e (last)`, in terms of the corner minor of `M - 1`. -/
theorem det_updateCol_last_smul_col_sub_single_of_det_sub_one_eq_zero
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hdet : (M - 1).det = 0) (c : R) :
    ((M - 1).updateCol (Fin.last n)
        (fun u => c * M u (Fin.last n) - (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) u)).det =
      (c - 1) * ((M - 1).submatrix Fin.castSucc Fin.castSucc).det := by
  first
  | have hfun : (fun u => c * M u (Fin.last n) - (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) u) =
        c • (fun u => (M - 1) u (Fin.last n)) +
          (c - 1) • (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) := by
      funext u
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply,
        Pi.single_apply]
      split_ifs <;> ring
    rw [hfun, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul,
      Matrix.updateCol_eq_self, hdet, Matrix.det_updateCol_last_single, mul_zero, zero_add]

private theorem det_rowFrame (w : Fin (n + 1) → R) : (rowFrame w).det = w (Fin.last n) := by
  first
  | rw [det_eq_mul_det_submatrix_castSucc_of_col _ ?_, submatrix_rowFrame, Matrix.det_one, mul_one,
      rowFrame, Matrix.updateRow_self]
    intro i hi
    rw [rowFrame, Matrix.updateRow_ne hi, Matrix.one_apply_ne hi]

private theorem det_colFrame (u : Fin (n + 1) → R) : (colFrame u).det = u (Fin.last n) := by
  first
  | rw [det_eq_mul_det_submatrix_castSucc_of_row _ ?_, submatrix_colFrame, Matrix.det_one, mul_one,
      colFrame, Matrix.updateCol_self]
    intro j hj
    rw [colFrame, Matrix.updateCol_ne hj, Matrix.one_apply_ne' hj]

/-! ### Conjugation invariance of the corner minor -/

private theorem det_projCastSucc_mul_mul (N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {w : Fin (n + 1) → R} (hwN : w ᵥ* N = w) (hw : IsUnit (w (Fin.last n))) :
    (projCastSucc n R * N * ((rowFrame w)⁻¹ * inclCastSucc n R)).det = N.det := by
  first
  | have hdet : IsUnit (rowFrame w).det := by rw [det_rowFrame]; exact hw
    have hmul : rowFrame w * (rowFrame w)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    have hlast : rowFrame w (Fin.last n) = w := Matrix.updateRow_self
    have hrow : (rowFrame w * N * (rowFrame w)⁻¹) (Fin.last n) =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) := by
      have h1 : (rowFrame w * N) (Fin.last n) = rowFrame w (Fin.last n) := by
        rw [Matrix.mul_apply_eq_vecMul, hlast, hwN]
      rw [Matrix.mul_apply_eq_vecMul, h1, ← Matrix.mul_apply_eq_vecMul, hmul]
    have hsub : (rowFrame w * N * (rowFrame w)⁻¹).submatrix Fin.castSucc Fin.castSucc =
        projCastSucc n R * N * ((rowFrame w)⁻¹ * inclCastSucc n R) := by
      rw [← projCastSucc_mul_mul_inclCastSucc]
      calc projCastSucc n R * (rowFrame w * N * (rowFrame w)⁻¹) * inclCastSucc n R
          = projCastSucc n R * rowFrame w * (N * ((rowFrame w)⁻¹ * inclCastSucc n R)) := by
            simp only [Matrix.mul_assoc]
        _ = projCastSucc n R * N * ((rowFrame w)⁻¹ * inclCastSucc n R) := by
            rw [projCastSucc_mul_rowFrame, Matrix.mul_assoc]
    have hone : (rowFrame w).det * ((rowFrame w)⁻¹).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    have hexp : (rowFrame w * N * (rowFrame w)⁻¹).det =
        (projCastSucc n R * N * ((rowFrame w)⁻¹ * inclCastSucc n R)).det := by
      rw [det_eq_mul_det_submatrix_castSucc_of_row _ fun j hj => by
        rw [congrFun hrow j, Matrix.one_apply_ne' hj], hsub, congrFun hrow (Fin.last n),
        Matrix.one_apply_eq, one_mul]
    rw [← hexp, Matrix.det_mul, Matrix.det_mul]
    linear_combination N.det * hone

private theorem det_mul_mul_inclCastSucc (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {u : Fin (n + 1) → R} (hMu : M *ᵥ u = u) (hu : IsUnit (u (Fin.last n))) :
    (projCastSucc n R * (colFrame u)⁻¹ * M * inclCastSucc n R).det = M.det := by
  first
  | have hdet : IsUnit (colFrame u).det := by rw [det_colFrame]; exact hu
    have hmul : (colFrame u)⁻¹ * colFrame u = 1 := Matrix.nonsing_inv_mul _ hdet
    have hUe : colFrame u *ᵥ Pi.single (Fin.last n) 1 = u := by
      rw [Matrix.mulVec_single_one]
      funext i
      rw [Matrix.col_apply, colFrame, Matrix.updateCol_self]
    have hUinv : (colFrame u)⁻¹ *ᵥ u = Pi.single (Fin.last n) 1 := by
      have h : (colFrame u)⁻¹ *ᵥ (colFrame u *ᵥ Pi.single (Fin.last n) 1) =
          Pi.single (Fin.last n) 1 := by
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      rwa [hUe] at h
    have key : ∀ i, ((colFrame u)⁻¹ * M * colFrame u) i (Fin.last n) =
        (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) i := by
      have hkey : ((colFrame u)⁻¹ * M * colFrame u) *ᵥ Pi.single (Fin.last n) 1 =
          Pi.single (Fin.last n) 1 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUe, hMu, hUinv]
      intro i
      have h := congrFun hkey i
      rwa [Matrix.mulVec_single_one, Matrix.col_apply] at h
    have hsub : ((colFrame u)⁻¹ * M * colFrame u).submatrix Fin.castSucc Fin.castSucc =
        projCastSucc n R * (colFrame u)⁻¹ * M * inclCastSucc n R := by
      rw [← projCastSucc_mul_mul_inclCastSucc]
      calc projCastSucc n R * ((colFrame u)⁻¹ * M * colFrame u) * inclCastSucc n R
          = projCastSucc n R * (colFrame u)⁻¹ * M * (colFrame u * inclCastSucc n R) := by
            simp only [Matrix.mul_assoc]
        _ = projCastSucc n R * (colFrame u)⁻¹ * M * inclCastSucc n R := by
            rw [colFrame_mul_inclCastSucc]
    have hone : ((colFrame u)⁻¹).det * (colFrame u).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    have hexp : ((colFrame u)⁻¹ * M * colFrame u).det =
        (projCastSucc n R * (colFrame u)⁻¹ * M * inclCastSucc n R).det := by
      rw [det_eq_mul_det_submatrix_castSucc_of_col _ fun i hi => by
        rw [key i, Pi.single_eq_of_ne hi], hsub, key (Fin.last n), Pi.single_eq_same, one_mul]
    rw [← hexp, Matrix.det_mul, Matrix.det_mul]
    linear_combination M.det * hone

/-- **The corner minor is a conjugation invariant on doubly singular matrices.** If a square
matrix `A` is annihilated on the right by a column vector `u` and on the left by a row vector `w`,
both of which have a unit in their last coordinate, then conjugating `A` by any invertible matrix
that fixes `u` and `w` leaves the determinant of `A.submatrix Fin.castSucc Fin.castSucc`
unchanged. -/
theorem det_submatrix_castSucc_conj (A N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {u w : Fin (n + 1) → R} (hAu : A *ᵥ u = 0) (hwA : w ᵥ* A = 0) (hNu : N *ᵥ u = u)
    (hwN : w ᵥ* N = w) (hN : IsUnit N.det) (hu : IsUnit (u (Fin.last n)))
    (hw : IsUnit (w (Fin.last n))) :
    ((N * A * N⁻¹).submatrix Fin.castSucc Fin.castSucc).det =
      (A.submatrix Fin.castSucc Fin.castSucc).det := by
  first
  | have hNinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv _ hN
    have hNinv' : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul _ hN
    have hNinvu : N⁻¹ *ᵥ u = u := by
      conv_lhs => rw [← hNu]
      rw [Matrix.mulVec_mulVec, hNinv', Matrix.one_mulVec]
    have hrowdet : IsUnit (rowFrame w).det := by rw [det_rowFrame]; exact hw
    have hcoldet : IsUnit (colFrame u).det := by rw [det_colFrame]; exact hu
    have hGinv : (rowFrame w)⁻¹ * rowFrame w = 1 := Matrix.nonsing_inv_mul _ hrowdet
    have hUinv : colFrame u * (colFrame u)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hcoldet
    -- the canonical factorisation of `A` through the corner index type
    have hA1 : (rowFrame w)⁻¹ * inclCastSucc n R * (projCastSucc n R * A) = A := by
      calc (rowFrame w)⁻¹ * inclCastSucc n R * (projCastSucc n R * A)
          = (rowFrame w)⁻¹ * (inclCastSucc n R * (projCastSucc n R * A)) := by
            rw [Matrix.mul_assoc]
        _ = A := by rw [← rowFrame_mul A hwA, ← Matrix.mul_assoc, hGinv, Matrix.one_mul]
    have hA2 : A * inclCastSucc n R * (projCastSucc n R * (colFrame u)⁻¹) = A := by
      calc A * inclCastSucc n R * (projCastSucc n R * (colFrame u)⁻¹)
          = A * inclCastSucc n R * projCastSucc n R * (colFrame u)⁻¹ :=
            (Matrix.mul_assoc _ _ _).symm
        _ = A := by rw [← mul_colFrame A hAu, Matrix.mul_assoc, hUinv, Matrix.mul_one]
    have hPA : projCastSucc n R * A =
        A.submatrix Fin.castSucc Fin.castSucc * (projCastSucc n R * (colFrame u)⁻¹) := by
      calc projCastSucc n R * A
          = projCastSucc n R * (A * inclCastSucc n R * (projCastSucc n R * (colFrame u)⁻¹)) := by
            rw [hA2]
        _ = projCastSucc n R * A * inclCastSucc n R * (projCastSucc n R * (colFrame u)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [projCastSucc_mul_mul_inclCastSucc]
    have main : (N * A * N⁻¹).submatrix Fin.castSucc Fin.castSucc =
        projCastSucc n R * N * ((rowFrame w)⁻¹ * inclCastSucc n R) *
          (A.submatrix Fin.castSucc Fin.castSucc) *
          (projCastSucc n R * (colFrame u)⁻¹ * N⁻¹ * inclCastSucc n R) := by
      rw [← projCastSucc_mul_mul_inclCastSucc]
      conv_lhs => rw [← hA1]
      rw [hPA]
      simp only [Matrix.mul_assoc]
    rw [main, Matrix.det_mul, Matrix.det_mul,
      det_projCastSucc_mul_mul N hwN hw, det_mul_mul_inclCastSucc N⁻¹ hNinvu hu]
    have hone : N.det * (N⁻¹).det = 1 := by rw [← Matrix.det_mul, hNinv, Matrix.det_one]
    linear_combination (A.submatrix Fin.castSucc Fin.castSucc).det * hone

end Matrix
end -- closes the original EOF section from source line 57
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/LinearAlgebra/Matrix/CornerMinor.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/DegreeDrop/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Degree drops in subresultant coefficient minors

Fixed-bound principal subresultants need not equal the principal subresultants computed at
smaller actual degrees. Lowering the right bound contributes a power of the coefficient at
the left bound; lowering the left bound also contributes a block-order sign. The coefficient-minor
identities specialize to principal coefficients, including their terminal cases. These identities
explain how specialization interacts with degree drops, without assuming nonvanishing of
specialized leading coefficients.

## References

S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
Chapter 4 (specialization of subresultants).
-/

public section

namespace TauCeti

open _root_.Polynomial

variable {R : Type*}

private theorem lastRow_of_degree_drop [Semiring R] {p q : R[X]} {m n j k : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (hjm : j < m) (hjn : j ≤ n)
    (i l : Fin ((m - j) + (n + 1 - j))) (hi : i.val = (m - j) + (n - j)) :
    subresultantCoeffMatrix p q m (n + 1) j k i l =
      if l.val = (m - j) + (n - j) then p.coeff m else 0 := by
  first
  | have hi0 : i.val ≠ 0 := by omega
    rw [subresultantCoeffMatrix_apply_eq_coeff hm (hn.trans (Nat.le_succ n))]
    simp only [hi0, ↓reduceIte]
    induction l using Fin.addCases with
    | left l =>
      have hdeg : q.natDegree < i.val + j - l.val := by omega
      have hle : l.val ≤ i.val + j := by omega
      have hne : l.val ≠ (m - j) + (n - j) := by omega
      simp [coeff_X_pow_mul', hle, coeff_eq_zero_of_natDegree_lt hdeg, hne]
    | right l =>
      by_cases h : (m - j) + l.val = (m - j) + (n - j)
      · have hcoeff : i.val + j - l.val = m := by omega
        have hle : l.val ≤ i.val + j := by omega
        simp [coeff_X_pow_mul', h, hcoeff, hle]
      · have hdeg : p.natDegree < i.val + j - l.val := by omega
        have hle : l.val ≤ i.val + j := by omega
        have hne : l.val ≠ n - j := by omega
        simp [coeff_X_pow_mul', hle, hne, coeff_eq_zero_of_natDegree_lt hdeg]

variable [CommRing R]

/-- Lowering an oversized right bound by one scales every coefficient minor by the coefficient
at the left bound. The smaller right terminal index is included, but `j < m` is essential. -/
theorem _root_.Polynomial.subresultantCoeff_succ_right {p q : R[X]} {m n j : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (hjm : j < m) (hjn : j ≤ n)
    (k : ℕ) :
    subresultantCoeff p q m (n + 1) j k =
      p.coeff m * subresultantCoeff p q m n j k := by
  first
  | classical
    let d := (m - j) + (n - j)
    have hd : (m - j) + (n + 1 - j) = d + 1 := by dsimp [d]; omega
    let e := finCongr hd
    let M := (subresultantCoeffMatrix p q m (n + 1) j k).reindex e e
    have hlast (l : Fin (d + 1)) :
        M (Fin.last d) l = if l = Fin.last d then p.coeff m else 0 := by
      simpa only [M, Matrix.reindex_apply, Matrix.submatrix_apply, e, finCongr_apply,
        finCongr_symm, Fin.val_cast, Fin.val_last, Fin.ext_iff] using
        lastRow_of_degree_drop hm hn hjm hjn (e.symm (Fin.last d)) (e.symm l) rfl
    -- Removing the last row and column preserves the replaced first row.
    have hminor : M.submatrix Fin.castSucc Fin.castSucc =
        subresultantCoeffMatrix p q m n j k := by
      ext i l
      simp only [Matrix.submatrix_apply, M, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [subresultantCoeffMatrix_apply_eq_coeff hm (hn.trans (Nat.le_succ n)),
        subresultantCoeffMatrix_apply_eq_coeff hm hn]
      induction l using Fin.addCases with
      | left l =>
        have hl : e.symm (Fin.castSucc (Fin.castAdd (n - j) l)) =
            Fin.castAdd (n + 1 - j) l := by ext; rfl
        rw [hl]
        simp [e]
      | right l =>
        have hle : n - j ≤ n + 1 - j := by omega
        have hl : e.symm (Fin.castSucc (Fin.natAdd (m - j) l)) =
            Fin.natAdd (m - j) (Fin.castLE hle l) := by ext; rfl
        rw [hl]
        simp [e]
    have hdet : subresultantCoeff p q m (n + 1) j k = M.det := by
      simp only [M, Matrix.det_reindex_self, subresultantCoeff_def]
    rw [hdet, Matrix.det_eq_mul_det_submatrix_castSucc_of_row M (by
      intro l hl
      simp [hlast, hl]), hlast, hminor]
    simp [subresultantCoeff_def]

/-- Lowering an oversized right bound scales every coefficient minor by the corresponding
power of the coefficient at the left bound, including the smaller right terminal index. -/
theorem _root_.Polynomial.subresultantCoeff_eq_coeff_pow_mul_of_right_degree_drop
    {p q : R[X]} {m n N j : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hN : n ≤ N) (hjm : j < m) (hjn : j ≤ n) (k : ℕ) :
    subresultantCoeff p q m N j k =
      p.coeff m ^ (N - n) * subresultantCoeff p q m n j k := by
  first
  | induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [subresultantCoeff_succ_right hm (hn.trans hN) hjm (hjn.trans hN), ih]
      have hgap : N + 1 - n = (N - n) + 1 := by omega
      rw [hgap, pow_succ]
      ring

/-- Lowering an oversized left bound scales coefficient minors by the right coefficient
power and the column-block sign. The smaller left terminal index is included. -/
theorem _root_.Polynomial.subresultantCoeff_eq_sign_mul_coeff_pow_mul_of_left_degree_drop
    {p q : R[X]} {m M n j : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hM : m ≤ M) (hjm : j ≤ m) (hjn : j < n) (k : ℕ) :
    subresultantCoeff p q M n j k = (-1) ^ ((M - m) * (n - j)) *
      q.coeff n ^ (M - m) * subresultantCoeff p q m n j k := by
  first
  | have hgap : M - j = (M - m) + (m - j) := by omega
    calc
      subresultantCoeff p q M n j k = (-1) ^ ((M - j) * (n - j)) *
          (q.coeff n ^ (M - m) * subresultantCoeff q p n m j k) := by
        rw [subresultantCoeff_comm p q M n j k,
          subresultantCoeff_eq_coeff_pow_mul_of_right_degree_drop hn hm hM hjn hjm]
      _ = _ := by
        rw [subresultantCoeff_comm p q m n j k, hgap, add_mul, pow_add]
        ring

/-- Lowering an oversized right degree bound by one multiplies the principal
subresultant by the coefficient at the left bound. The terminal smaller index is included. -/
theorem _root_.Polynomial.psc_succ_right {p q : R[X]} {m n j : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (hjm : j ≤ m) (hjn : j ≤ n) :
    psc p q m (n + 1) j = p.coeff m * psc p q m n j := by
  first
  | by_cases hjm' : j < m
    · simpa only [subresultantCoeff_self] using
        subresultantCoeff_succ_right hm hn hjm' hjn j
    · have hjeq : j = m := by omega
      subst j
      rw [psc_left_bound, psc_left_bound]
      have hgap : n + 1 - m = (n - m) + 1 := by omega
      rw [hgap, pow_succ, mul_comm]

/-- An arbitrary drop in the right bound contributes the corresponding power of the
coefficient at the left bound. The lower right bound need only dominate the degree. -/
theorem _root_.Polynomial.psc_eq_coeff_pow_mul_of_right_degree_drop {p q : R[X]}
    {m n N j : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hN : n ≤ N) (hjm : j ≤ m) (hjn : j ≤ n) :
    psc p q m N j = p.coeff m ^ (N - n) * psc p q m n j := by
  first
  | by_cases hjm' : j < m
    · simpa only [subresultantCoeff_self] using
        subresultantCoeff_eq_coeff_pow_mul_of_right_degree_drop hm hn hN hjm' hjn j
    · have hjeq : j = m := by omega
      subst j
      rw [psc_left_bound, psc_left_bound, ← pow_add]
      congr 1
      omega

/-- Dropping the left bound also contributes the sign of moving its removed columns
past the right block. The lower left bound need only dominate the degree. -/
theorem _root_.Polynomial.psc_eq_sign_mul_coeff_pow_mul_of_left_degree_drop {p q : R[X]}
    {m M n j : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hM : m ≤ M) (hjm : j ≤ m) (hjn : j ≤ n) :
    psc p q M n j =
      (-1) ^ ((M - m) * (n - j)) * q.coeff n ^ (M - m) * psc p q m n j := by
  first
  | by_cases hjn' : j < n
    · simpa only [subresultantCoeff_self] using
        subresultantCoeff_eq_sign_mul_coeff_pow_mul_of_left_degree_drop hm hn hM hjm hjn' j
    · have hjeq : j = n := by omega
      subst j
      simp only [psc_right_bound, Nat.sub_self, mul_zero, pow_zero, one_mul, ← pow_add]
      congr 1
      omega

/-- At strict subresultant indices, simultaneous drops in both degree bounds force
vanishing. Terminal indices are excluded: their empty determinant can still be `1`. -/
theorem _root_.Polynomial.psc_eq_zero_of_natDegree_lt_bounds {p q : R[X]} {m n j : ℕ}
    (hm : p.natDegree < m) (hn : q.natDegree < n) (hj : j < min m n) :
    psc p q m n j = 0 := by
  first
  | have hnpos : 0 < n := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
    rw [psc_succ_right hm.le (by omega) (by omega) (by omega),
      coeff_eq_zero_of_natDegree_lt hm, zero_mul]

/-- After coefficient specialization, lowering the right bound amounts to truncating
that input and multiplying by a power of the specialized coefficient at the left bound.
In particular, the lower bound can be the actual degree of the specialized right input. -/
theorem _root_.Polynomial.map_psc_of_right_degree_drop {S : Type*} [CommRing S]
    (f : R →+* S) {p q : R[X]} {m n N j : ℕ}
    (hm : (p.map f).natDegree ≤ m) (hn : (q.map f).natDegree ≤ n)
    (hN : n ≤ N) (hjm : j ≤ m) (hjn : j ≤ n) :
    f (psc p q m N j) = f (p.coeff m) ^ (N - n) *
      psc (p.map f) ((q.reductum (n + 1)).map f) m n j := by
  first
  | have htrunc : (q.reductum (n + 1)).map f = q.map f := by
      rw [← reductum_map]
      exact reductum_eq_self (by omega)
    rw [htrunc, ← psc_map_map,
      psc_eq_coeff_pow_mul_of_right_degree_drop hm hn hN hjm hjn, coeff_map]

/-- The left-bound specialization formula retains the column-block sign as well as the
power of the specialized coefficient at the right bound. Truncation occurs before mapping. -/
theorem _root_.Polynomial.map_psc_of_left_degree_drop {S : Type*} [CommRing S]
    (f : R →+* S) {p q : R[X]} {m M n j : ℕ}
    (hm : (p.map f).natDegree ≤ m) (hn : (q.map f).natDegree ≤ n)
    (hM : m ≤ M) (hjm : j ≤ m) (hjn : j ≤ n) :
    f (psc p q M n j) = (-1) ^ ((M - m) * (n - j)) * f (q.coeff n) ^ (M - m) *
      psc ((p.reductum (m + 1)).map f) (q.map f) m n j := by
  first
  | have htrunc : (p.reductum (m + 1)).map f = p.map f := by
      rw [← reductum_map]
      exact reductum_eq_self (by omega)
    rw [htrunc, ← psc_map_map,
      psc_eq_sign_mul_coeff_pow_mul_of_left_degree_drop hm hn hM hjm hjn, coeff_map]

end TauCeti
end -- closes the original EOF section from source line 28
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/DegreeDrop/Basic.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/DegreeDrop/Polynomial.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Degree drops in subresultant polynomials

Below the smaller degree bounds, lowering a bound scales the entire subresultant polynomial,
not just its principal coefficient. At a smaller terminal bound, the surviving polynomial is
instead a scalar multiple of the corresponding input. Thus terminal scalar data must not be replaced
by the zero polynomial used outside the strict subresultant range.

The coefficient-minor formulas retain formal bounds and hold over arbitrary commutative rings.
The specialization formulas use reducta taken before mapping coefficients, allowing degree
drops and zero fibers. These identities supply the specialization laws for comparisons with
polynomial remainder sequences.

## References

S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
Chapter 4 (specialization of subresultants).
-/

public section

namespace TauCeti

open _root_.Polynomial

variable {R : Type*}

variable [CommRing R]

/-- Below both smaller bounds, an arbitrary right-bound drop scales the whole subresultant
polynomial. The formula does not replace a terminal scalar minor by a polynomial. -/
theorem _root_.Polynomial.subresultant_eq_C_coeff_pow_mul_of_right_degree_drop
    {p q : R[X]} {m n N j : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hN : n ≤ N) (hj : j < min m n) :
    subresultant p q m N j = C (p.coeff m ^ (N - n)) * subresultant p q m n j := by
  first
  | ext k
    have hj' : j < min m N := by omega
    by_cases hk : k ≤ j
    · simp only [coeff_subresultant, hj, hj', hk, and_self, ↓reduceIte, coeff_C_mul]
      exact subresultantCoeff_eq_coeff_pow_mul_of_right_degree_drop hm hn hN
        (by omega) (by omega) k
    · simp only [coeff_C_mul, coeff_subresultant, hk, and_false, ↓reduceIte, mul_zero]

/-- Below both smaller bounds, a left-bound drop scales the whole subresultant polynomial,
including the column-block sign. -/
theorem _root_.Polynomial.subresultant_eq_C_sign_mul_coeff_pow_mul_of_left_degree_drop
    {p q : R[X]} {m M n j : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hM : m ≤ M) (hj : j < min m n) :
    subresultant p q M n j = C ((-1) ^ ((M - m) * (n - j)) * q.coeff n ^ (M - m)) *
      subresultant p q m n j := by
  first
  | ext k
    have hj' : j < min M n := by omega
    by_cases hk : k ≤ j
    · simp only [coeff_subresultant, hj, hj', hk, and_self, ↓reduceIte, coeff_C_mul]
      simpa only [mul_assoc] using
        subresultantCoeff_eq_sign_mul_coeff_pow_mul_of_left_degree_drop hm hn hM
          (by omega) (by omega) k
    · simp only [coeff_C_mul, coeff_subresultant, hk, and_false, ↓reduceIte, mul_zero]

/-- When only the right bound drops, the subresultant at its smaller terminal index survives
as a scalar multiple of the right polynomial, rather than a terminal subresultant polynomial. -/
@[simp]
theorem _root_.Polynomial.subresultant_right_bound_of_degree_drop {p q : R[X]} {m n N : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (hnm : n < m) (hnN : n < N) :
    subresultant p q m N n =
      C (p.coeff m ^ (N - n) * q.coeff n ^ (m - n - 1)) * q := by
  first
  | ext k
    have hj : n < min m N := by omega
    rw [coeff_C_mul, coeff_subresultant]
    by_cases hk : k ≤ n
    · simp only [hj, hk, and_self, ↓reduceIte]
      rw [subresultantCoeff_eq_coeff_pow_mul_of_right_degree_drop hm hn hnN.le hnm le_rfl,
        subresultantCoeff_right_bound p q hnm hk]
      ring
    · have hq : q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hk, hq]

/-- The smaller left terminal index likewise survives as a scalar multiple of the left input,
with the sign from swapping the formal column blocks. -/
@[simp]
theorem _root_.Polynomial.subresultant_left_bound_of_degree_drop {p q : R[X]} {m M n : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (hmn : m < n) (hmM : m < M) :
    subresultant p q M n m =
      C ((-1) ^ ((M - m) * (n - m)) * q.coeff n ^ (M - m) *
        p.coeff m ^ (n - m - 1)) * p := by
  first
  | rw [subresultant_comm, subresultant_right_bound_of_degree_drop hn hm hmn hmM,
      ← mul_assoc, ← C_mul]
    congr 2
    ring

/-- Dropping both formal bounds forces every subresultant polynomial to vanish, not merely
its principal coefficient. Outside the strict range the polynomial is zero by convention. -/
@[simp]
theorem _root_.Polynomial.subresultant_eq_zero_of_natDegree_lt_bounds {p q : R[X]}
    {m n j : ℕ} (hm : p.natDegree < m) (hn : q.natDegree < n) :
    subresultant p q m n j = 0 := by
  first
  | by_cases hj : j < min m n
    · have hnpos : 0 < n := by omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
      ext k
      rw [coeff_subresultant]
      by_cases hk : k ≤ j
      · simp only [hj, hk, and_self, ↓reduceIte, coeff_zero]
        rw [subresultantCoeff_succ_right hm.le (by omega) (by omega) (by omega),
          coeff_eq_zero_of_natDegree_lt hm, zero_mul]
      · simp [hk]
    · exact subresultant_eq_zero_of_min_le p q m n j (by omega)

/-- After specialization, a right-bound drop below the smaller bounds scales the mapped
subresultant. The reduced input is obtained by truncating before mapping. -/
theorem _root_.Polynomial.map_subresultant_of_right_degree_drop {S : Type*} [CommRing S]
    (f : R →+* S) {p q : R[X]} {m n N j : ℕ}
    (hm : (p.map f).natDegree ≤ m) (hn : (q.map f).natDegree ≤ n)
    (hN : n ≤ N) (hj : j < min m n) :
    (subresultant p q m N j).map f = C (f (p.coeff m) ^ (N - n)) *
      subresultant (p.map f) ((q.reductum (n + 1)).map f) m n j := by
  first
  | have htrunc : (q.reductum (n + 1)).map f = q.map f := by
      rw [← reductum_map]
      exact reductum_eq_self (by omega)
    rw [htrunc, ← subresultant_map_map,
      subresultant_eq_C_coeff_pow_mul_of_right_degree_drop hm hn hN hj, coeff_map]

/-- The left-bound specialization formula retains the column-block sign and the right
coefficient power, with truncation before mapping. -/
theorem _root_.Polynomial.map_subresultant_of_left_degree_drop {S : Type*} [CommRing S]
    (f : R →+* S) {p q : R[X]} {m M n j : ℕ}
    (hm : (p.map f).natDegree ≤ m) (hn : (q.map f).natDegree ≤ n)
    (hM : m ≤ M) (hj : j < min m n) :
    (subresultant p q M n j).map f =
      C ((-1) ^ ((M - m) * (n - j)) * f (q.coeff n) ^ (M - m)) *
        subresultant ((p.reductum (m + 1)).map f) (q.map f) m n j := by
  first
  | have htrunc : (p.reductum (m + 1)).map f = p.map f := by
      rw [← reductum_map]
      exact reductum_eq_self (by omega)
    rw [htrunc, ← subresultant_map_map,
      subresultant_eq_C_sign_mul_coeff_pow_mul_of_left_degree_drop hm hn hM hj, coeff_map]

end TauCeti
end -- closes the original EOF section from source line 29
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/DegreeDrop/Polynomial.lean -/

/- BEGIN SOURCE: TauCeti/Data/Nat/Choose/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Elementary identities for binomial coefficients

This file records arithmetic identities involving natural-number binomial coefficients.

Besides three identities and a parity formula for the second binomial coefficient and the sum
`2ⁿ - 2` of the inner binomial coefficients `C(n, i)`, `0 < i < n`, it develops Vandermonde's
convolution `∑ i, C(A, i) * C(B, r - i) = C(A + B, r)` in the shape taken by factorial moments of a
law supported on such a convolution: each summand is weighted by the falling factorial `(i)ₘ` of
the summation index. The weighted sum is again a single binomial coefficient,
`(A)ₘ * C(A + B - m, r - m)`, because `(i)ₘ` lowers both indices of `C(A, i)` at once.

## Main results

* `Nat.choose_two_add_mul_succ_div_two`: the sum of the second binomial coefficient and
  the triangular number is the corresponding square.
* `Nat.add_choose_two`: the second binomial coefficient of a sum, with its cross term.
* `Nat.pow_three_sub_self_eq_mul_choose_two`: `g³ - g = (2g + 2) · C(g, 2)`.
* `Nat.even_choose_two_iff`, `Nat.neg_one_pow_choose_two`: `C(m, 2)` and `⌊m / 2⌋` have the same
  parity, so `(-1) ^ C(m, 2) = (-1) ^ ⌊m / 2⌋`.
* `Nat.sum_Icc_choose_eq_two_pow_sub_two`: the binomial coefficients `C(n, i)`, `0 < i < n`,
  sum to `2ⁿ - 2`.
* `Nat.descFactorial_mul_choose`: a falling factorial of the lower index lowers both indices,
  `(i)ₘ * C(A, i) = (A)ₘ * C(A - m, i - m)`.
* `Nat.sum_range_descFactorial_mul_choose_mul_choose`: Vandermonde's convolution weighted by a
  falling factorial of the summation index.
* `Nat.add_choose_mul_choose_mul_choose`: choosing `r` of `i` objects and `s` of `j` objects
  factors through choosing `r + s` of all `i + j` objects.
* `Nat.add_ascFactorial_mul_multichoose`: a rising factorial absorbed into a multiset
  coefficient, `(r + k)⁽ᵐ⁾ * multichoose r k = r⁽ᵐ⁾ * multichoose (r + m) k`.
* `Nat.mem_filter_range_not_dvd_choose`: among `k ≤ n`, the condition `p ∤ n choose k` alone
  decides membership, since `n choose k = 0` for `k > n`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley, 1994,
  Section 5.1 (the absorption identity and Vandermonde's convolution, equation (5.27)).
-/

public section

open Finset

namespace Nat

/-- The sum of `N.choose 2` and the `N`th triangular number is `N ^ 2`. -/
theorem choose_two_add_mul_succ_div_two (N : ℕ) :
    N.choose 2 + N * (N + 1) / 2 = N * N := by
  first
  | rw [Nat.choose_two_right]
    apply Nat.mul_right_cancel (by norm_num : 0 < 2)
    rw [Nat.add_mul, Nat.div_mul_cancel (Nat.even_mul_pred_self N).two_dvd,
      Nat.div_mul_cancel (Nat.even_mul_succ_self N).two_dvd]
    by_cases hN : N = 0
    · simp [hN]
    · rw [← Nat.mul_add]
      have hsum : N - 1 + (N + 1) = 2 * N := by omega
      rw [hsum]
      ring

/-- The second binomial coefficient of a sum: `C(m + n, 2) = C(m, 2) + C(n, 2) + mn`. -/
theorem add_choose_two (m n : ℕ) : (m + n).choose 2 = m.choose 2 + n.choose 2 + m * n := by
  first
  | induction n with
    | zero => simp
    | succ n ih =>
        have h1 : (m + (n + 1)).choose 2 = (m + n).choose 1 + (m + n).choose 2 := by
          rw [← Nat.add_assoc]
          exact Nat.choose_succ_succ (m + n) 1
        have h2 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
        rw [h1, h2, ih, Nat.choose_one_right, Nat.choose_one_right]
        ring

/-- `g³ - g = (2g + 2) · C(g, 2)`. -/
theorem pow_three_sub_self_eq_mul_choose_two (g : ℕ) :
    g ^ 3 - g = (2 * g + 2) * g.choose 2 := by
  first
  | have h2 : g.choose 2 * 2 = g * (g - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel g.even_mul_pred_self.two_dvd]
    rcases g with _ | g
    · simp
    · rw [Nat.add_sub_cancel] at h2
      have h : (2 * (g + 1) + 2) * (g + 1).choose 2 = (g + 2) * ((g + 1) * g) := by
        rw [← h2]
        ring
      rw [h]
      exact Nat.sub_eq_of_eq_add (by ring)

/-- `C(m, 2)` and `⌊m / 2⌋` have the same parity: going from `m` to `m + 2` adds `2m + 1` to the
first and `1` to the second. -/
theorem even_choose_two_iff (m : ℕ) : Even (m.choose 2) ↔ Even (m / 2) := by
  first
  | induction m using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more m ih _ =>
      have h : (m + 2).choose 2 = m.choose 2 + 2 * m + 1 := by
        rw [add_choose_two, Nat.choose_self]
        ring
      rw [h, show (m + 2) / 2 = m / 2 + 1 by omega]
      simp [Nat.even_add_one, parity_simps, ih]

/-- The sign `(-1) ^ C(m, 2)` of the order-reversing permutation of `m` letters is
`(-1) ^ ⌊m / 2⌋`. -/
theorem neg_one_pow_choose_two {R : Type*} [Monoid R] [HasDistribNeg R] (m : ℕ) :
    (-1 : R) ^ m.choose 2 = (-1) ^ (m / 2) :=
  neg_one_pow_congr (even_choose_two_iff m)

/-- The binomial coefficients `C(n, i)` with `0 < i < n` sum to `2ⁿ - 2`. -/
theorem sum_Icc_choose_eq_two_pow_sub_two (n : ℕ) :
    ∑ i ∈ Icc 1 (n - 1), n.choose i = 2 ^ n - 2 := by
  first
  | rcases n with _ | n
    · simp
    have h := sum_range_choose (n + 1)
    rw [sum_range_succ, sum_range_succ'] at h
    rw [Nat.add_sub_cancel, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    simp at h
    omega

/-- **A falling factorial of the lower index lowers both indices of a binomial coefficient:**
`(i)ₘ * C(A, i) = (A)ₘ * C(A - m, i - m)` for `m ≤ i`.

Both sides count the pairs consisting of an `i`-element subset of an `A`-element set and an
ordered `m`-tuple of distinct elements of that subset. The hypothesis `m ≤ i` is needed: for
`i < m` the left-hand side vanishes while the right-hand side need not. -/
theorem descFactorial_mul_choose {m i : ℕ} (hmi : m ≤ i) (A : ℕ) :
    i.descFactorial m * A.choose i = A.descFactorial m * (A - m).choose (i - m) := by
  first
  | rw [descFactorial_eq_factorial_mul_choose, descFactorial_eq_factorial_mul_choose,
      Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (i.choose m) (A.choose i), choose_mul hmi]

/-- **A rising factorial absorbed into a multiset coefficient:**
`(r + k)⁽ᵐ⁾ * multichoose r k = r⁽ᵐ⁾ * multichoose (r + m) k`, where `n⁽ᵐ⁾` is the rising
factorial `n.ascFactorial m` and `multichoose r k = C(r + k - 1, k)`.

No hypothesis is needed: for `r = 0` both sides vanish unless `k = m = 0`. -/
theorem add_ascFactorial_mul_multichoose (r m k : ℕ) :
    (r + k).ascFactorial m * r.multichoose k = r.ascFactorial m * (r + m).multichoose k := by
  first
    -- Multiplying by `k !` turns both sides into `r⁽ᵏ⁺ᵐ⁾`, since `k ! * multichoose r k = r⁽ᵏ⁾`.
  | apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
    calc k ! * ((r + k).ascFactorial m * r.multichoose k)
        = r.ascFactorial k * (r + k).ascFactorial m := by
          rw [ascFactorial_eq_factorial_mul_choose' r k, multichoose_eq]; ring
      _ = r.ascFactorial m * (r + m).ascFactorial k := by
        rw [ascFactorial_mul_ascFactorial, ascFactorial_mul_ascFactorial, Nat.add_comm k m]
      _ = k ! * (r.ascFactorial m * (r + m).multichoose k) := by
        rw [ascFactorial_eq_factorial_mul_choose' (r + m) k, multichoose_eq]; ring

/-- **Vandermonde's convolution weighted by a falling factorial of the summation index.**

Weighting the `i`th summand of `∑ i, C(A, i) * C(B, r - i) = C(A + B, r)` by `(i)ₘ` multiplies
the value by `(A)ₘ` and lowers both indices by `m`. After division by `C(A + B, r)`, the cases
`m = 1` and `m = 2` give the first two factorial moments of a hypergeometric law. -/
theorem sum_range_descFactorial_mul_choose_mul_choose {m r : ℕ} (hmr : m ≤ r) (A B : ℕ) :
    ∑ i ∈ range (r + 1), i.descFactorial m * (A.choose i * B.choose (r - i)) =
      A.descFactorial m * (A + B - m).choose (r - m) := by
  first
    -- Only the indices `m ≤ i` contribute, since `(i)ₘ` vanishes below `m`.
  | have hsub : Ico m (r + 1) ⊆ range (r + 1) := fun i hi => mem_range.2 (mem_Ico.1 hi).2
    have hvanish : ∀ i ∈ range (r + 1), i ∉ Ico m (r + 1) →
        i.descFactorial m * (A.choose i * B.choose (r - i)) = 0 := by
      intro i hi hni
      simp only [mem_range] at hi
      simp only [mem_Ico, not_and, not_lt] at hni
      simp [Nat.descFactorial_eq_zero_iff_lt.2 (by omega : i < m)]
    -- After shifting the index by `m`, the weight becomes the constant `(A)ₘ` and what is left
    -- is the unweighted convolution of `A - m` with `B`.
    have key : ∑ i ∈ range (r + 1), i.descFactorial m * (A.choose i * B.choose (r - i)) =
        A.descFactorial m * (A - m + B).choose (r - m) := by
      have hrange : r + 1 - m = r - m + 1 := by omega
      rw [← Finset.sum_subset hsub hvanish, Finset.sum_Ico_eq_sum_range,
        hrange, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ (A - m).choose i * B.choose j) (r - m), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hri : r - (m + i) = r - m - i := by omega
      rw [hri, ← Nat.mul_assoc, Nat.descFactorial_mul_choose (Nat.le_add_right m i) A,
        Nat.add_sub_cancel_left, Nat.mul_assoc]
    -- The two ways of subtracting `m` agree unless `A < m`, where `(A)ₘ` is zero anyway.
    rcases le_or_gt m A with hmA | hmA
    · have hsub_add : A + B - m = A - m + B := by omega
      rwa [hsub_add]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 hmA] at key ⊢
      simpa using key

/-- **Choosing from two blocks at once.** Choosing an `i`-element block of `i + j` objects, then
`r` elements of that block and `s` elements of its complement, amounts to choosing the `r + s`
selected elements first, then which `r` of them lie in the block, and finally which `j - s` of the
unselected elements lie in the complement:
`C(i + j, i) * C(i, r) * C(j, s) = C(i + j, r + s) * C(r + s, r) * C(i + j - (r + s), j - s)`.

In particular `C(i + j, r + s)` divides `C(i + j, i) * C(i, r) * C(j, s)`. -/
theorem add_choose_mul_choose_mul_choose {i j r s : ℕ} (hr : r ≤ i) (hs : s ≤ j) :
    (i + j).choose i * i.choose r * j.choose s =
      (i + j).choose (r + s) * (r + s).choose r * (i + j - (r + s)).choose (j - s) := by
  first
  | rw [choose_mul hr, choose_symm_of_eq_add (by omega : i + j - r = i - r + j), Nat.mul_assoc,
      choose_mul hs, ← Nat.mul_assoc, choose_mul (Nat.le_add_right r s),
      Nat.add_sub_cancel_left, Nat.sub_sub]

/-- Membership in the set of `k ≤ n` with `p ∤ n choose k` only depends on the divisibility:
`n choose k = 0` is divisible by `p` for `k > n`. -/
theorem mem_filter_range_not_dvd_choose {p n k : ℕ} :
    k ∈ {k ∈ range (n + 1) | ¬p ∣ n.choose k} ↔ ¬p ∣ n.choose k := by
  first
  | refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨mem_range.mpr ?_, h⟩⟩
    by_contra! hk
    exact h (by simp [choose_eq_zero_of_lt (lt_of_succ_le hk)])

end Nat
end -- closes the original EOF section from source line 57
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/Nat/Choose/Basic.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/Signed.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Signed principal subresultant coefficients

The signed principal coefficients used in real-root counting differ from the
Sylvester principal minors by a degree-dependent sign. `Polynomial.signedPsc`
records this normalization, including the leading coefficients above the smaller
formal bound. `Polynomial.signedPsc_def` gives the full Sylvester–Habicht sign
conversion; its two binomial terms and column-block sign simplify to
`(-1) ^ (m - j).choose 2`.

The degree-drop identities retain the formal bounds and include the smaller
terminal index. Mapping coefficients commutes with the signed coefficients
without a degree-preservation assumption at fixed bounds, and at the actual
degrees when the map preserves both degrees. The specialization formulas use
reducta taken before mapping, so they can be used with nullified leading terms.
These are the scalar coefficients for permanences-minus-variations formulas.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*,
  second edition, Chapter 4 (Sylvester–Habicht normalization).
* Q. Vermande, *Cylindrical Algebraic Decomposition in Coq/Rocq*, §3
  (`subresultantE` uses the signed normalization).
-/

public section

namespace TauCeti

open _root_.Polynomial

variable {R S : Type*} [CommRing R]

/-- Signed principal subresultant coefficients at fixed bounds. Inside the
subresultant range they are signed Sylvester minors. Above that range the
coefficients at the two input bounds are retained, and all other entries vanish.
The equal-bound terminal entry is `1`, including for zero inputs. -/
noncomputable def _root_.Polynomial.signedPsc (p q : R[X]) (m n j : ℕ) : R :=
  if j ≤ min m n then (-1) ^ (m - j).choose 2 * psc p q m n j
  else if j = m then p.coeff m
  else if j = n then q.coeff n
  else 0

/-- Conversion from the Sylvester convention to the signed Sylvester–Habicht
normalization. The last exponent accounts for swapping the column blocks. -/
theorem _root_.Polynomial.signedPsc_def (p q : R[X]) (m n j : ℕ) :
    signedPsc p q m n j =
      if j ≤ min m n then
        (-1) ^ ((m + n - 2 * j).choose 2 + (n - j).choose 2 +
          (m - j) * (n - j)) * psc p q m n j
      else if j = m then p.coeff m
      else if j = n then q.coeff n
      else 0 := by
  first
  | by_cases hj : j ≤ min m n
    · have hsize : m + n - 2 * j = (m - j) + (n - j) := by omega
      have hexp : (m + n - 2 * j).choose 2 + (n - j).choose 2 +
          (m - j) * (n - j) =
          (m - j).choose 2 + 2 * ((n - j).choose 2 + (m - j) * (n - j)) := by
        rw [hsize, Nat.add_choose_two]
        omega
      simp [signedPsc, hj, hexp, pow_add, pow_mul]
    · simp [signedPsc, hj]

/-- Within the subresultant range only the left-bound gap determines the sign. -/
@[simp]
theorem _root_.Polynomial.signedPsc_of_le (p q : R[X]) {m n j : ℕ}
    (hj : j ≤ min m n) :
    signedPsc p q m n j = (-1) ^ (m - j).choose 2 * psc p q m n j := by
  first
  | simp [signedPsc, hj]

/-- Above the smaller bound only the two input-bound coefficients are retained. -/
@[simp]
theorem _root_.Polynomial.signedPsc_of_lt (p q : R[X]) {m n j : ℕ}
    (hj : min m n < j) :
    signedPsc p q m n j =
      if j = m then p.coeff m else if j = n then q.coeff n else 0 := by
  first
  | simp [signedPsc, hj.not_ge]

/-- Coefficients beyond both formal bounds vanish. -/
@[simp]
theorem _root_.Polynomial.signedPsc_eq_zero_of_max_lt (p q : R[X]) {m n j : ℕ}
    (hj : max m n < j) : signedPsc p q m n j = 0 := by
  first
  | have hle : ¬ j ≤ min m n := by omega
    have hm : j ≠ m := by omega
    have hn : j ≠ n := by omega
    simp [signedPsc, hle, hm, hn]

/-- Signed coefficients specialize at fixed bounds, even when degrees drop. -/
@[simp]
theorem _root_.Polynomial.signedPsc_map_map [CommRing S] (f : R →+* S)
    (p q : R[X]) (m n j : ℕ) :
    signedPsc (p.map f) (q.map f) m n j = f (signedPsc p q m n j) := by
  first
  | simp [signedPsc, apply_ite f]

/-- At the actual degrees, signed coefficients commute with a coefficient map that preserves both
degrees, for instance one that does not kill the leading coefficients
(`Polynomial.natDegree_map_of_leadingCoeff_ne_zero`). When a degree drops,
`Polynomial.map_signedPsc_of_right_degree_drop` and `Polynomial.map_signedPsc_of_left_degree_drop`
apply instead. -/
theorem _root_.Polynomial.signedPsc_map_of_natDegree_eq [CommRing S] (f : R →+* S) {p q : R[X]}
    (hp : (p.map f).natDegree = p.natDegree) (hq : (q.map f).natDegree = q.natDegree) (j : ℕ) :
    signedPsc (p.map f) (q.map f) (p.map f).natDegree (q.map f).natDegree j =
      f (signedPsc p q p.natDegree q.natDegree j) := by
  first
  | rw [hp, hq, signedPsc_map_map]

/-- The smaller left bound has no sign correction; a larger left bound retains
the left input coefficient itself. -/
@[simp]
theorem _root_.Polynomial.signedPsc_left_bound (p q : R[X]) (m n : ℕ) :
    signedPsc p q m n m =
      if m ≤ n then p.coeff m ^ (n - m) else p.coeff m := by
  first
  | by_cases hmn : m ≤ n <;> simp [signedPsc, hmn]

/-- The smaller right bound retains the gap sign and the terminal power; a larger
right bound retains the right input coefficient itself. -/
@[simp]
theorem _root_.Polynomial.signedPsc_right_bound (p q : R[X]) (m n : ℕ) :
    signedPsc p q m n n =
      if n ≤ m then (-1) ^ (m - n).choose 2 * q.coeff n ^ (m - n)
      else q.coeff n := by
  first
  | by_cases hnm : n ≤ m
    · simp [signedPsc, hnm]
    · have hne : n ≠ m := by omega
      simp [signedPsc, hnm, hne]

/-- Swapping inputs changes both the normalization and the column-block order. -/
theorem _root_.Polynomial.signedPsc_comm (p q : R[X]) {m n j : ℕ}
    (hj : j ≤ min m n) :
    signedPsc p q m n j =
      (-1) ^ ((m - j).choose 2 + (n - j).choose 2 + (m - j) * (n - j)) *
        signedPsc q p n m j := by
  first
  | rw [signedPsc_of_le p q hj, signedPsc_of_le q p (by omega), psc_comm]
    simp only [pow_add]
    rcases neg_one_pow_eq_or R ((n - j).choose 2) with h | h <;> rw [h] <;> ring

/-- Scaling the left input scales its signed minor by the number of its columns. -/
theorem _root_.Polynomial.signedPsc_C_mul_left (p q : R[X]) (r : R) {m n j : ℕ}
    (hj : j ≤ min m n) :
    signedPsc (C r * p) q m n j = r ^ (n - j) * signedPsc p q m n j := by
  first
  | simp only [signedPsc_of_le _ _ hj, psc_C_mul_left]
    ring

/-- Scaling the right input scales its signed minor by the number of its columns. -/
theorem _root_.Polynomial.signedPsc_C_mul_right (p q : R[X]) (r : R) {m n j : ℕ}
    (hj : j ≤ min m n) :
    signedPsc p (C r * q) m n j = r ^ (m - j) * signedPsc p q m n j := by
  first
  | simp only [signedPsc_of_le _ _ hj, psc_C_mul_right]
    ring

/-- A zero left input makes an in-range signed minor vanish when its column
block is nonempty. This excludes the empty-determinant terminal case.
Not a simp lemma: `signedPsc_of_le` already rewrites its left-hand side. -/
theorem _root_.Polynomial.signedPsc_zero_left (q : R[X]) {m n j : ℕ}
    (hj : j ≤ min m n) (hjn : j < n) : signedPsc 0 q m n j = 0 := by
  first
  | have h := signedPsc_C_mul_left (0 : R[X]) q 0 hj
    simpa [zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hjn))] using h

/-- A zero right input makes an in-range signed minor vanish when its column
block is nonempty. This excludes the empty-determinant terminal case.
Not a simp lemma: `signedPsc_of_le` already rewrites its left-hand side. -/
theorem _root_.Polynomial.signedPsc_zero_right (p : R[X]) {m n j : ℕ}
    (hj : j ≤ min m n) (hjm : j < m) : signedPsc p 0 m n j = 0 := by
  first
  | have h := signedPsc_C_mul_right p (0 : R[X]) 0 hj
    simpa [zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hjm))] using h

/-- Lowering the right bound contributes a leading-coefficient power, with no
additional sign. The smaller terminal index is included. -/
theorem _root_.Polynomial.signedPsc_eq_coeff_pow_mul_of_right_degree_drop
    {p q : R[X]} {m n N j : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hN : n ≤ N) (hjm : j ≤ m) (hjn : j ≤ n) :
    signedPsc p q m N j = p.coeff m ^ (N - n) * signedPsc p q m n j := by
  first
  | rw [signedPsc_of_le p q (by omega), signedPsc_of_le p q (by omega),
      psc_eq_coeff_pow_mul_of_right_degree_drop hm hn hN hjm hjn]
    ring

/-- Lowering the left bound contributes the normalization-gap sign as well as
the power of the coefficient at the right bound. Terminal indices are included. -/
theorem _root_.Polynomial.signedPsc_eq_sign_mul_coeff_pow_mul_of_left_degree_drop
    {p q : R[X]} {m M n j : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hM : m ≤ M) (hjm : j ≤ m) (hjn : j ≤ n) :
    signedPsc p q M n j =
      (-1) ^ ((M - m).choose 2 + (M - m) * (m + n - 2 * j)) *
        q.coeff n ^ (M - m) * signedPsc p q m n j := by
  first
  | have hgap : M - j = (M - m) + (m - j) := by omega
    have hsize : m + n - 2 * j = (m - j) + (n - j) := by omega
    rw [signedPsc_of_le p q (by omega), signedPsc_of_le p q (by omega),
      psc_eq_sign_mul_coeff_pow_mul_of_left_degree_drop hm hn hM hjm hjn,
      hgap, Nat.add_choose_two, hsize]
    simp only [mul_add, pow_add]
    ring

/-- Simultaneous strict degree drops make every strict-index signed minor zero.
The equal-bound terminal determinant is deliberately excluded. -/
theorem _root_.Polynomial.signedPsc_eq_zero_of_natDegree_lt_bounds {p q : R[X]}
    {m n j : ℕ} (hm : p.natDegree < m) (hn : q.natDegree < n)
    (hj : j < min m n) : signedPsc p q m n j = 0 := by
  first
  | rw [signedPsc_of_le p q hj.le, psc_eq_zero_of_natDegree_lt_bounds hm hn hj, mul_zero]

/-- Specialization with a right degree drop. The right input is truncated before
mapping coefficients, and the fixed left bound is retained. -/
theorem _root_.Polynomial.map_signedPsc_of_right_degree_drop [CommRing S]
    (f : R →+* S) {p q : R[X]} {m n N j : ℕ}
    (hm : (p.map f).natDegree ≤ m) (hn : (q.map f).natDegree ≤ n)
    (hN : n ≤ N) (hjm : j ≤ m) (hjn : j ≤ n) :
    f (signedPsc p q m N j) = f (p.coeff m) ^ (N - n) *
      signedPsc (p.map f) ((q.reductum (n + 1)).map f) m n j := by
  first
  | have htrunc : (q.reductum (n + 1)).map f = q.map f := by
      rw [← reductum_map]
      exact reductum_eq_self (by omega)
    rw [htrunc, ← signedPsc_map_map,
      signedPsc_eq_coeff_pow_mul_of_right_degree_drop hm hn hN hjm hjn, coeff_map]

/-- Specialization with a left degree drop, including its gap sign. Truncation
is performed over the original coefficient ring. -/
theorem _root_.Polynomial.map_signedPsc_of_left_degree_drop [CommRing S]
    (f : R →+* S) {p q : R[X]} {m M n j : ℕ}
    (hm : (p.map f).natDegree ≤ m) (hn : (q.map f).natDegree ≤ n)
    (hM : m ≤ M) (hjm : j ≤ m) (hjn : j ≤ n) :
    f (signedPsc p q M n j) =
      (-1) ^ ((M - m).choose 2 + (M - m) * (m + n - 2 * j)) *
        f (q.coeff n) ^ (M - m) *
          signedPsc ((p.reductum (m + 1)).map f) (q.map f) m n j := by
  first
  | have htrunc : (p.reductum (m + 1)).map f = p.map f := by
      rw [← reductum_map]
      exact reductum_eq_self (by omega)
    rw [htrunc, ← signedPsc_map_map,
      signedPsc_eq_sign_mul_coeff_pow_mul_of_left_degree_drop hm hn hM hjm hjn, coeff_map]

end TauCeti
end -- closes the original EOF section from source line 36
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/Signed.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/Euclidean.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Euclidean reduction of subresultants

Adding a polynomial multiple of the right input to the left input preserves all
fixed-bound subresultant minors, provided the multiplier fits the difference of the
bounds. In particular, division with remainder preserves the minors before the bounds
are lowered. The principal-coefficient recurrence then records the power of the leading
coefficient and the sign introduced by lowering bounds and swapping inputs.

Reduction invariance holds over any commutative ring and at every index, including the
terminal principal index. Division with remainder requires a field; the divisor and
remainder may be zero. The principal-coefficient recurrences require the index to lie
at or below both the remainder bound and the divisor degree. Strictly between the
degree of the remainder and the degree of the divisor, the principal coefficients vanish.
The polynomial subresultants also satisfy an exact Euclidean recurrence, with explicit
endpoint multiples and vanishing inside degree gaps.
For the signed principal coefficients, one step of the signed remainder sequence
`p, q, -(p % q)` multiplies the coefficients at or below the remainder bound by a common
factor independent of the index.

## References

S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*,
second edition, Chapters 4 and 8 (subresultants and polynomial remainder sequences).
-/

public section

namespace TauCeti

open _root_.Polynomial Matrix

variable {R : Type*} [CommRing R]

/-- Add shifted multiples of the `q`-columns (first block) to the `p`-columns (second block),
realising `X ^ l * p ↦ X ^ l * (p + a * q)`. -/
private noncomputable def reductionShear (a : R[X]) (u v : ℕ) :
    Matrix (Fin (u + v)) (Fin (u + v)) R :=
  (Matrix.fromBlocks (1 : Matrix (Fin u) (Fin u) R)
    (Matrix.of fun i l => (X ^ l.val * a).coeff i.val) 0
    (1 : Matrix (Fin v) (Fin v) R)).reindex finSumFinEquiv finSumFinEquiv

private theorem reductionShear_apply_castAdd (a : R[X]) (u v : ℕ)
    (i : Fin (u + v)) (l : Fin u) :
    reductionShear a u v i (Fin.castAdd v l) =
      i.addCases (fun i => if i = l then 1 else 0) (fun _ => 0) := by
  first
  | classical
    induction i using Fin.addCases <;> simp [reductionShear, Matrix.one_apply]

private theorem reductionShear_apply_natAdd (a : R[X]) (u v : ℕ)
    (i : Fin (u + v)) (l : Fin v) :
    reductionShear a u v i (Fin.natAdd u l) =
      i.addCases (fun i => (X ^ l.val * a).coeff i.val)
        (fun i => if i = l then 1 else 0) := by
  first
  | classical
    induction i using Fin.addCases <;> simp [reductionShear, Matrix.one_apply]

private theorem det_reductionShear (a : R[X]) (u v : ℕ) :
    (reductionShear a u v).det = 1 := by
  first
  | classical
    simp [reductionShear]

private theorem subresultantCoeffMatrix_add_mul {p q a : R[X]} {m n j : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (ha : a.natDegree + n ≤ m) (k : ℕ) :
    subresultantCoeffMatrix (p + a * q) q m n j k =
      subresultantCoeffMatrix p q m n j k * reductionShear a (m - j) (n - j) := by
  first
  | classical
    have hp' : (p + a * q).natDegree ≤ m :=
      natDegree_add_le_of_degree_le hp (natDegree_mul_le.trans (by omega))
    ext i l
    rw [subresultantCoeffMatrix_apply_eq_coeff hp' hq]
    have hmul := subresultantCoeffMatrix_mulVec hp hq j k
      (fun i => reductionShear a (m - j) (n - j) i l) i
    -- Matrix multiplication reads each column through the coefficient-map API.
    rw [Matrix.mul_apply']
    -- Identify the column dot product with mulVec to apply hmul without expanding the sum.
    change _ = (subresultantCoeffMatrix p q m n j k).mulVec
      (fun i => reductionShear a (m - j) (n - j) i l) i
    rw [hmul]
    induction l using Fin.addCases with
    | left l =>
        simp [reductionShear_apply_castAdd, ← Pi.zero_def]
    | right l =>
        have hdeg : (X ^ l.val * a).natDegree < m - j := by
          have hbound : (X ^ l.val * a).natDegree ≤ l.val + a.natDegree :=
            natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_X_pow_le l.val) _)
          omega
        have hpoly : ofFn (m - j) (fun i => (X ^ l.val * a).coeff i.val) =
            X ^ l.val * a := by
          have hvec : (fun i : Fin (m - j) => (X ^ l.val * a).coeff i.val) =
              toFn (m - j) (X ^ l.val * a) := by
            ext i
            rw [toFn_apply]
          rw [hvec]
          exact ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg
        simp only [Fin.addCases_right, reductionShear_apply_natAdd,
          Fin.addCases_left, ofFn_single, hpoly]
        rw [mul_add, mul_assoc, add_comm]

/-- Adding a multiple of the right input preserves every fixed-bound coefficient minor.
The multiplier's degree plus the right bound must not exceed the left bound. -/
theorem _root_.Polynomial.subresultantCoeff_add_mul_left {p q a : R[X]} {m n j : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (ha : a.natDegree + n ≤ m) (k : ℕ) :
    subresultantCoeff (p + a * q) q m n j k = subresultantCoeff p q m n j k := by
  first
  | simp [subresultantCoeff_def, subresultantCoeffMatrix_add_mul hp hq ha,
      Matrix.det_mul, det_reductionShear]

/-- Polynomial reduction preserves principal coefficients, including the terminal index. -/
theorem _root_.Polynomial.psc_add_mul_left {p q a : R[X]} {m n j : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (ha : a.natDegree + n ≤ m) :
    psc (p + a * q) q m n j = psc p q m n j := by
  first
  | simpa only [subresultantCoeff_self] using
      subresultantCoeff_add_mul_left (j := j) hp hq ha j

/-- Polynomial reduction preserves the fixed-bound subresultant polynomial. -/
theorem _root_.Polynomial.subresultant_add_mul_left {p q a : R[X]} {m n j : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (ha : a.natDegree + n ≤ m) :
    subresultant (p + a * q) q m n j = subresultant p q m n j := by
  first
  | ext k
    simp only [coeff_subresultant, subresultantCoeff_add_mul_left hp hq ha]

section Field

variable {K : Type*} [Field K]

/-- Division with remainder preserves coefficient minors at the original left bound and
actual right degree. The left bound may be oversized, and the divisor and remainder may be zero. -/
theorem _root_.Polynomial.subresultantCoeff_mod_left {p q : K[X]} {m j : ℕ}
    (hp : p.natDegree ≤ m)
    (k : ℕ) :
    subresultantCoeff (p % q) q m q.natDegree j k =
      subresultantCoeff p q m q.natDegree j k := by
  first
  | by_cases hq : q = 0
    · subst q
      simp only [EuclideanDomain.mod_zero]
    by_cases hqm : q.natDegree ≤ m
    · have hquot : (p / q).natDegree ≤ p.natDegree - q.natDegree := by
        rw [div_def]
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_divByMonic p (monic_mul_leadingCoeff_inv hq),
          natDegree_mul_leadingCoeff_inv q hq]
      have ha : (-(p / q)).natDegree + q.natDegree ≤ m := by
        rw [natDegree_neg]
        omega
      have heq : p + -(p / q) * q = p % q := by
        rw [EuclideanDomain.mod_eq_sub_mul_div]
        ring
      simpa only [heq] using subresultantCoeff_add_mul_left hp le_rfl ha k
    · have hmod : p % q = p :=
        (mod_eq_self_iff hq).mpr (degree_lt_degree (by omega))
      rw [hmod]

/-- Division with remainder preserves principal coefficients before the left bound drops. -/
theorem _root_.Polynomial.psc_mod_left {p q : K[X]} {m j : ℕ}
    (hp : p.natDegree ≤ m) :
    psc (p % q) q m q.natDegree j = psc p q m q.natDegree j := by
  first
  | simpa only [subresultantCoeff_self] using subresultantCoeff_mod_left (j := j) hp j

/-- Division with remainder preserves the subresultant polynomial at fixed bounds. -/
theorem _root_.Polynomial.subresultant_mod_left {p q : K[X]} {m j : ℕ}
    (hp : p.natDegree ≤ m) :
    subresultant (p % q) q m q.natDegree j = subresultant p q m q.natDegree j := by
  first
  | ext k
    simp only [coeff_subresultant, subresultantCoeff_mod_left hp]

/-- A Euclidean step for principal subresultant coefficients. Lowering the remainder's
bound from `m` to `r` contributes `q.leadingCoeff ^ (m - r)`; the displayed sign
comes from both the bound drop and the input swap. The smaller terminal index, zero
divisors, and zero remainders are included. -/
theorem _root_.Polynomial.psc_eq_sign_mul_leadingCoeff_pow_mul_psc_mod {p q : K[X]} {m r j : ℕ}
    (hp : p.natDegree ≤ m)
    (hr : (p % q).natDegree ≤ r) (hrm : r ≤ m)
    (hjr : j ≤ r) (hjq : j ≤ q.natDegree) :
    psc p q m q.natDegree j =
      (-1) ^ ((m - j) * (q.natDegree - j)) * q.leadingCoeff ^ (m - r) *
        psc q (p % q) q.natDegree r j := by
  first
  | rw [← psc_mod_left hp,
      psc_eq_sign_mul_coeff_pow_mul_of_left_degree_drop hr le_rfl hrm hjr hjq,
      psc_comm (p % q) q r q.natDegree j, coeff_natDegree]
    have hgap : m - j = (m - r) + (r - j) := by omega
    rw [hgap, add_mul, pow_add]
    ring

/-- The principal-coefficient recurrence for the signed remainder `-(p % q)`.
Negating the remainder adds the sign of its `q.natDegree - j` columns. -/
theorem _root_.Polynomial.psc_eq_sign_mul_leadingCoeff_pow_mul_psc_neg_mod {p q : K[X]} {m r j : ℕ}
    (hp : p.natDegree ≤ m)
    (hr : (p % q).natDegree ≤ r) (hrm : r ≤ m)
    (hjr : j ≤ r) (hjq : j ≤ q.natDegree) :
    psc p q m q.natDegree j =
      (-1) ^ ((m - j + 1) * (q.natDegree - j)) * q.leadingCoeff ^ (m - r) *
        psc q (-(p % q)) q.natDegree r j := by
  first
  | have hneg := psc_C_mul_right q (p % q) (-1) q.natDegree r j
    simp only [map_neg, map_one, neg_mul, one_mul] at hneg
    rw [hneg, psc_eq_sign_mul_leadingCoeff_pow_mul_psc_mod hp hr hrm hjr hjq,
      add_mul, one_mul, pow_add]
    have hsq : ((-1 : K) ^ (q.natDegree - j)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    linear_combination
      -((-1 : K) ^ ((m - j) * (q.natDegree - j)) * q.leadingCoeff ^ (m - r) *
        psc q (p % q) q.natDegree r j) * hsq

/-- Principal coefficients vanish at the indices strictly between the degree of the
remainder `p % q` and the degree of `q`. The remainder may be zero. -/
theorem _root_.Polynomial.psc_eq_zero_of_natDegree_mod_lt {p q : K[X]} {m j : ℕ}
    (hp : p.natDegree ≤ m) (hrj : (p % q).natDegree < j) (hjq : j < q.natDegree)
    (hjm : j ≤ m) :
    psc p q m q.natDegree j = 0 := by
  first
  | rw [← psc_mod_left hp,
      psc_eq_sign_mul_coeff_pow_mul_of_left_degree_drop hrj.le le_rfl hjm le_rfl hjq.le,
      psc_left_bound, coeff_eq_zero_of_natDegree_lt hrj, zero_pow (by omega), mul_zero]

/-- One step of the signed remainder sequence multiplies the signed principal coefficients by a
common factor. For indices at most a bound `r` for the remainder, the signed coefficients of
`(p, q)` are those of `(q, -(p % q))` times `(-1) ^ (m - q.natDegree).choose 2 *
q.leadingCoeff ^ (m - r)`, which does not depend on the index. -/
theorem _root_.Polynomial.signedPsc_eq_mul_signedPsc_neg_mod {p q : K[X]} {m r j : ℕ}
    (hp : p.natDegree ≤ m) (hqm : q.natDegree ≤ m) (hr : (p % q).natDegree ≤ r)
    (hrm : r ≤ m) (hjr : j ≤ r) (hjq : j ≤ q.natDegree) :
    signedPsc p q m q.natDegree j =
      (-1) ^ (m - q.natDegree).choose 2 * q.leadingCoeff ^ (m - r) *
        signedPsc q (-(p % q)) q.natDegree r j := by
  first
  | rw [signedPsc_of_le p q (le_min (hjq.trans hqm) hjq), signedPsc_of_le _ _ (le_min hjq hjr),
      psc_eq_sign_mul_leadingCoeff_pow_mul_psc_neg_mod hp hr hrm hjr hjq]
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (q.natDegree - j)
    have hmj : m - j = (m - q.natDegree) + (q.natDegree - j) := by omega
    have hexp : (m - j).choose 2 + (m - j + 1) * (q.natDegree - j) =
        (m - q.natDegree).choose 2 + (q.natDegree - j).choose 2 +
          2 * ((m - q.natDegree) * (q.natDegree - j) + t) := by
      rw [hmj, Nat.add_choose_two]
      nlinarith [ht]
    have hsign : (-1 : K) ^ (m - j).choose 2 * (-1) ^ ((m - j + 1) * (q.natDegree - j)) =
        (-1) ^ (m - q.natDegree).choose 2 * (-1) ^ (q.natDegree - j).choose 2 := by
      rw [← pow_add, hexp, pow_add, pow_add, pow_mul]
      simp
    linear_combination (q.leadingCoeff ^ (m - r) * psc q (-(p % q)) q.natDegree r j) * hsign

/-- The signed principal coefficients vanish at the indices strictly between the degree of the
remainder `p % q` and the degree of `q`. -/
theorem _root_.Polynomial.signedPsc_eq_zero_of_natDegree_mod_lt {p q : K[X]} {m j : ℕ}
    (hp : p.natDegree ≤ m) (hrj : (p % q).natDegree < j) (hjq : j < q.natDegree)
    (hjm : j ≤ m) :
    signedPsc p q m q.natDegree j = 0 := by
  first
  | rw [signedPsc_of_le p q (le_min hjm hjq.le), psc_eq_zero_of_natDegree_mod_lt hp hrj hjq hjm,
      mul_zero]

/-! ### One Euclidean step -/

/-- A Euclidean step for subresultant polynomials. Below the remainder bound `r`, the
subresultant of `(p, q)` is that of `(q, p % q)` times `± q.leadingCoeff ^ (m - r)`. -/
theorem _root_.Polynomial.subresultant_eq_C_mul_subresultant_mod {p q : K[X]} {m r j : ℕ}
    (hp : p.natDegree ≤ m) (hr : (p % q).natDegree ≤ r) (hrm : r ≤ m)
    (hj : j < min r q.natDegree) :
    subresultant p q m q.natDegree j =
      C ((-1) ^ ((m - j) * (q.natDegree - j)) * q.leadingCoeff ^ (m - r)) *
        subresultant q (p % q) q.natDegree r j := by
  first
  | rw [← subresultant_mod_left hp,
      subresultant_eq_C_sign_mul_coeff_pow_mul_of_left_degree_drop hr le_rfl hrm hj,
      subresultant_comm (p % q) q r q.natDegree j, coeff_natDegree, ← mul_assoc, ← C_mul]
    congr 2
    have hmj : m - j = (m - r) + (r - j) := by omega
    rw [hmj, add_mul, pow_add]
    ring

/-- The Euclidean step for the signed remainder `-(p % q)`, the next entry of the signed
remainder sequence. Negating the remainder adds the sign of its `q.natDegree - j` columns. -/
theorem _root_.Polynomial.subresultant_eq_C_mul_subresultant_neg_mod {p q : K[X]} {m r j : ℕ}
    (hp : p.natDegree ≤ m) (hr : (p % q).natDegree ≤ r) (hrm : r ≤ m)
    (hj : j < min r q.natDegree) :
    subresultant p q m q.natDegree j =
      C ((-1) ^ ((m - j + 1) * (q.natDegree - j)) * q.leadingCoeff ^ (m - r)) *
        subresultant q (-(p % q)) q.natDegree r j := by
  first
  | have hneg : -(p % q) = C (-1) * (p % q) := by simp
    have hsq : ((-1 : K) ^ (q.natDegree - j)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hneg, subresultant_C_mul_right, subresultant_eq_C_mul_subresultant_mod hp hr hrm hj,
      ← mul_assoc, ← C_mul, add_mul, one_mul, pow_add]
    congr 2
    linear_combination -((-1 : K) ^ ((m - j) * (q.natDegree - j)) * q.leadingCoeff ^ (m - r)) * hsq

/-! ### The degree gap -/

/-- From the degree of the remainder up to `q.natDegree - 1`, the subresultant of `(p, q)` is an
explicit multiple of the remainder `p % q`. -/
theorem _root_.Polynomial.subresultant_eq_C_mul_mod {p q : K[X]} {m j : ℕ}
    (hp : p.natDegree ≤ m) (hr : (p % q).natDegree ≤ j) (hjq : j < q.natDegree)
    (hjm : j < m) :
    subresultant p q m q.natDegree j =
      C ((-1) ^ ((m - j) * (q.natDegree - j)) * q.leadingCoeff ^ (m - j) *
        (p % q).coeff j ^ (q.natDegree - j - 1)) * (p % q) := by
  first
  | rw [← subresultant_mod_left hp, subresultant_left_bound_of_degree_drop hr le_rfl hjq hjm,
      coeff_natDegree]

/-- The subresultant at index `q.natDegree - 1` is `(-q.leadingCoeff) ^ (m + 1 - q.natDegree)`
times the remainder `p % q`. -/
theorem _root_.Polynomial.subresultant_natDegree_sub_one {p q : K[X]} {m : ℕ}
    (hp : p.natDegree ≤ m) (hq : 0 < q.natDegree) (hqm : q.natDegree ≤ m) :
    subresultant p q m q.natDegree (q.natDegree - 1) =
      C ((-q.leadingCoeff) ^ (m + 1 - q.natDegree)) * (p % q) := by
  first
  | have hm : m - (q.natDegree - 1) = m + 1 - q.natDegree := by omega
    have hq1 : q.natDegree - (q.natDegree - 1) = 1 := by omega
    rw [subresultant_eq_C_mul_mod hp (Nat.le_sub_one_of_lt (natDegree_mod_lt p hq.ne')) (by omega)
      (by omega), hm, hq1, Nat.sub_self, pow_zero, mul_one, mul_one, neg_pow q.leadingCoeff]

/-- Strictly inside the degree gap, between the degree of the remainder and
`q.natDegree - 1`, the subresultants of `(p, q)` vanish. This includes every index below
`q.natDegree - 1` when `q` divides `p`. -/
theorem _root_.Polynomial.subresultant_eq_zero_of_degree_mod_lt {p q : K[X]} {m j : ℕ}
    (hp : p.natDegree ≤ m) (hr : (p % q).degree < j) (hjq : j + 1 < q.natDegree) :
    subresultant p q m q.natDegree j = 0 := by
  first
  | by_cases hjm : j < m
    · rw [subresultant_eq_C_mul_mod hp (natDegree_le_of_degree_le hr.le) (by omega) hjm,
        coeff_eq_zero_of_degree_lt hr, zero_pow (by omega), mul_zero, C_0, zero_mul]
    · exact subresultant_eq_zero_of_min_le _ _ _ _ _ (by omega)

end Field

end TauCeti
end -- closes the original EOF section from source line 41
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/Euclidean.lean -/

/- BEGIN SOURCE: TauCeti/Data/List/Range.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Mapping along a reversed range

Lists of the form `[f (b - 1), …, f 0]`, that is `(List.range b).reverse.map f`, record
coefficient sequences from the top index down. This file peels off the top entry and collapses a
run of vanishing entries at the top into a block of zeros.

## Main results

* `List.map_reverse_range_succ`: the list `[f k, …, f 0]` begins with `f k`.
* `List.map_reverse_range_eq_replicate_append`: if `f` vanishes on `[a, b)`, then
  `[f (b - 1), …, f 0]` is `b - a` zeros followed by `[f (a - 1), …, f 0]`.
-/

public section

namespace TauCeti

/-- The list `[f k, …, f 0]` begins with `f k`. -/
theorem _root_.List.map_reverse_range_succ {α : Type*} (f : ℕ → α) (k : ℕ) :
    (List.range (k + 1)).reverse.map f = f k :: (List.range k).reverse.map f := by
  first
  | simp [List.range_succ]

/-- Mapping a function along the reversed range `[b - 1, …, 0]`, where it vanishes on
`[a, b)`, gives `b - a` zeros followed by the map along `[a - 1, …, 0]`. -/
theorem _root_.List.map_reverse_range_eq_replicate_append {α : Type*} [Zero α] (f : ℕ → α)
    {a b : ℕ} (hab : a ≤ b) (h : ∀ j, a ≤ j → j < b → f j = 0) :
    (List.range b).reverse.map f = List.replicate (b - a) 0 ++ (List.range a).reverse.map f := by
  first
  | induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hlen : b + 1 - a = (b - a) + 1 := by omega
      rw [List.map_reverse_range_succ, h b hab (by omega), ih fun j h1 h2 => h j h1 (by omega),
        hlen, List.replicate_succ, List.cons_append]

end TauCeti
end -- closes the original EOF section from source line 24
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/List/Range.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/CauchyIndex.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-! # Cauchy indices from signed subresultant coefficients

Let `p` and `q` be polynomials over an ordered real closed field with
`q.natDegree < p.natDegree = m`, and let `s_j = signedPsc p q m q.natDegree j` be their signed
principal subresultant coefficients at the actual degrees. The permanences minus variations of
the list `[s_m, …, s_0]` is the Cauchy index of `q / p` on the whole line. Applied to suitable
pairs, this computes roots and Tarski queries from signs of principal subresultant
coefficients, which are polynomials in the coefficients of the pair: the number of distinct
roots of `p` uses the pair `(p, derivative p)`, and the Tarski query of `q` at the roots of `p`
uses the pair `(p, derivative p * q % p)`.

The proof follows the signed remainder sequence `p, q, -(p % q), …`. One Euclidean step
multiplies the signed coefficients of index at most `(p % q).natDegree` by a common nonzero
constant (`Polynomial.signedPsc_eq_mul_signedPsc_neg_mod`), and the coefficients of larger
index below `q.natDegree` vanish (`Polynomial.signedPsc_eq_zero_of_natDegree_mod_lt`). On the
Cauchy-index side, the same step changes the whole-line index by the contribution of the
leading pair.

## Main declarations

* `Polynomial.cauchyIndex_univ_eq_permanencesMinusVariations_signedPsc`: the Cauchy index of
  `q / p` is permanences minus variations of the signed principal coefficients.
* `Polynomial.cauchyIndex_univ_eq_permanencesMinusVariations_signedPsc_mod`: the same for an
  arbitrary numerator, reduced modulo `p`.
* `Polynomial.tarskiQuery_eq_permanencesMinusVariations_signedPsc`,
  `Polynomial.card_roots_toFinset_eq_permanencesMinusVariations_signedPsc`: Tarski queries and
  the number of distinct roots from principal coefficients.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Chapter 4 (signed subresultants and the Cauchy index).
-/

public section

namespace TauCeti

open _root_.Polynomial Set SignType

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The leading pair `[s_m, 0, …, 0, s_n]` contributes the sign of `p * q` at infinity when
the degrees have opposite parities. -/
private theorem permanencesMinusVariations_signedPsc_eq_add {p q : K[X]} (hq : q ≠ 0)
    (h : q.natDegree < p.natDegree) :
    ((List.range (p.natDegree + 1)).reverse.map
        (signedPsc p q p.natDegree q.natDegree)).permanencesMinusVariations =
      (if Odd (p.natDegree + q.natDegree) then
        (sign p.leadingCoeff : ℤ) * sign q.leadingCoeff else 0) +
      ((List.range (q.natDegree + 1)).reverse.map
        (signedPsc p q p.natDegree q.natDegree)).permanencesMinusVariations := by
  first
  | set m := p.natDegree with hm
    set n := q.natDegree with hn
    set s := signedPsc p q m n
    have hq' : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
    have hpn : ¬ p.natDegree ≤ n := by omega
    have hqm : q.natDegree ≤ m := by omega
    have hsm : s m = p.leadingCoeff := by simp [s, hm, hpn]
    have hsn : s n = (-1) ^ (m - n).choose 2 * q.leadingCoeff ^ (m - n) := by simp [s, hn, hqm]
    have hsn0 : s n ≠ 0 := by simp [hsn, hq']
    rw [List.map_reverse_range_succ,
      List.map_reverse_range_eq_replicate_append s (a := n + 1) (b := m) h fun j hj hjm => by
        have hmin : min m n < j := by omega
        have hjn : j ≠ n := by omega
        simp [s, signedPsc_of_lt p q hmin, hjm.ne, hjn],
      List.map_reverse_range_succ, List.permanencesMinusVariations_cons_replicate_zero_append hsn0]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, m - n = k + 1 := ⟨m - n - 1, by omega⟩
    have hk' : m - (n + 1) = k := by omega
    have hodd : Odd (m + n) ↔ Even k := by
      simp only [Nat.odd_iff, Nat.even_iff]
      omega
    rw [hk']
    by_cases hke : Even k
    · simp only [hke, hodd.2 hke, ↓reduceIte, hsm, hsn, hk]
      have hc : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
      simp only [sign_mul, sign_pow, Left.sign_neg, sign_one,
        SignType.pow_even _ hke (sign_ne_zero.mpr hq'),
        hc, pow_add, SignType.coe_mul, SignType.coe_pow, SignType.coe_neg, SignType.coe_one]
      rw [hke.neg_one_pow]
      have h2 : ((-1 : ℤ) ^ k.choose 2) * (-1) ^ k.choose 2 = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (sign p.leadingCoeff * sign q.leadingCoeff : ℤ) * h2
    · simp only [hke, mt hodd.1 hke, ↓reduceIte]

/-- After the leading entry, the signed coefficients of `(p, q)` and of `(q, -(p % q))` have the
same permanences minus variations. -/
private theorem permanencesMinusVariations_signedPsc_neg_mod {p q : K[X]}
    (h : q.natDegree < p.natDegree) (hn : q.natDegree ≠ 0) :
    ((List.range (q.natDegree + 1)).reverse.map
        (signedPsc p q p.natDegree q.natDegree)).permanencesMinusVariations =
      ((List.range (q.natDegree + 1)).reverse.map (signedPsc q (-(p % q)) q.natDegree
        (-(p % q)).natDegree)).permanencesMinusVariations := by
  first
  | set m := p.natDegree
    set n := q.natDegree with hn'
    set ρ := (-(p % q)).natDegree with hρ'
    have hq : q ≠ 0 := by rintro rfl; simp [n] at hn
    have hq' : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
    have hρr : (p % q).natDegree = ρ := (natDegree_neg _).symm
    have hρ : ρ < n := hρr ▸ natDegree_mod_lt p hn
    set s := signedPsc p q m n
    set t := signedPsc q (-(p % q)) n ρ
    set c : K := (-1) ^ (m - n).choose 2 * q.leadingCoeff ^ (m - ρ) with hcdef
    have hc : c ≠ 0 := by simp [c, hq']
    -- Below the remainder degree the two coefficient lists are proportional.
    have hst : (List.range (ρ + 1)).reverse.map s =
        ((List.range (ρ + 1)).reverse.map t).map (c * ·) := by
      simp only [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      have hj : j ≤ ρ := by
        rw [List.mem_reverse, List.mem_range] at hj
        omega
      exact signedPsc_eq_mul_signedPsc_neg_mod le_rfl h.le hρr.le (by omega) hj (by omega)
    have hqm : q.natDegree ≤ m := by omega
    have hqρ : ¬ q.natDegree ≤ ρ := by omega
    have hsn : s n = (-1) ^ (m - n).choose 2 * q.leadingCoeff ^ (m - n) := by simp [s, hn', hqm]
    have htn : t n = q.leadingCoeff := by simp [t, hn', hqρ]
    have htρ : t ρ = (-1) ^ (n - ρ).choose 2 * (-(p % q)).coeff ρ ^ (n - ρ) := by
      simp [t, hρ.le]
    rw [List.map_reverse_range_succ s n,
      List.map_reverse_range_eq_replicate_append s (a := ρ + 1) (b := n) hρ fun j hj hjn =>
        signedPsc_eq_zero_of_natDegree_mod_lt le_rfl (by omega) hjn (by omega), hst,
      List.map_reverse_range_succ t n,
      List.map_reverse_range_eq_replicate_append t (a := ρ + 1) (b := n) hρ fun j hj hjn => by
        have hmin : min n ρ < j := by omega
        have hjρ : j ≠ ρ := by omega
        simp [t, signedPsc_of_lt q _ hmin, hjn.ne, hjρ],
      htn, List.map_reverse_range_succ t ρ]
    by_cases hr : p % q = 0
    · -- A zero remainder leaves no nonzero entry after the first one.
      have hρ0 : ρ = 0 := by simp [ρ, hr]
      have hnρ : n - ρ ≠ 0 := by omega
      have ht0 : t ρ = 0 := by simp [htρ, hr, hnρ]
      rw [hρ0] at ht0
      simp [ht0, hρ0, ← List.replicate_succ']
    · have hlc : (-(p % q)).coeff ρ ≠ 0 := by
        rw [hρ', coeff_natDegree]
        simpa using hr
      have htρ0 : t ρ ≠ 0 := by
        rw [htρ]
        exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hlc)
      rw [List.map_cons, List.permanencesMinusVariations_cons_replicate_zero_append
          (mul_ne_zero hc htρ0), ← List.map_cons, List.permanencesMinusVariations_map_mul_left hc,
        List.permanencesMinusVariations_cons_replicate_zero_append htρ0]
      congr 1
      split_ifs with hk
      · -- Across an even gap, `s n * c` has the sign of `q.leadingCoeff ^ (odd)`.
        have hodd : Odd ((m - n) + (m - ρ)) := by
          obtain ⟨i, hi⟩ := hk
          exact ⟨m - n + i, by omega⟩
        have h1 : ((-1 : K) ^ (m - n).choose 2) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]
          simp
        have hprod : (-1) ^ (m - n).choose 2 * q.leadingCoeff ^ (m - n) *
            ((-1) ^ (m - n).choose 2 * q.leadingCoeff ^ (m - ρ)) =
              q.leadingCoeff ^ ((m - n) + (m - ρ)) := by
          linear_combination (q.leadingCoeff ^ (m - n) * q.leadingCoeff ^ (m - ρ)) * h1
        have key : (sign (s n) : ℤ) * sign c = sign q.leadingCoeff := by
          rw [← SignType.coe_mul, ← sign_mul, hsn, hcdef, hprod]
          simp [sign_pow, SignType.pow_odd _ hodd]
        simp only [sign_mul, SignType.coe_mul]
        linear_combination ((-1) ^ (n - (ρ + 1)).choose 2 * (sign (t ρ) : ℤ)) * key
      · rfl

end Ordered

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Cauchy index by signed subresultants.** For `q.natDegree < p.natDegree = m`, the
whole-line Cauchy index of `q / p` is the permanences minus variations of the signed principal
subresultant coefficients `[s_m, …, s_0]` of `p` and `q` at their actual degrees. The numerator
may be zero, and `p` and `q` may have common factors and multiple roots. -/
theorem _root_.Polynomial.cauchyIndex_univ_eq_permanencesMinusVariations_signedPsc {p q : R[X]}
    (h : q.natDegree < p.natDegree) :
    cauchyIndex p q univ =
      ((List.range (p.natDegree + 1)).reverse.map
        (signedPsc p q p.natDegree q.natDegree)).permanencesMinusVariations := by
  first
  | induction hn : q.natDegree using Nat.strong_induction_on generalizing p q with
    | _ n ih =>
    subst hn
    by_cases hq : q = 0
    · -- Only the leading entry `p.leadingCoeff` is nonzero.
      subst hq
      rw [cauchyIndex_zero_right, List.map_reverse_range_succ,
        List.map_reverse_range_eq_replicate_append _ (Nat.zero_le _) fun j _ hj => ?_]
      · simp
      · rcases eq_or_ne j 0 with rfl | hj0
        · exact signedPsc_zero_right p (by simp) (by simpa using h)
        · rw [signedPsc_of_lt _ _ (by simp only [natDegree_zero]; omega)]
          simp [hj.ne, hj0]
    have hp : p ≠ 0 := by rintro rfl; simp at h
    rw [cauchyIndex_univ_eq_add_cauchyIndex_neg_mod hp hq,
      permanencesMinusVariations_signedPsc_eq_add hq h]
    congr 1
    by_cases hn : q.natDegree = 0
    · -- A constant `q` has no poles, and the remaining list is a singleton.
      have hq0 : cauchyIndex q (-(p % q)) univ = 0 := by
        rw [eq_C_of_natDegree_eq_zero hn, cauchyIndex_C]
      rw [hq0, hn]
      simp
    rw [permanencesMinusVariations_signedPsc_neg_mod h hn]
    have hr : (-(p % q)).natDegree < q.natDegree := by
      rw [natDegree_neg]
      exact natDegree_mod_lt p hn
    exact ih _ hr hr rfl

/-- **Cauchy index by signed subresultants, general numerator.** Reducing `q` modulo `p` does not
change the Cauchy index of `q / p`, so it is the permanences minus variations of the signed
principal subresultant coefficients of `p` and `q % p`. For constant `p` both sides vanish. -/
theorem _root_.Polynomial.cauchyIndex_univ_eq_permanencesMinusVariations_signedPsc_mod
    (p q : R[X]) :
    cauchyIndex p q univ =
      ((List.range (p.natDegree + 1)).reverse.map
        (signedPsc p (q % p) p.natDegree (q % p).natDegree)).permanencesMinusVariations := by
  first
  | rcases eq_or_ne p.natDegree 0 with hp | hp
    · rw [eq_C_of_natDegree_eq_zero hp, cauchyIndex_C, natDegree_C]
      simp
    rw [← cauchyIndex_mod]
    exact cauchyIndex_univ_eq_permanencesMinusVariations_signedPsc (natDegree_mod_lt q hp)

/-- The Tarski query of `q` at the roots of `p` is the permanences minus variations of the signed
principal subresultant coefficients of `p` and `p' * q % p`. -/
theorem _root_.Polynomial.tarskiQuery_eq_permanencesMinusVariations_signedPsc (p q : R[X]) :
    tarskiQuery p q =
      ((List.range (p.natDegree + 1)).reverse.map
        (signedPsc p (derivative p * q % p) p.natDegree
          (derivative p * q % p).natDegree)).permanencesMinusVariations := by
  first
  | rw [← cauchyIndex_derivative_mul_univ,
      cauchyIndex_univ_eq_permanencesMinusVariations_signedPsc_mod]

/-- The number of distinct roots of `p` is the permanences minus variations of the signed
principal subresultant coefficients of `p` and its derivative. -/
theorem _root_.Polynomial.card_roots_toFinset_eq_permanencesMinusVariations_signedPsc
    (p : R[X]) :
    (p.roots.toFinset.card : ℤ) =
      ((List.range (p.natDegree + 1)).reverse.map
        (signedPsc p (derivative p) p.natDegree
          (derivative p).natDegree)).permanencesMinusVariations := by
  first
  | classical
    rcases eq_or_ne p.natDegree 0 with hp | hp
    · rw [eq_C_of_natDegree_eq_zero hp]
      simp
    rw [← cauchyIndex_univ_eq_permanencesMinusVariations_signedPsc
      (natDegree_derivative_lt hp), cauchyIndex_derivative]
    simp

end TauCeti
end -- closes the original EOF section from source line 48
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/CauchyIndex.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/RootCount.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Root counts of polynomial families are semialgebraic

A polynomial `P : (MvPolynomial σ R)[X]` is a family of univariate polynomials
`P.map (MvPolynomial.eval x)` parametrized by `x : σ → R`. This file shows that the number of
distinct roots of the specialized polynomial, and the number of its distinct roots below a point
`t = T(x)` given by a polynomial `T`, are described by finitely many polynomial sign conditions on
the parameters. So the sets of parameters with a prescribed count are semialgebraic. In the
cylinder coordinates of `TauCeti.cylinder`, this describes, without any projection, the loci of a
family over `R ^ n` where the distinguished coordinate is a root, respectively not a root, with a
prescribed number of roots below it. Over base points where the family does not specialize to zero,
these are the graph of the `i`-th distinct root and the `j`-th sector, where the sectors are counted
from below and include the two unbounded outer sectors.

The specialized degree is described by the vanishing of the coefficients of `P`. Where it equals
`d`, the specialization is the specialization of the reductum of `P` below `d + 1`, and the formal
bounds `d` and `d - 1` of this reductum and its derivative are the actual degrees there. Their
signed principal subresultant coefficients are polynomials in the parameters, and the number of
distinct roots is the permanences minus variations of their values
(`Polynomial.card_roots_toFinset_eq_permanencesMinusVariations_signedPsc`). Roots below `t` are
counted as roots of `p.comp (C t - X ^ 2)` (`Polynomial.card_roots_toFinset_comp_C_sub_X_sq`),
whose coefficients are again polynomials in the parameters.

Zero specializations, whose zero set is the whole line, are separated explicitly. By convention
their `Polynomial.roots` is empty, so they lie in the sets with count zero.

## Main declarations

* `TauCeti.isSemialgebraic_setOf_map_eval_eq_zero`,
  `TauCeti.isSemialgebraic_setOf_natDegree_map_eval_eq`: the parameters with a zero specialization,
  and with a prescribed specialized degree.
* `TauCeti.isSemialgebraic_setOf_card_roots_map_eval`: the parameters whose specialization has a
  prescribed number of distinct roots.
* `TauCeti.isSemialgebraic_setOf_card_roots_map_eval_lt`: the parameters whose specialization has a
  prescribed number of distinct roots below `T(x)`.
* `TauCeti.isSemialgebraic_setOf_mem_roots_card_roots_lt_and_eval_eq`: equality of a polynomial
  threshold with the distinct root of a prescribed zero-based index.
* `TauCeti.isSemialgebraic_setOf_isRoot_card_roots_lt`,
  `TauCeti.isSemialgebraic_setOf_not_isRoot_card_roots_lt`: the root locus with `i` roots below
  and the non-root locus with `j` roots below of a family over `R ^ n`, as subsets of
  `R ^ (n + 1)`. Over nonzero fibers these are the graph of the `i`-th root and the `j`-th sector.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Chapters 4 and 10 (root counting by signed subresultants and uniform sign
descriptions).
-/

public section

open Polynomial Set

namespace TauCeti

section CommRing

variable {σ R : Type*} [CommRing R] [LinearOrder R]

/-- The parameters at which a polynomial family specializes to zero form a semialgebraic set. -/
theorem isSemialgebraic_setOf_map_eval_eq_zero (P : (MvPolynomial σ R)[X]) :
    IsSemialgebraic {x : σ → R | P.map (MvPolynomial.eval x) = 0} := by
  first
  | simpa [Polynomial.ext_iff] using isSemialgebraic_setOf_forall_coeff_eq_zero P univ

/-- The parameters at which the specialization of a polynomial family has degree at most `d` form
a semialgebraic set. -/
theorem isSemialgebraic_setOf_natDegree_map_eval_le (P : (MvPolynomial σ R)[X]) (d : ℕ) :
    IsSemialgebraic {x : σ → R | (P.map (MvPolynomial.eval x)).natDegree ≤ d} := by
  first
  | simpa [natDegree_le_iff_coeff_eq_zero] using isSemialgebraic_setOf_forall_coeff_eq_zero P (Ioi d)

/-- The parameters at which the specialization of a polynomial family has degree exactly `d` form
a semialgebraic set. The zero specializations have degree `0`. -/
theorem isSemialgebraic_setOf_natDegree_map_eval_eq (P : (MvPolynomial σ R)[X]) (d : ℕ) :
    IsSemialgebraic {x : σ → R | (P.map (MvPolynomial.eval x)).natDegree = d} := by
  first
  | cases d with
    | zero => simpa using isSemialgebraic_setOf_natDegree_map_eval_le P 0
    | succ d =>
      convert (isSemialgebraic_setOf_natDegree_map_eval_le P (d + 1)).sdiff
        (isSemialgebraic_setOf_natDegree_map_eval_le P d) using 1
      ext x
      simp only [mem_ofPred_eq, mem_sdiff]
      omega

end CommRing

section RealClosed

variable {σ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Uniform root count.** The parameters at which the specialization of a polynomial family has
exactly `k` distinct roots form a semialgebraic set. A zero specialization has no roots in
`Polynomial.roots`, so it counts towards `k = 0`; the zero specializations themselves form the
semialgebraic set of `TauCeti.isSemialgebraic_setOf_map_eval_eq_zero`. -/
theorem isSemialgebraic_setOf_card_roots_map_eval (P : (MvPolynomial σ R)[X]) (k : ℕ) :
    IsSemialgebraic {x : σ → R | (P.map (MvPolynomial.eval x)).roots.toFinset.card = k} := by
  first
    -- The signed principal subresultant coefficients of the reductum below `d + 1` and its
    -- derivative, at the formal degrees `d` and `d - 1`.
  | set s : ℕ → ℕ → MvPolynomial σ R := fun d =>
      signedPsc (P.reductum (d + 1)) (derivative (P.reductum (d + 1))) d (d - 1)
    have hcount (x : σ → R) {d : ℕ} (hd : (P.map (MvPolynomial.eval x)).natDegree = d) :
        ((P.map (MvPolynomial.eval x)).roots.toFinset.card : ℤ) =
          (((List.range (d + 1)).reverse.map (s d)).map
            (MvPolynomial.eval x)).permanencesMinusVariations := by
      rw [card_roots_toFinset_eq_permanencesMinusVariations_signedPsc, natDegree_derivative, hd]
      have hP : P.map (MvPolynomial.eval x) = (P.reductum (d + 1)).map (MvPolynomial.eval x) := by
        rw [← hd, map_reductum_natDegree_map_add_one]
      have hs : signedPsc ((P.reductum (d + 1)).map (MvPolynomial.eval x))
          ((derivative (P.reductum (d + 1))).map (MvPolynomial.eval x)) d (d - 1) =
            fun j => MvPolynomial.eval x (s d j) :=
        funext fun j => signedPsc_map_map _ _ _ _ _ _
      rw [hP, derivative_map, hs, List.map_map, Function.comp_def]
    have : {x : σ → R | (P.map (MvPolynomial.eval x)).roots.toFinset.card = k} =
        ⋃ d ∈ Iic P.natDegree, {x | (P.map (MvPolynomial.eval x)).natDegree = d} ∩
          {x | (((List.range (d + 1)).reverse.map (s d)).map
            (MvPolynomial.eval x)).permanencesMinusVariations = k} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Iic, exists_prop]
      constructor
      · intro h
        refine ⟨_, natDegree_map_le, rfl, ?_⟩
        rw [← hcount x rfl, h]
      · rintro ⟨d, -, hd, h⟩
        exact_mod_cast (hcount x hd).trans h
    rw [this]
    exact .biUnion (finite_Iic _) fun d _ => (isSemialgebraic_setOf_natDegree_map_eval_eq P d).inter
      (isSemialgebraic_setOf_permanencesMinusVariations_eval _ _)

/-- **Uniform count of the roots below a point.** For polynomials `P` and `T`, the parameters `x`
at which the specialization of `P` has exactly `k` distinct roots below `T(x)` form a semialgebraic
set. A zero specialization has no roots in `Polynomial.roots`, so it counts towards `k = 0`. -/
theorem isSemialgebraic_setOf_card_roots_map_eval_lt (P : (MvPolynomial σ R)[X])
    (T : MvPolynomial σ R) (k : ℕ) :
    IsSemialgebraic
      {x : σ → R | {r ∈ (P.map (MvPolynomial.eval x)).roots.toFinset |
        r < MvPolynomial.eval x T}.card = k} := by
  first
  | classical
    -- The roots of the specialization below `T(x)` are counted by the roots of the specialization
    -- of `P.comp (C T - X ^ 2)` and by whether `T(x)` is itself a root.
    set Q := P.comp (C T - X ^ 2)
    have hQ (x : σ → R) : Q.map (MvPolynomial.eval x) =
        (P.map (MvPolynomial.eval x)).comp (C (MvPolynomial.eval x T) - X ^ 2) := by
      simp [Q, Polynomial.map_comp]
    -- Zero specializations count towards `k = 0` only; elsewhere the count is read off from the
    -- root count of the specialization of `Q` and whether `T(x)` is a root.
    have : {x : σ → R | {r ∈ (P.map (MvPolynomial.eval x)).roots.toFinset |
          r < MvPolynomial.eval x T}.card = k} =
        {x | P.map (MvPolynomial.eval x) = 0 ∧ k = 0} ∪
          {x | P.map (MvPolynomial.eval x) = 0}ᶜ ∩
            ({x | MvPolynomial.eval x (P.eval T) = 0} ∩
                {x | (Q.map (MvPolynomial.eval x)).roots.toFinset.card = 2 * k + 1} ∪
              {x | MvPolynomial.eval x (P.eval T) ≠ 0} ∩
                {x | (Q.map (MvPolynomial.eval x)).roots.toFinset.card = 2 * k}) := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
      by_cases h0 : P.map (MvPolynomial.eval x) = 0
      · simp [h0, eq_comm]
      have hroot : (P.map (MvPolynomial.eval x)).IsRoot (MvPolynomial.eval x T) ↔
          MvPolynomial.eval x (P.eval T) = 0 := by
        rw [IsRoot.def, eval_map_apply]
      rw [hQ, card_roots_toFinset_comp_C_sub_X_sq h0]
      by_cases hr : MvPolynomial.eval x (P.eval T) = 0
      · simp only [h0, hr, hroot.mpr hr, ↓reduceIte, false_and, false_or, not_false_eq_true,
          true_and, ne_eq, not_true_eq_false, or_false]
        omega
      · simp only [h0, hr, mt hroot.mp hr, ↓reduceIte, false_and, false_or, not_false_eq_true,
          true_and, ne_eq]
        omega
    have hZ := isSemialgebraic_setOf_map_eval_eq_zero P
    rw [this]
    refine .union ?_ (hZ.compl.inter
      (((isSemialgebraic_eval_eq_zero _).inter (isSemialgebraic_setOf_card_roots_map_eval Q _)).union
        ((isSemialgebraic_eval_ne_zero _).inter (isSemialgebraic_setOf_card_roots_map_eval Q _))))
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using hZ
    · simp [hk]

/-- **Equality with the `i`-th distinct root.** For polynomials `P` and `T`, the parameters `x` at
which `P.map (MvPolynomial.eval x)` has an `i`-th distinct root `r` (with `i` distinct roots
strictly below `r`, so `i = 0` is the smallest root) and `MvPolynomial.eval x T = r` form a
semialgebraic set. -/
theorem isSemialgebraic_setOf_mem_roots_card_roots_lt_and_eval_eq
    (P : (MvPolynomial σ R)[X]) (T : MvPolynomial σ R) (i : ℕ) :
    IsSemialgebraic {x : σ → R | ∃ r ∈ (P.map (MvPolynomial.eval x)).roots.toFinset,
      {z ∈ (P.map (MvPolynomial.eval x)).roots.toFinset | z < r}.card = i ∧
        MvPolynomial.eval x T = r} := by
  first
  | convert (isSemialgebraic_setOf_map_eval_eq_zero P).compl.inter
      ((isSemialgebraic_eval_eq_zero (P.eval T)).inter
        (isSemialgebraic_setOf_card_roots_map_eval_lt P T i)) using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, ← eval_map_apply,
      Multiset.mem_toFinset, Polynomial.mem_roots', IsRoot.def]
    exact ⟨fun ⟨r, ⟨hp, hr⟩, hcard, h⟩ => h ▸ ⟨hp, hr, hcard⟩,
      fun ⟨hp, hr, hcard⟩ => ⟨_, ⟨hp, hr⟩, hcard, rfl⟩⟩

/-! ### Roots and sectors in cylinder coordinates

A family `P : (MvPolynomial (Fin n) R)[X]` over `R ^ n` has its root graphs and sectors in
`R ^ (n + 1)`, with the distinguished coordinate `0` as for `TauCeti.cylinder`. Over a base point
where the specialization at `Fin.tail y` is nonzero, a point `y` lies on the graph of the `i`-th
distinct root of `P` (counted from `0`) when `y 0` is a root with exactly `i` roots below it, and in
the `j`-th sector when `y 0` is not a root and has exactly `j` roots below it. The sectors are
counted from below: sector `0` lies below the smallest root, the last one above the largest root,
and over a fiber without roots sector `0` is the whole fiber. Over a base point where `P`
specializes to zero, the root predicate holds on the whole fiber for `i = 0` and nowhere else, and
the non-root predicate holds nowhere. -/

variable {n : ℕ}

/-- **The root locus with `i` roots below.** The points of `R ^ (n + 1)` whose coordinate `0` is a
root of the specialization of `P` at the remaining coordinates, with exactly `i` distinct roots
below it, form a semialgebraic set. Over a base point where `P` does not specialize to zero, this is
the graph of the `i`-th distinct root (counted from `0`). Over a base point where `P` specializes to
zero, it is the whole fiber for `i = 0` and empty otherwise. -/
theorem isSemialgebraic_setOf_isRoot_card_roots_lt (P : (MvPolynomial (Fin n) R)[X]) (i : ℕ) :
    IsSemialgebraic {y : Fin (n + 1) → R | (P.map (MvPolynomial.eval (Fin.tail y))).IsRoot (y 0) ∧
      {r ∈ (P.map (MvPolynomial.eval (Fin.tail y))).roots.toFinset | r < y 0}.card = i} := by
  first
    -- The family over `R ^ (n + 1)` whose specialization at `y` is that of `P` at `Fin.tail y`.
  | set Q := P.map (MvPolynomial.rename (R := R) Fin.succ).toRingHom
    convert (isSemialgebraic_eval_eq_zero (Q.eval (MvPolynomial.X 0))).inter
      (isSemialgebraic_setOf_card_roots_map_eval_lt Q (MvPolynomial.X 0) i) using 1
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, IsRoot.def, ← eval_map_apply, Q, map_eval_map_rename,
      MvPolynomial.eval_X, Fin.tail_def, Function.comp_def]

/-- **The non-root locus with `j` roots below.** The points of `R ^ (n + 1)` whose coordinate `0`
is not a root of the specialization of `P` at the remaining coordinates, with exactly `j` distinct
roots below it, form a semialgebraic set. Over a base point where `P` does not specialize to zero,
this is the `j`-th sector counted from below, including the unbounded sectors below the smallest
and above the largest root. Over a base point where `P` specializes to zero there are no such
points. -/
theorem isSemialgebraic_setOf_not_isRoot_card_roots_lt (P : (MvPolynomial (Fin n) R)[X])
    (j : ℕ) :
    IsSemialgebraic {y : Fin (n + 1) → R |
      ¬ (P.map (MvPolynomial.eval (Fin.tail y))).IsRoot (y 0) ∧
      {r ∈ (P.map (MvPolynomial.eval (Fin.tail y))).roots.toFinset | r < y 0}.card = j} := by
  first
    -- The family over `R ^ (n + 1)` whose specialization at `y` is that of `P` at `Fin.tail y`.
  | set Q := P.map (MvPolynomial.rename (R := R) Fin.succ).toRingHom
    convert (isSemialgebraic_eval_ne_zero (Q.eval (MvPolynomial.X 0))).inter
      (isSemialgebraic_setOf_card_roots_map_eval_lt Q (MvPolynomial.X 0) j) using 1
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, IsRoot.def, ← eval_map_apply, Q, map_eval_map_rename,
      MvPolynomial.eval_X, Fin.tail_def, Function.comp_def]

end RealClosed

end TauCeti
end -- closes the original EOF section from source line 64
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/RootCount.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/SharedRoots.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Semialgebraic descriptions of shared roots

The shared roots of a finite polynomial family are the union of the distinct roots of its
nonzero specializations. Their number, and their number below a polynomial threshold, have
finite polynomial sign descriptions. In cylinder coordinates this gives the graph of each
ordered shared root and every complementary sector, including the two unbounded sectors.

At each parameter, only the active (nonzero) specializations enter the product. Stratifying
by this active subfamily reduces the descriptions to the uniform single-polynomial root
formulas. No closure under projection, constancy of degrees, or continuity of roots is needed.
Repeated roots and roots shared by several members are counted once. A nullified member is
omitted: its entire zero set is not part of the finite shared root set. When all members are
nullified, or the family is empty, the shared root set is empty and sector zero is the whole
fiber.

## References

S. Basu, R. Pollack, and M.-F. Roy,
*Algorithms in Real Algebraic Geometry*, second edition, Chapters 10 and 11
(uniform sign descriptions and the roots of an active polynomial family).
-/

public section

open Polynomial Set TauCeti

namespace Finset

variable {σ R : Type*}

section Domain

variable [CommRing R] [IsDomain R] [LinearOrder R]

/-- Membership in the shared distinct root set at a polynomial threshold is semialgebraic.
Zero specializations are omitted, rather than contributing their entire zero set. -/
theorem isSemialgebraic_setOf_mem_biUnion_roots_map_eval
    (F : Finset (MvPolynomial σ R)[X]) (T : MvPolynomial σ R) :
    IsSemialgebraic {x : σ → R |
      MvPolynomial.eval x T ∈ F.biUnion fun P => (P.map (MvPolynomial.eval x)).roots.toFinset} := by
  first
  | classical
    have h : {x : σ → R |
        MvPolynomial.eval x T ∈ F.biUnion fun P => (P.map (MvPolynomial.eval x)).roots.toFinset} =
        ⋃ P ∈ F, {x | P.map (MvPolynomial.eval x) ≠ 0} ∩
          {x | MvPolynomial.eval x (P.eval T) = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_biUnion, Multiset.mem_toFinset, mem_roots', IsRoot.def,
        eval_map_apply, mem_iUnion, mem_inter_iff, exists_prop]
    rw [h]
    exact .biUnion F.finite_toSet fun P _ =>
      (isSemialgebraic_setOf_map_eval_eq_zero P).compl.inter (isSemialgebraic_eval_eq_zero _)

/-- Reduce a condition on shared roots to conditions on the products of the active subfamilies.
This helper keeps the finite stratification common to the total and below-threshold counts. -/
private theorem isSemialgebraic_setOf_biUnion_roots_map_eval
    (F : Finset (MvPolynomial σ R)[X]) (φ : (σ → R) → Finset R → Prop)
    (hφ : ∀ Q : (MvPolynomial σ R)[X],
      IsSemialgebraic {x | φ x (Q.map (MvPolynomial.eval x)).roots.toFinset}) :
    IsSemialgebraic {x | φ x (F.biUnion fun P =>
      (P.map (MvPolynomial.eval x)).roots.toFinset)} := by
  first
  | classical
    let active := fun (A : Finset (MvPolynomial σ R)[X]) =>
      {x : σ → R | ∀ P ∈ F, P ∈ A ↔ P.map (MvPolynomial.eval x) ≠ 0}
    have hactive (A : Finset (MvPolynomial σ R)[X]) : IsSemialgebraic (active A) := by
      have hP (P : (MvPolynomial σ R)[X]) :
          IsSemialgebraic {x : σ → R | P ∈ A ↔ P.map (MvPolynomial.eval x) ≠ 0} := by
        by_cases hPA : P ∈ A
        · simpa only [hPA, true_iff, compl_ofPred] using
            (isSemialgebraic_setOf_map_eval_eq_zero P).compl
        · simpa only [hPA, false_iff, not_not] using isSemialgebraic_setOf_map_eval_eq_zero P
      simpa only [active, ofPred_forall, Finset.mem_coe] using
        IsSemialgebraic.biInter F.finite_toSet (fun P _ => hP P)
    have hroots (A : Finset (MvPolynomial σ R)[X]) (hA : A ⊆ F) (x : σ → R)
        (hx : x ∈ active A) :
        ((∏ P ∈ A, P).map (MvPolynomial.eval x)).roots.toFinset =
          F.biUnion fun P => (P.map (MvPolynomial.eval x)).roots.toFinset := by
      have hne : ∀ P ∈ A, P.map (MvPolynomial.eval x) ≠ 0 :=
        fun P hP => (hx P (hA hP)).mp hP
      rw [Polynomial.map_prod, roots_prod _ _ (prod_ne_zero_iff.mpr hne), bind_toFinset,
        A.val_toFinset]
      ext r
      simp only [mem_biUnion, Multiset.mem_toFinset]
      constructor
      · rintro ⟨P, hP, hr⟩
        exact ⟨P, hA hP, hr⟩
      · rintro ⟨P, hP, hr⟩
        exact ⟨P, (hx P hP).mpr (ne_zero_of_mem_roots hr), hr⟩
    have h : {x | φ x (F.biUnion fun P => (P.map (MvPolynomial.eval x)).roots.toFinset)} =
        ⋃ A ∈ F.powerset, active A ∩
          {x | φ x ((∏ P ∈ A, P).map (MvPolynomial.eval x)).roots.toFinset} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_powerset]
      constructor
      · intro hx
        let A := F.filter fun P => P.map (MvPolynomial.eval x) ≠ 0
        have hxA : x ∈ active A := by
          intro P hP
          simp only [A, mem_filter, hP, true_and]
        exact ⟨A, filter_subset _ _, hxA, by rw [hroots A (filter_subset _ _) x hxA]; exact hx⟩
      · rintro ⟨A, hA, hxA, hx⟩
        rwa [hroots A hA x hxA] at hx
    rw [h]
    exact .biUnion F.powerset.finite_toSet fun A _ => (hactive A).inter (hφ _)

end Domain

section RealClosed

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- The number of shared distinct roots is semialgebraic in the parameters, even when members
are nullified or their degrees drop. An empty active subfamily has count zero. -/
theorem isSemialgebraic_setOf_card_biUnion_roots_map_eval
    (F : Finset (MvPolynomial σ R)[X]) (k : ℕ) :
    IsSemialgebraic {x : σ → R |
      (F.biUnion fun P => (P.map (MvPolynomial.eval x)).roots.toFinset).card = k} := by
  first
  | classical
    exact isSemialgebraic_setOf_biUnion_roots_map_eval F (fun _ s => s.card = k)
      (fun Q => isSemialgebraic_setOf_card_roots_map_eval Q k)

/-- The number of shared distinct roots strictly below a polynomial threshold is semialgebraic.
The strict inequality includes the case where the threshold is itself a shared root. -/
theorem isSemialgebraic_setOf_card_biUnion_roots_map_eval_lt
    (F : Finset (MvPolynomial σ R)[X]) (T : MvPolynomial σ R) (k : ℕ) :
    IsSemialgebraic {x : σ → R |
      {r ∈ F.biUnion (fun P => (P.map (MvPolynomial.eval x)).roots.toFinset) |
        r < MvPolynomial.eval x T}.card = k} := by
  first
  | classical
    exact isSemialgebraic_setOf_biUnion_roots_map_eval F
      (fun x s => (s.filter fun r => r < MvPolynomial.eval x T).card = k)
      (fun Q => isSemialgebraic_setOf_card_roots_map_eval_lt Q T k)

variable {n : ℕ}

/-- The graph of the `i`th ordered shared distinct root, counted from zero, is semialgebraic
in cylinder coordinates. Where fewer than `i + 1` shared roots exist the fiber is empty. -/
theorem isSemialgebraic_setOf_mem_biUnion_roots_card_lt
    (F : Finset (MvPolynomial (Fin n) R)[X]) (i : ℕ) :
    IsSemialgebraic {y : Fin (n + 1) → R |
      y 0 ∈ F.biUnion (fun P => (P.map (MvPolynomial.eval (Fin.tail y))).roots.toFinset) ∧
      {r ∈ F.biUnion (fun P => (P.map (MvPolynomial.eval (Fin.tail y))).roots.toFinset) |
        r < y 0}.card = i} := by
  first
  | classical
    let G := F.image fun P => P.map (MvPolynomial.rename (R := R) Fin.succ).toRingHom
    convert (G.isSemialgebraic_setOf_mem_biUnion_roots_map_eval (MvPolynomial.X 0)).inter
      (G.isSemialgebraic_setOf_card_biUnion_roots_map_eval_lt (MvPolynomial.X 0) i) using 1
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, G, image_biUnion, map_eval_map_rename,
      MvPolynomial.eval_X, Fin.tail_def, Function.comp_def]

/-- The locus of the `j`th shared-root sector, counted from below, is semialgebraic.
Sector zero is the whole fiber if no active member has a root. -/
theorem isSemialgebraic_setOf_notMem_biUnion_roots_card_lt
    (F : Finset (MvPolynomial (Fin n) R)[X]) (j : ℕ) :
    IsSemialgebraic {y : Fin (n + 1) → R |
      y 0 ∉ F.biUnion (fun P => (P.map (MvPolynomial.eval (Fin.tail y))).roots.toFinset) ∧
      {r ∈ F.biUnion (fun P => (P.map (MvPolynomial.eval (Fin.tail y))).roots.toFinset) |
        r < y 0}.card = j} := by
  first
  | classical
    let G := F.image fun P => P.map (MvPolynomial.rename (R := R) Fin.succ).toRingHom
    convert (G.isSemialgebraic_setOf_mem_biUnion_roots_map_eval (MvPolynomial.X 0)).compl.inter
      (G.isSemialgebraic_setOf_card_biUnion_roots_map_eval_lt (MvPolynomial.X 0) j) using 1
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, G, image_biUnion, map_eval_map_rename,
      MvPolynomial.eval_X, Fin.tail_def, Function.comp_def]

end RealClosed

end Finset
end -- closes the original EOF section from source line 34
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/SharedRoots.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Stack/Semialgebraic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Semialgebraicity of polynomial delineations

Every delineation of a finite polynomial family over a semialgebraic base is a semialgebraic
stack. No closure under differentiation is needed. The sections and sectors are described by
membership in the shared distinct root set and the number of shared roots strictly below the
height, using the uniform formulas of
`Finset.isSemialgebraic_setOf_mem_biUnion_roots_card_lt` and
`Finset.isSemialgebraic_setOf_notMem_biUnion_roots_card_lt`.

Coefficients may come from any commutative ring equipped with a homomorphism to `ℝ`.
Nullified fibers contribute no roots to the finite shared root set; they do not contribute
their entire zero set. Repeated roots and roots shared by several members are counted once.
The empty family and a stack with no sections are included.

## References

S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
Chapters 10 and 11 (uniform shared-root descriptions and semialgebraic stacks).
-/

public section

open Set MvPolynomial
open scoped Polynomial

namespace TauCeti

variable {A : Type*} [CommRing A] {n : ℕ} {φ : A →+* ℝ}
  {F : Finset (MvPolynomial (Fin n) A)[X]} {C : Set (Fin n → ℝ)}

/-- A delineation of a finite polynomial family over a semialgebraic base is a semialgebraic
stack. The family need not be closed under differentiation. Nullified members are allowed. -/
theorem Delineation.isSemialgebraicStack (hC : IsSemialgebraic C)
    (D : Delineation fun (p : F) (x : C) ↦ p.1.map (eval₂Hom φ x.1)) :
    IsSemialgebraicStack C D.root := by
  first
  | classical
    -- Pass the coefficients to ℝ; the homomorphism may identify different family members.
    let G := F.image fun p ↦ p.map (MvPolynomial.map φ)
    have hmap (p : (MvPolynomial (Fin n) A)[X]) (x : Fin n → ℝ) :
        (p.map (MvPolynomial.map φ)).map (MvPolynomial.eval x) = p.map (eval₂Hom φ x) := by
      ext j
      simp [Polynomial.coeff_map, MvPolynomial.eval_map]
    have hroots (x : C) :
        G.biUnion (fun p ↦ (p.map (MvPolynomial.eval x.1)).roots.toFinset) =
          Finset.univ.image (fun i ↦ D.root i x) := by
      ext t
      simp only [G, Finset.image_biUnion, hmap, Finset.mem_biUnion,
        Multiset.mem_toFinset, Polynomial.mem_roots', Finset.mem_image, Finset.mem_univ,
        true_and]
      simpa only [mem_range, mem_ofPred_eq, Subtype.exists, exists_prop] using
        (Set.ext_iff.1 (D.range_root x) t).symm
    -- Identify the ambient cells with the shared-root rank formulas on the base.
    have hsection (i : Fin D.count) : cylinder C '' sectionSet D.root i =
        {y : Fin (n + 1) → ℝ | Fin.tail y ∈ C} ∩ {y : Fin (n + 1) → ℝ |
          y 0 ∈ G.biUnion (fun p ↦ (p.map (MvPolynomial.eval (Fin.tail y))).roots.toFinset) ∧
          {r ∈ G.biUnion (fun p ↦ (p.map (MvPolynomial.eval (Fin.tail y))).roots.toFinset) |
            r < y 0}.card = i.val} := by
      ext y
      simp only [mem_image_cylinder, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hy, hi⟩
        refine ⟨hy, ?_⟩
        rw [hroots ⟨Fin.tail y, hy⟩]
        exact (mem_sectionSet_iff_mem_image_card_lt i _ (D.strictMono_root _)).1 hi
      · rintro ⟨hy, hi⟩
        refine ⟨hy, ?_⟩
        rw [hroots ⟨Fin.tail y, hy⟩] at hi
        exact (mem_sectionSet_iff_mem_image_card_lt i _ (D.strictMono_root _)).2 hi
    have hsector (j : Fin (D.count + 1)) : cylinder C '' sectorSet D.root j =
        {y : Fin (n + 1) → ℝ | Fin.tail y ∈ C} ∩ {y : Fin (n + 1) → ℝ |
          y 0 ∉ G.biUnion (fun p ↦ (p.map (MvPolynomial.eval (Fin.tail y))).roots.toFinset) ∧
          {r ∈ G.biUnion (fun p ↦ (p.map (MvPolynomial.eval (Fin.tail y))).roots.toFinset) |
            r < y 0}.card = j.val} := by
      ext y
      simp only [mem_image_cylinder, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hy, hj⟩
        refine ⟨hy, ?_⟩
        rw [hroots ⟨Fin.tail y, hy⟩]
        exact (mem_sectorSet_iff_notMem_image_card_lt j _ (D.strictMono_root _)).1 hj
      · rintro ⟨hy, hj⟩
        refine ⟨hy, ?_⟩
        rw [hroots ⟨Fin.tail y, hy⟩] at hj
        exact (mem_sectorSet_iff_notMem_image_card_lt j _ (D.strictMono_root _)).2 hj
    refine ⟨D.continuous_root, D.strictMono_root, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hsection]
      exact hC.preimage_tail.inter (G.isSemialgebraic_setOf_mem_biUnion_roots_card_lt i.val)
    · rw [hsector]
      exact hC.preimage_tail.inter (G.isSemialgebraic_setOf_notMem_biUnion_roots_card_lt j.val)

end TauCeti
end -- closes the original EOF section from source line 35
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Stack/Semialgebraic.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/CAD/Existence.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Existence of adapted cylindrical algebraic decompositions

For every finite set `F` of real polynomials in `n` variables there is a cylindrical algebraic
decomposition of `ℝ ^ n` adapted to `F`: every member of `F` is sign-invariant on every cell
(`TauCeti.exists_isCAD_signInvariant`).

The proof is by induction on `n`. Single out the first variable with `MvPolynomial.finSuccEquiv`
and take an adapted CAD of `ℝ ^ n` for the Collins projection of the resulting family.
By Collins delineability, the family has a delineation over each cell. Its stacks give the CAD
of `ℝ ^ (n + 1)`.

These stacks are semialgebraic by `TauCeti.Delineation.isSemialgebraicStack`: their sections
and sectors are described by membership in the shared distinct root set and the number of
shared roots below the height. No derivatives need to be added to the input family.
Nullified members, repeated roots, the empty family and stacks without sections are included.

## Main results

* `TauCeti.exists_isCAD_signInvariant`: every finite set of polynomials has an adapted CAD.
* `TauCeti.HasSemialgebraicProjections ℝ`: **projection closure**, the Tarski–Seidenberg theorem.
  Forgetting the coordinate `0` maps semialgebraic subsets of `ℝ ^ (n + 1)` to semialgebraic
  subsets of `ℝ ^ n` (`TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail`). A
  semialgebraic set is a sign condition on finitely many polynomials, so it is a union of cells
  of an adapted CAD, and its projection is a union of cells of the projected CAD. With this
  instance the results of `TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination` and
  `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image` apply to `ℝ`.
* `TauCeti.exists_finite_image_sign_eval_eq`: finitely many sample points realize every sign
  vector of a finite family of polynomials.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1 and Chapter 11 (cylindrical decomposition).
-/

public section

open Function Set MvPolynomial
open scoped Polynomial

namespace TauCeti

variable {n : ℕ}

/-- **Existence of adapted cylindrical algebraic decompositions.** For every finite set `F` of
real polynomials in `n` variables there is a cylindrical algebraic decomposition of `ℝ ^ n` on
each cell of which every member of `F` is sign-invariant. -/
theorem exists_isCAD_signInvariant (F : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞, IsCAD n 𝒞 ∧ ∀ f ∈ F, ∀ E ∈ 𝒞, SignInvariant (fun x ↦ eval x f) E := by
  first
  | induction n with
    | zero =>
      exact ⟨{univ}, .zero, fun f _ E hE ↦ by
        rw [mem_singleton_iff.1 hE]
        exact subsingleton_of_subsingleton.signInvariant⟩
    | succ n ih =>
      classical
      let G := F.image (finSuccEquiv ℝ n)
      have hFG {f} (hf : f ∈ F) : finSuccEquiv ℝ n f ∈ G :=
        Finset.mem_image_of_mem _ hf
      obtain ⟨𝒟, h𝒟, hproj⟩ := ih G.collinsProjection
      -- over each base cell, the stack of a delineation of the fibers of `G`
      obtain ⟨𝒞, h𝒞, -, hsign⟩ := h𝒟.exists_succ_of_forall_exists_stack
        (fun E ↦ ∀ f ∈ F, SignInvariant (fun y ↦ eval y f) E) fun C hC ↦ by
          obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection
            (φ := RingHom.id ℝ) (h𝒟.isConnected hC).isPreconnected fun q hq ↦ by
              simpa only [eval₂_id] using hproj q hq C hC
          refine ⟨D.count, D.root, D.isSemialgebraicStack (h𝒟.isSemialgebraic hC),
            fun E hE f hf ↦ ?_⟩
          simpa only [eval₂_id] using D.signInvariant_eval₂_of_mem_stackCells (hFG hf) hE
      exact ⟨𝒞, h𝒞, fun f hf E hE ↦ hsign E hE f hf⟩

/-- **The Tarski–Seidenberg theorem.** The projection of a semialgebraic subset of `ℝ ^ (n + 1)`
forgetting the coordinate `0` is semialgebraic. So quantifier elimination, the identification of
semialgebraic sets with definable sets, and the image and composition laws of semialgebraic
functions, which assume `HasSemialgebraicProjections`, hold over `ℝ` unconditionally. -/
instance : HasSemialgebraicProjections ℝ where
  isSemialgebraic_image_tail {_ _} hs := by
    first
    | classical
      obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
      obtain ⟨𝒞, h𝒞, hp⟩ := exists_isCAD_signInvariant (Finset.univ.image p)
      exact h𝒞.isSemialgebraic_image_tail_setOf_sign_eval
        (fun i ↦ hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) Φ

/-- **Sample points.** For finitely many real polynomials `p i` in `n` variables there is a
finite set of points of `ℝ ^ n` at which the `p i` take every sign vector that they take on
`ℝ ^ n`. -/
theorem exists_finite_image_sign_eval_eq {ι : Type*} [Finite ι]
    (p : ι → MvPolynomial (Fin n) ℝ) :
    ∃ T : Set (Fin n → ℝ), T.Finite ∧
      (fun x i ↦ SignType.sign (eval x (p i))) '' T =
        range fun x i ↦ SignType.sign (eval x (p i)) := by
  first
  | classical
    have := Fintype.ofFinite ι
    obtain ⟨𝒞, h𝒞, hp⟩ := exists_isCAD_signInvariant (Finset.univ.image p)
    obtain ⟨T, hT, -, hTp⟩ := h𝒞.exists_finite_image_sign_eval_eq
      fun i ↦ hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨T, hT, hTp⟩

end TauCeti
end -- closes the original EOF section from source line 49
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/CAD/Existence.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Function.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Semialgebraic functions

A function between coordinate spaces is semialgebraic on a set when its domain and graph are
semialgebraic.  The graph is regarded as a subset of the coordinate space indexed by the disjoint
union of the input and output coordinates.  Requiring the specified domain to be semialgebraic is
useful before projection closure is available: semialgebraicity of a graph alone does not yet let
us recover its projection onto the input coordinates.

This file gives the graph predicate its basic API.  It proves restriction, congruence, and
piecewise-gluing laws and shows that polynomial maps are semialgebraic.  It also proves the
operations whose graphs are inverse images of the given graphs, so that no coordinate has to be
eliminated: pairing two functions on the same domain (`TauCeti.IsSemialgebraicOn.sumElim`),
precomposition with a polynomial map (`TauCeti.IsSemialgebraicOn.comp_eval`), pointwise
negation (`TauCeti.IsSemialgebraicOn.neg`), and bijective changes of the input or output
coordinates (`TauCeti.isSemialgebraicOn_preimage_comp_equiv_iff`,
`TauCeti.isSemialgebraicOn_comp_equiv_iff`).  It deliberately does not assert closure under
arbitrary composition, whose graph generally requires eliminating the intermediate coordinates;
images, inverse images, composition, and pointwise sums, products, and differences are derived
from projection closure in `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image`.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Chapter 2.
-/

public section

open MvPolynomial Set

namespace TauCeti

variable {σ τ R : Type*} [CommRing R] [LinearOrder R]

/-- A function `f : (σ → R) → (τ → R)` is semialgebraic on `s` if `s` is semialgebraic and the
graph of `f` over `s`, encoded in the coordinate space `σ ⊕ τ → R`, is semialgebraic. -/
def IsSemialgebraicOn (f : (σ → R) → (τ → R)) (s : Set (σ → R)) : Prop :=
  IsSemialgebraic s ∧
    IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn f)

/-- A function between coordinate spaces is semialgebraic if its graph over the whole input space
is semialgebraic. -/
def IsSemialgebraicMap (f : (σ → R) → (τ → R)) : Prop :=
  IsSemialgebraicOn f univ

/-- Semialgebraicity on the whole domain is semialgebraicity as a map. -/
@[simp]
theorem isSemialgebraicOn_univ {f : (σ → R) → (τ → R)} :
    IsSemialgebraicOn f univ ↔ IsSemialgebraicMap f :=
  Iff.rfl

/-- Characterization of a function being semialgebraic on a specified domain. -/
theorem isSemialgebraicOn_def {f : (σ → R) → (τ → R)} {s : Set (σ → R)} :
    IsSemialgebraicOn f s ↔ IsSemialgebraic s ∧
      IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn f) :=
  Iff.rfl

/-- Characterization of a semialgebraic map by its graph. -/
theorem isSemialgebraicMap_def {f : (σ → R) → (τ → R)} :
    IsSemialgebraicMap f ↔
      IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' univ.graphOn f) := by
  first
  | simp [IsSemialgebraicMap, IsSemialgebraicOn]

omit [CommRing R] [LinearOrder R] in
/-- A point of `σ ⊕ τ → R` lies on the encoded graph of `f` over `s` exactly when its input
coordinates lie in `s` and `f` sends them to its output coordinates. -/
theorem mem_preimage_sumArrowEquivProdArrow_graphOn {f : (σ → R) → (τ → R)} {s : Set (σ → R)}
    {z : σ ⊕ τ → R} :
    z ∈ Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn f ↔
      z ∘ Sum.inl ∈ s ∧ f (z ∘ Sum.inl) = z ∘ Sum.inr := by
  first
  | rw [mem_preimage, mem_graphOn]
    -- `Equiv.sumArrowEquivProdArrow σ τ R z` is `(z ∘ Sum.inl, z ∘ Sum.inr)` by definition.
    rfl

/-- The domain of a function semialgebraic on a set is semialgebraic. -/
theorem IsSemialgebraicOn.isSemialgebraic {f : (σ → R) → (τ → R)} {s : Set (σ → R)}
    (hf : IsSemialgebraicOn f s) : IsSemialgebraic s :=
  hf.1

/-- The graph of a function semialgebraic on a set is semialgebraic. -/
theorem IsSemialgebraicOn.graph {f : (σ → R) → (τ → R)} {s : Set (σ → R)}
    (hf : IsSemialgebraicOn f s) :
    IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn f) :=
  hf.2

/-- Restricting a semialgebraic function to a semialgebraic subset preserves
semialgebraicity. -/
theorem IsSemialgebraicOn.mono {f : (σ → R) → (τ → R)} {s t : Set (σ → R)}
    (hf : IsSemialgebraicOn f s) (ht : IsSemialgebraic t) (h : t ⊆ s) :
    IsSemialgebraicOn f t := by
  first
  | refine ⟨ht, ?_⟩
    have hgraph : Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' t.graphOn f =
        (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn f) ∩
          (fun z : σ ⊕ τ → R => z ∘ Sum.inl) ⁻¹' t := by
      ext z
      have hfst : (Equiv.sumArrowEquivProdArrow σ τ R z).1 = z ∘ Sum.inl := by
        funext i
        exact Equiv.sumArrowEquivProdArrow_apply_fst z i
      simp only [mem_preimage, mem_graphOn, mem_inter_iff, hfst]
      constructor
      · intro hz
        exact ⟨⟨h hz.1, hz.2⟩, hz.1⟩
      · intro hz
        exact ⟨hz.2, hz.1.2⟩
    rw [hgraph]
    exact hf.graph.inter (ht.preimage_comp Sum.inl)

/-- A semialgebraic map is semialgebraic on every semialgebraic domain. -/
theorem IsSemialgebraicMap.isSemialgebraicOn {f : (σ → R) → (τ → R)}
    (hf : IsSemialgebraicMap f) {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraicOn f s :=
  hf.mono hs (subset_univ s)

/-- Semialgebraicity on a set depends only on the values of the function on that set. -/
theorem IsSemialgebraicOn.congr {f g : (σ → R) → (τ → R)} {s : Set (σ → R)}
    (hf : IsSemialgebraicOn f s) (h : s.EqOn f g) : IsSemialgebraicOn g s := by
  first
  | refine ⟨hf.isSemialgebraic, ?_⟩
    rw [← Set.graphOn_inj.2 h]
    exact hf.graph

/-- Every function is semialgebraic on the empty set. -/
@[simp]
theorem isSemialgebraicOn_empty (f : (σ → R) → (τ → R)) :
    IsSemialgebraicOn f ∅ := by
  first
  | simp [IsSemialgebraicOn]

/-- Semialgebraic functions on two semialgebraic pieces glue to a semialgebraic function. -/
theorem IsSemialgebraicOn.glue {f g h : (σ → R) → (τ → R)} {s t : Set (σ → R)}
    (hf : IsSemialgebraicOn f (s ∩ t)) (hg : IsSemialgebraicOn g (s \ t))
    (hft : (s ∩ t).EqOn h f) (hgt : (s \ t).EqOn h g) : IsSemialgebraicOn h s := by
  first
  | have hhst := hf.congr hft.symm
    have hhst' := hg.congr hgt.symm
    have hst : s = (s ∩ t) ∪ (s \ t) := by
      ext x
      simp
    have hs : IsSemialgebraic s := by
      rw [hst]
      exact hf.isSemialgebraic.union hg.isSemialgebraic
    refine ⟨hs, ?_⟩
    rw [hst, Set.graphOn_union, preimage_union]
    exact hhst.graph.union hhst'.graph

section PolynomialMap

/-- A map whose output coordinates are polynomials in the input coordinates is semialgebraic on
every semialgebraic domain. -/
theorem isSemialgebraicOn_eval [Finite τ] (p : τ → MvPolynomial σ R)
    {s : Set (σ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraicOn (fun x i => eval x (p i)) s := by
  first
  | refine ⟨hs, ?_⟩
    have hgraph : Equiv.sumArrowEquivProdArrow σ τ R ⁻¹'
        s.graphOn (fun x i => eval x (p i)) =
        ((fun z : σ ⊕ τ → R => z ∘ Sum.inl) ⁻¹' s) ∩
          ⋂ i, {z | eval z (X (Sum.inr i) - rename Sum.inl (p i)) = 0} := by
      ext z
      have hfst : (Equiv.sumArrowEquivProdArrow σ τ R z).1 = z ∘ Sum.inl := by
        funext i
        exact Equiv.sumArrowEquivProdArrow_apply_fst z i
      have hsnd : (Equiv.sumArrowEquivProdArrow σ τ R z).2 = z ∘ Sum.inr := by
        funext i
        exact Equiv.sumArrowEquivProdArrow_apply_snd z i
      simp only [mem_preimage, mem_graphOn, mem_inter_iff, mem_iInter, mem_ofPred_eq, hfst, hsnd]
      constructor
      · rintro ⟨hz, hp⟩
        refine ⟨hz, fun i => ?_⟩
        simpa [sub_eq_zero, MvPolynomial.eval_rename] using (congrFun hp i).symm
      · rintro ⟨hz, hp⟩
        refine ⟨hz, funext fun i => ?_⟩
        have hi := hp i
        have hi' : z (Sum.inr i) = eval (z ∘ Sum.inl) (p i) := by
          simpa [sub_eq_zero, MvPolynomial.eval_rename] using hi
        exact hi'.symm
    rw [hgraph]
    exact (hs.preimage_comp Sum.inl).inter <|
      .iInter fun i => isSemialgebraic_eval_eq_zero (X (Sum.inr i) - rename Sum.inl (p i))

/-- A polynomial map between coordinate spaces is semialgebraic. -/
theorem isSemialgebraicMap_eval [Finite τ] (p : τ → MvPolynomial σ R) :
    IsSemialgebraicMap (fun x i => eval x (p i)) := by
  first
  | rw [← isSemialgebraicOn_univ]
    exact isSemialgebraicOn_eval p isSemialgebraic_univ

/-- A constant map into a finite-dimensional coordinate space is semialgebraic on every
semialgebraic domain. -/
theorem isSemialgebraicOn_const [Finite τ] (c : τ → R) {s : Set (σ → R)}
    (hs : IsSemialgebraic s) : IsSemialgebraicOn (fun _ => c) s := by
  first
  | simpa using isSemialgebraicOn_eval (fun i : τ => C (c i)) hs

/-- A constant map into a finite-dimensional coordinate space is semialgebraic. -/
@[simp]
theorem isSemialgebraicMap_const [Finite τ] (c : τ → R) :
    IsSemialgebraicMap (fun _ : σ → R => c) := by
  first
  | rw [← isSemialgebraicOn_univ]
    exact isSemialgebraicOn_const c isSemialgebraic_univ

/-- The identity map on a finite-dimensional coordinate space is semialgebraic. -/
@[simp]
theorem isSemialgebraicMap_id [Finite σ] :
    IsSemialgebraicMap (id : (σ → R) → (σ → R)) := by
  first
  | rw [← isSemialgebraicOn_univ]
    apply IsSemialgebraicOn.congr <|
      (isSemialgebraicMap_eval (R := R) (σ := σ) (τ := σ) (fun i : σ => X i)).isSemialgebraicOn
        isSemialgebraic_univ
    intro x _
    funext i
    simp

end PolynomialMap

section Operations

variable {σ' τ' : Type*}

/-- Pairing two semialgebraic functions on the same domain gives a semialgebraic function into
the coordinate space indexed by the disjoint union of their output coordinates.  No projection is
needed: the graph of the pair is the intersection of the inverse images of the two graphs. -/
theorem IsSemialgebraicOn.sumElim {f : (σ → R) → (τ → R)} {g : (σ → R) → (τ' → R)}
    {s : Set (σ → R)} (hf : IsSemialgebraicOn f s) (hg : IsSemialgebraicOn g s) :
    IsSemialgebraicOn (fun x => Sum.elim (f x) (g x)) s := by
  first
  | refine ⟨hf.isSemialgebraic, ?_⟩
    convert (hf.graph.preimage_comp (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))).inter
      (hg.graph.preimage_comp (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))) using 1
    ext z
    simp only [mem_inter_iff, mem_preimage_sumArrowEquivProdArrow_graphOn,
      mem_preimage (f := fun x : σ ⊕ τ ⊕ τ' → R => x ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)),
      mem_preimage (f := fun x : σ ⊕ τ ⊕ τ' → R => x ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)),
      Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [← Sum.elim_comp_inl_inr (z ∘ Sum.inr), Sum.elim_eq_iff]
    tauto

/-- Pairing two semialgebraic maps gives a semialgebraic map. -/
theorem IsSemialgebraicMap.sumElim {f : (σ → R) → (τ → R)} {g : (σ → R) → (τ' → R)}
    (hf : IsSemialgebraicMap f) (hg : IsSemialgebraicMap g) :
    IsSemialgebraicMap fun x => Sum.elim (f x) (g x) :=
  isSemialgebraicOn_univ.1 <| (isSemialgebraicOn_univ.2 hf).sumElim (isSemialgebraicOn_univ.2 hg)

/-- Precomposing a semialgebraic function with a polynomial map gives a semialgebraic function on
the inverse image of its domain.  No projection is needed: the new graph is the inverse image of
the old one under a polynomial map. -/
theorem IsSemialgebraicOn.comp_eval {f : (σ → R) → (τ → R)} {s : Set (σ → R)}
    (hf : IsSemialgebraicOn f s) (p : σ → MvPolynomial σ' R) :
    IsSemialgebraicOn (f ∘ fun x i => eval x (p i)) ((fun x i => eval x (p i)) ⁻¹' s) := by
  first
  | refine ⟨hf.isSemialgebraic.preimage_eval p, ?_⟩
    convert hf.graph.preimage_eval (Sum.elim (fun i => rename Sum.inl (p i)) fun j => X (Sum.inr j))
      using 1
    ext z
    simp only [mem_preimage_sumArrowEquivProdArrow_graphOn,
      mem_preimage (f := fun (x : σ' ⊕ τ → R) (i : σ ⊕ τ) => eval x _), Function.comp_def,
      Sum.elim_inl, Sum.elim_inr, eval_rename, eval_X]
    simp only [mem_preimage]

/-- Precomposing a semialgebraic map with a polynomial map gives a semialgebraic map. -/
theorem IsSemialgebraicMap.comp_eval {f : (σ → R) → (τ → R)} (hf : IsSemialgebraicMap f)
    (p : σ → MvPolynomial σ' R) : IsSemialgebraicMap (f ∘ fun x i => eval x (p i)) := by
  first
  | simpa using (isSemialgebraicOn_univ.2 hf).comp_eval p

/-- The pointwise negation of a semialgebraic function is semialgebraic.  No projection is needed:
the new graph is the inverse image of the old one under negation of the output coordinates. -/
theorem IsSemialgebraicOn.neg {f : (σ → R) → (τ → R)} {s : Set (σ → R)}
    (hf : IsSemialgebraicOn f s) : IsSemialgebraicOn (-f) s := by
  first
  | refine ⟨hf.isSemialgebraic, ?_⟩
    convert hf.graph.preimage_eval (Sum.elim (fun i => X (Sum.inl i)) fun j => -X (Sum.inr j))
      using 1
    ext z
    simp only [mem_preimage_sumArrowEquivProdArrow_graphOn,
      mem_preimage (f := fun (x : σ ⊕ τ → R) (i : σ ⊕ τ) => eval x _), Function.comp_def,
      Sum.elim_inl, Sum.elim_inr, eval_X, map_neg]
    rw [Pi.neg_apply, neg_eq_iff_eq_neg]
    rfl

/-- The pointwise negation of a semialgebraic map is semialgebraic. -/
theorem IsSemialgebraicMap.neg {f : (σ → R) → (τ → R)} (hf : IsSemialgebraicMap f) :
    IsSemialgebraicMap (-f) :=
  isSemialgebraicOn_univ.1 (isSemialgebraicOn_univ.2 hf).neg

/-- Semialgebraicity of a function is invariant under a bijective change of input coordinates,
such as a permutation, applied to both the function and its domain. -/
@[simp]
theorem isSemialgebraicOn_preimage_comp_equiv_iff {f : (σ → R) → (τ → R)} {s : Set (σ → R)}
    (e : σ ≃ σ') :
    IsSemialgebraicOn (fun x : σ' → R => f (x ∘ e)) ((fun x : σ' → R => x ∘ e) ⁻¹' s) ↔
      IsSemialgebraicOn f s := by
  first
  | refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [Function.comp_def, preimage_preimage] using h.comp_eval fun i => X (e.symm i)
    · simpa [Function.comp_def] using h.comp_eval fun i => X (e i)

/-- Changing the output coordinates of a semialgebraic function by a bijection preserves
semialgebraicity. -/
private theorem IsSemialgebraicOn.comp_equiv {f : (σ → R) → (τ → R)} {s : Set (σ → R)}
    (hf : IsSemialgebraicOn f s) (e : τ' ≃ τ) : IsSemialgebraicOn (fun x => f x ∘ e) s := by
  first
  | refine ⟨hf.isSemialgebraic, ?_⟩
    convert hf.graph.preimage_comp (Sum.elim Sum.inl (Sum.inr ∘ e.symm)) using 1
    ext z
    simp only [mem_preimage_sumArrowEquivProdArrow_graphOn,
      mem_preimage (f := fun x : σ ⊕ τ' → R => x ∘ Sum.elim Sum.inl (Sum.inr ∘ e.symm)),
      Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [← Function.comp_assoc z Sum.inr, Equiv.eq_comp_symm]

/-- Semialgebraicity of a function is invariant under a bijective change of output coordinates,
such as a permutation. -/
@[simp]
theorem isSemialgebraicOn_comp_equiv_iff {f : (σ → R) → (τ → R)} {s : Set (σ → R)}
    (e : τ' ≃ τ) :
    IsSemialgebraicOn (fun x => f x ∘ e) s ↔ IsSemialgebraicOn f s := by
  first
  | refine ⟨fun h => ?_, fun h => h.comp_equiv e⟩
    simpa [Function.comp_assoc] using h.comp_equiv e.symm

end Operations

end TauCeti
end -- closes the original EOF section from source line 38
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Semialgebraic/Function.lean -/

/- BEGIN SOURCE: TauCeti/ModelTheory/Algebra/OrderedRing/MvPolynomial.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Terms of the language of ordered rings as polynomials

The first-order language of ordered rings is `Language.ring.sum Language.order`: the ring
operations `+`, `*`, `-`, `0`, `1` together with the single relation symbol `≤`. Its terms use
only the ring operations, so a term with variables in `α` is an integer polynomial in `α`.

This file defines that polynomial, `FirstOrder.Language.Term.toMvPolynomial`, with its equations
for variables and the ring operations, and proves:

* `FirstOrder.Language.Term.realize_eq_aeval_toMvPolynomial`: in a commutative ring whose ring
  symbols have their usual meaning (`FirstOrder.Ring.CompatibleRing`), realizing a term is
  evaluating its polynomial, and `FirstOrder.Language.Term.realize_eq_eval_map_toMvPolynomial`
  states the same with the polynomial mapped to `R`;
* `FirstOrder.Language.Term.toMvPolynomial_surjective`: every integer polynomial comes from a term;
* `MvPolynomial.exists_term_realize_eq_eval`: a polynomial with coefficients in `R` is realized by
  a term whose extra variables are assigned the coefficients, that is, by a term with parameters
  from `R`.

These are the term-level translation laws between formulas of ordered rings and polynomial sign
conditions, used to identify semialgebraic sets with quantifier-free definable sets.

## Implementation notes

The construction of a term realizing a given polynomial follows the corresponding construction
for `FreeCommRing` in Mathlib's `Mathlib/ModelTheory/Algebra/Ring/FreeCommRing.lean`, by Chris
Hughes.
-/

public section

open FirstOrder FirstOrder.Language MvPolynomial

namespace FirstOrder.Language.Term

variable {α β : Type*}

/-- The integer polynomial computed by a term of the language of ordered rings. -/
noncomputable def toMvPolynomial : (Language.ring.sum Language.order).Term α → MvPolynomial α ℤ
  | var a => X a
  | func (Sum.inl .add) ts => toMvPolynomial (ts 0) + toMvPolynomial (ts 1)
  | func (Sum.inl .mul) ts => toMvPolynomial (ts 0) * toMvPolynomial (ts 1)
  | func (Sum.inl .neg) ts => -toMvPolynomial (ts 0)
  | func (Sum.inl .zero) _ => 0
  | func (Sum.inl .one) _ => 1
  | func (Sum.inr f) _ => nomatch f

/-- The polynomial of a variable is that variable. -/
@[simp]
theorem toMvPolynomial_var (a : α) :
    (var a : (Language.ring.sum Language.order).Term α).toMvPolynomial = X a := by
  first
  | simp [toMvPolynomial]

/-- The polynomial of a sum of terms is the sum of their polynomials. -/
@[simp]
theorem toMvPolynomial_func_add (ts : Fin 2 → (Language.ring.sum Language.order).Term α) :
    (func (Sum.inl Ring.addFunc) ts).toMvPolynomial =
      (ts 0).toMvPolynomial + (ts 1).toMvPolynomial := by
  first
  | simp [toMvPolynomial]

/-- The polynomial of a product of terms is the product of their polynomials. -/
@[simp]
theorem toMvPolynomial_func_mul (ts : Fin 2 → (Language.ring.sum Language.order).Term α) :
    (func (Sum.inl Ring.mulFunc) ts).toMvPolynomial =
      (ts 0).toMvPolynomial * (ts 1).toMvPolynomial := by
  first
  | simp [toMvPolynomial]

/-- The polynomial of the negation of a term is the negation of its polynomial. -/
@[simp]
theorem toMvPolynomial_func_neg (ts : Fin 1 → (Language.ring.sum Language.order).Term α) :
    (func (Sum.inl Ring.negFunc) ts).toMvPolynomial = -(ts 0).toMvPolynomial := by
  first
  | simp [toMvPolynomial]

/-- The polynomial of the constant `0` is `0`. -/
@[simp]
theorem toMvPolynomial_func_zero (ts : Fin 0 → (Language.ring.sum Language.order).Term α) :
    (func (Sum.inl Ring.zeroFunc) ts).toMvPolynomial = 0 := by
  first
  | simp [toMvPolynomial]

/-- The polynomial of the constant `1` is `1`. -/
@[simp]
theorem toMvPolynomial_func_one (ts : Fin 0 → (Language.ring.sum Language.order).Term α) :
    (func (Sum.inl Ring.oneFunc) ts).toMvPolynomial = 1 := by
  first
  | simp [toMvPolynomial]

/-- Renaming the variables of a term renames the variables of its polynomial. -/
theorem toMvPolynomial_relabel (t : (Language.ring.sum Language.order).Term α) (g : α → β) :
    (t.relabel g).toMvPolynomial = rename g t.toMvPolynomial := by
  first
  | induction t with
    | var a => simp [Term.relabel]
    | func f ts ih =>
      rcases f with f | f
      · cases f <;> simp [Term.relabel, ih]
      · exact nomatch f

/-- Every integer polynomial is the polynomial of a term of the language of ordered rings. -/
theorem toMvPolynomial_surjective :
    Function.Surjective (toMvPolynomial : (Language.ring.sum Language.order).Term α → _) := by
  first
    -- The polynomials of terms form a subring containing every variable.
  | let S : Subring (MvPolynomial α ℤ) :=
      { carrier := Set.range toMvPolynomial
        add_mem' := by
          rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
          exact ⟨func (Sum.inl Ring.addFunc) ![s, t], by simp⟩
        mul_mem' := by
          rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
          exact ⟨func (Sum.inl Ring.mulFunc) ![s, t], by simp⟩
        neg_mem' := by
          rintro _ ⟨s, rfl⟩
          exact ⟨func (Sum.inl Ring.negFunc) ![s], by simp⟩
        zero_mem' := ⟨func (Sum.inl Ring.zeroFunc) ![], by simp⟩
        one_mem' := ⟨func (Sum.inl Ring.oneFunc) ![], by simp⟩ }
    intro p
    induction p using MvPolynomial.induction_on with
    | C n =>
      rw [eq_intCast]
      exact intCast_mem S n
    | add p q hp hq => exact S.add_mem hp hq
    | mul_X p i hp => exact S.mul_mem hp ⟨var i, toMvPolynomial_var i⟩

variable {R : Type*} [CommRing R] [Ring.CompatibleRing R] [Language.order.Structure R]

/-- In a commutative ring whose ring symbols have their usual meaning, realizing a term of the
language of ordered rings is evaluating its integer polynomial. -/
theorem realize_eq_aeval_toMvPolynomial (t : (Language.ring.sum Language.order).Term α)
    (v : α → R) : t.realize v = aeval v t.toMvPolynomial := by
  first
  | induction t with
    | var a => simp
    | func f ts ih =>
      rw [realize_func]
      rcases f with f | f
      · rw [funMap_sumInl]
        cases f <;> simp [ih]
      · exact nomatch f

/-- In a commutative ring whose ring symbols have their usual meaning, realizing a term of the
language of ordered rings is evaluating its integer polynomial mapped to `R`. -/
theorem realize_eq_eval_map_toMvPolynomial (t : (Language.ring.sum Language.order).Term α)
    (v : α → R) : t.realize v = eval v (t.toMvPolynomial.map (Int.castRingHom R)) := by
  first
  | rw [t.realize_eq_aeval_toMvPolynomial, aeval_eq_eval₂Hom, eval_map, algebraMap_int_eq,
      coe_eval₂Hom]

end FirstOrder.Language.Term

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [Ring.CompatibleRing R] [Language.order.Structure R]

/-- Every polynomial over `R` is realized by a term of the language of ordered rings with
parameters from `R`: the variables `Sum.inl r` of the term are assigned the values `r`. -/
theorem exists_term_realize_eq_eval (p : MvPolynomial σ R) :
    ∃ t : (Language.ring.sum Language.order).Term (R ⊕ σ),
      ∀ v : σ → R, t.realize (Sum.elim id v) = eval v p := by
  first
  | obtain ⟨q, hq⟩ : ∃ q : MvPolynomial (R ⊕ σ) ℤ, ∀ v : σ → R,
        aeval (Sum.elim id v) q = eval v p := by
      induction p using MvPolynomial.induction_on with
      | C a => exact ⟨X (Sum.inl a), by simp⟩
      | add p q hp hq =>
        obtain ⟨p', hp'⟩ := hp
        obtain ⟨q', hq'⟩ := hq
        exact ⟨p' + q', by simp [hp', hq']⟩
      | mul_X p i hp =>
        obtain ⟨p', hp'⟩ := hp
        exact ⟨p' * X (Sum.inr i), by simp [hp']⟩
    obtain ⟨t, rfl⟩ := Term.toMvPolynomial_surjective q
    exact ⟨t, fun v => (t.realize_eq_aeval_toMvPolynomial _).trans (hq v)⟩

end MvPolynomial
end -- closes the original EOF section from source line 41
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/ModelTheory/Algebra/OrderedRing/MvPolynomial.lean -/

/- BEGIN SOURCE: TauCeti/ModelTheory/Complexity.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Complexity and realization of first-order formulas

Mathlib's `FirstOrder.Language.BoundedFormula.iSup` and `FirstOrder.Language.BoundedFormula.iInf`
form the disjunction and conjunction of a finite family of formulas. This file shows that both are
quantifier-free when every member of the family is.

In an algebraic language, every atomic formula holds in a subsingleton structure: atomic
formulas can only assert equality of terms.
-/

public section

namespace FirstOrder.Language.BoundedFormula.IsQF

variable {L : Language} {α β : Type*} {n : ℕ}

/-- A finite disjunction of quantifier-free formulas is quantifier-free. -/
theorem iSup [Finite β] {f : β → L.BoundedFormula α n} (hf : ∀ b, (f b).IsQF) :
    (BoundedFormula.iSup f).IsQF := by
  first
    -- Mirror the Fintype.ofFinite instance chosen by BoundedFormula.iSup;
    -- its finite-connective goal then reduces to the corresponding list fold.
  | let _ := Fintype.ofFinite β
    suffices ∀ l : List β, (l.map f).foldr (· ⊔ ·) ⊥ |>.IsQF from this _
    intro l
    induction l with
    | nil => exact isQF_bot
    | cons b l ih => exact (hf b).sup ih

/-- A finite conjunction of quantifier-free formulas is quantifier-free. -/
theorem iInf [Finite β] {f : β → L.BoundedFormula α n} (hf : ∀ b, (f b).IsQF) :
    (BoundedFormula.iInf f).IsQF := by
  first
    -- Mirror the Fintype.ofFinite instance chosen by BoundedFormula.iInf;
    -- its finite-connective goal then reduces to the corresponding list fold.
  | let _ := Fintype.ofFinite β
    suffices ∀ l : List β, (l.map f).foldr (· ⊓ ·) ⊤ |>.IsQF from this _
    intro l
    induction l with
    | nil => exact top
    | cons b l ih => exact (hf b).inf ih

end FirstOrder.Language.BoundedFormula.IsQF

namespace FirstOrder.Language.BoundedFormula

open FirstOrder

/-- Every atomic formula over an algebraic language holds in a subsingleton structure. -/
theorem realize_of_isAtomic_subsingleton {L : Language} [L.IsAlgebraic]
    {G α : Type*} [Subsingleton G] [L.Structure G]
    {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsAtomic)
    (v : α → G) (xs : Fin n → G) : φ.Realize v xs := by
  first
  | cases hφ with
    | equal _ _ => exact Subsingleton.elim _ _
    | rel r _ => exact isEmptyElim r

end FirstOrder.Language.BoundedFormula
end -- closes the original EOF section from source line 21
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/ModelTheory/Complexity.lean -/

/- BEGIN SOURCE: TauCeti/ModelTheory/Algebra/OrderedRing/SignCondition.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Quantifier-free formulas of ordered rings as sign conditions

A quantifier-free formula of the language of ordered rings `Language.ring.sum Language.order` is a
Boolean combination of equations `t₁ = t₂` and inequalities `t₁ ≤ t₂` between terms, and a term is
an integer polynomial (`FirstOrder.Language.Term.toMvPolynomial`). This file proves that such
formulas are exactly the sign conditions on finitely many integer polynomials: conditions that
depend only on the signs of the values of the polynomials.

* `FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_sign`: a quantifier-free formula
  holds exactly when a fixed condition `Φ` holds of the signs of finitely many fixed integer
  polynomials `p i` in its free and bound variables.
* `FirstOrder.Language.BoundedFormula.exists_isQF_realize_iff_sign`: conversely, every condition
  on the signs of finitely many integer polynomials is expressed by a quantifier-free formula,
  built from the atomic formulas `FirstOrder.Language.Term.signFormula` saying that a term has a
  given sign.

The polynomials, the sign condition and the formula do not depend on the structure in which the
formula is interpreted: the equivalences hold in every commutative ring with a compatible linear
order, with the ring symbols and `≤` interpreted as usual. The first statement needs the order to
be compatible with addition, since `t₁ ≤ t₂` becomes the condition that `t₁ - t₂` is not positive.
The second needs no such compatibility, since a sign condition on `p` compares `p` with `0`.

These are the formula-level translation laws between formulas of ordered rings and polynomial sign
conditions. Over a fixed ring they identify semialgebraic sets with quantifier-free definable sets,
as in `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Formula`.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 2.3, for quantifier-free formulas and sign conditions.
-/

public section

universe u

open FirstOrder FirstOrder.Language MvPolynomial

namespace FirstOrder.Language.Term

variable {α : Type*} {n : ℕ}

/-- The quantifier-free formula saying that the value of the term `t` has sign `s`. -/
noncomputable def signFormula (t : (Language.ring.sum Language.order).Term (α ⊕ Fin n)) :
    SignType → (Language.ring.sum Language.order).BoundedFormula α n
  | .zero => t.bdEqual (func (Sum.inl Ring.zeroFunc) ![])
  | .neg => (leSymb.boundedFormula₂ (func (Sum.inl Ring.zeroFunc) ![]) t).not
  | .pos => (leSymb.boundedFormula₂ t (func (Sum.inl Ring.zeroFunc) ![])).not

/-- The formula `t.signFormula s` is quantifier-free. -/
theorem isQF_signFormula (t : (Language.ring.sum Language.order).Term (α ⊕ Fin n))
    (s : SignType) : (t.signFormula s).IsQF := by
  first
  | cases s
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not

/-- The formula `t.signFormula s` holds exactly when the value of `t` has sign `s`. -/
@[simp]
theorem realize_signFormula {R : Type*} [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R]
    [(Language.ring.sum Language.order).OrderedStructure R]
    (t : (Language.ring.sum Language.order).Term (α ⊕ Fin n)) (s : SignType) (v : α → R)
    (xs : Fin n → R) :
    (t.signFormula s).Realize v xs ↔ SignType.sign (t.realize (Sum.elim v xs)) = s := by
  first
  | have h0 : (func (Sum.inl Ring.zeroFunc) ![] :
        (Language.ring.sum Language.order).Term (α ⊕ Fin n)).realize (Sum.elim v xs) = 0 := by
      simp [realize_eq_aeval_toMvPolynomial]
    cases s <;>
      simp [signFormula, h0, relMap_leSymb (L := Language.ring.sum Language.order),
        sign_eq_neg_one_iff, sign_eq_one_iff]

end FirstOrder.Language.Term

namespace FirstOrder.Language.BoundedFormula

variable {α : Type*} {n : ℕ}

/-- A **quantifier-free formula is a sign condition**. For a quantifier-free formula `φ` of
ordered rings there are finitely many integer polynomials `p i` in the free and bound variables of
`φ`, and a condition `Φ` on their signs, such that in every commutative ring with a compatible
linear order `φ` holds exactly when `Φ` holds of the signs of the values of the `p i`. -/
theorem IsQF.exists_realize_iff_sign {φ : (Language.ring.sum Language.order).BoundedFormula α n}
    (hφ : φ.IsQF) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (α ⊕ Fin n) ℤ) (Φ : (Fin m → SignType) → Prop),
      ∀ (R : Type u) [CommRing R] [Ring.CompatibleRing R] [Language.order.Structure R]
        [LinearOrder R] [IsOrderedAddMonoid R]
        [(Language.ring.sum Language.order).OrderedStructure R] (v : α → R) (xs : Fin n → R),
        φ.Realize v xs ↔ Φ fun i ↦ SignType.sign (aeval (Sum.elim v xs) (p i)) := by
  first
  | induction hφ with
    | falsum => exact ⟨0, finZeroElim, fun _ ↦ False, fun _ _ _ _ _ _ _ _ _ ↦ realize_bot⟩
    | of_isAtomic h =>
      cases h with
      | equal t₁ t₂ =>
        -- `t₁ = t₂` holds exactly when `t₁ - t₂` has sign zero.
        refine ⟨1, ![t₁.toMvPolynomial - t₂.toMvPolynomial], fun s ↦ s 0 = 0,
          fun _ _ _ _ _ _ _ v xs ↦ ?_⟩
        simp [Term.realize_eq_aeval_toMvPolynomial, sub_eq_zero]
      | rel r ts =>
        -- The ring language has no relation symbols; the only one of the order language is `≤`,
        -- and `t₁ ≤ t₂` holds exactly when `t₁ - t₂` is not positive.
        rcases r with r | r
        · exact nomatch r
        · cases r
          refine ⟨1, ![(ts 0).toMvPolynomial - (ts 1).toMvPolynomial], fun s ↦ s 0 ≠ 1,
            fun _ _ _ _ _ _ _ v xs ↦ ?_⟩
          refine (relMap_leSymb (L := Language.ring.sum Language.order) _).trans ?_
          simp [Term.realize_eq_aeval_toMvPolynomial, sign_eq_one_iff]
    | imp _ _ ih₁ ih₂ =>
      -- Concatenate the two lists of polynomials.
      obtain ⟨m₁, p₁, Φ₁, h₁⟩ := ih₁
      obtain ⟨m₂, p₂, Φ₂, h₂⟩ := ih₂
      refine ⟨m₁ + m₂, Fin.append p₁ p₂,
        fun s ↦ Φ₁ (fun i ↦ s (Fin.castAdd m₂ i)) → Φ₂ (fun j ↦ s (Fin.natAdd m₁ j)),
        fun R _ _ _ _ _ _ v xs ↦ ?_⟩
      simp only [realize_imp, h₁ R v xs, h₂ R v xs, Fin.append_left, Fin.append_right]

/-- A **sign condition is a quantifier-free formula**. For finitely many integer polynomials
`p i` and a condition `Φ` on their signs there is a quantifier-free formula of ordered rings which,
in every commutative ring with a compatible linear order, holds exactly when `Φ` holds of the signs
of the values of the `p i`. -/
theorem exists_isQF_realize_iff_sign {ι : Type*} [Finite ι]
    (p : ι → MvPolynomial (α ⊕ Fin n) ℤ) (Φ : (ι → SignType) → Prop) :
    ∃ φ : (Language.ring.sum Language.order).BoundedFormula α n, φ.IsQF ∧
      ∀ (R : Type u) [CommRing R] [Ring.CompatibleRing R] [Language.order.Structure R]
        [LinearOrder R] [(Language.ring.sum Language.order).OrderedStructure R]
        (v : α → R) (xs : Fin n → R),
        φ.Realize v xs ↔ Φ fun i ↦ SignType.sign (aeval (Sum.elim v xs) (p i)) := by
  first
  | choose t ht using fun i ↦ Term.toMvPolynomial_surjective (p i)
    -- The disjunction, over the sign vectors `s` satisfying `Φ`, of the statements that the
    -- polynomials have the signs `s`.
    refine ⟨iSup fun s : {s // Φ s} ↦ iInf fun i ↦ (t i).signFormula (s.1 i),
      IsQF.iSup fun _ ↦ IsQF.iInf fun _ ↦ Term.isQF_signFormula _ _, fun R _ _ _ _ _ v xs ↦ ?_⟩
    simp only [realize_iSup, realize_iInf, Term.realize_signFormula,
      Term.realize_eq_aeval_toMvPolynomial, ht]
    exact ⟨fun ⟨s, hs⟩ ↦ (funext hs : _ = s.1) ▸ s.2, fun h ↦ ⟨⟨_, h⟩, fun _ ↦ rfl⟩⟩

end FirstOrder.Language.BoundedFormula
end -- closes the original EOF section from source line 46
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/ModelTheory/Algebra/OrderedRing/SignCondition.lean -/
