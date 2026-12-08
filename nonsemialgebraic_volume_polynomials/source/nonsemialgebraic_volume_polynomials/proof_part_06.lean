module

public import nonsemialgebraic_volume_polynomials.proof_part_05

set_option Elab.async false

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Roots.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Root sets and multiplicities

This file records several facts about the roots of a polynomial, either in its coefficient field
or after base change to a domain `E`.

First, the root set of a product of polynomials whose base changes to `E` are nonzero is the
union of the root sets of the factors. This is the lemma that decomposes the roots of a
polynomial along a factorisation, for instance the roots of a monic integer polynomial along its
monic irreducible factors. The same holds for the distinct roots of a finite product.
For a separable product, the root sets of the factors are pairwise disjoint.

Second, dividing a polynomial by the linear factor of a simple root removes exactly that root
from the root set. Here `a` only has to be a simple root in `E`: `f a` vanishes and `f' a` does
not vanish after mapping to `E`, so the map `F → E` need not be injective.

Third, translating the variable moves the roots: the roots of `f(X + t)` are the points `x`
with `x + t` a root of `f`, so `x ↦ x + t` is a bijection between the two root sets, and
`f(X + t)` is separable exactly when `f` is.

Fourth, if every root of a nonzero polynomial is among a family of points `θ i`, then its roots
are exactly the `θ i` in which it has positive multiplicity. Over a domain, a nonzero polynomial
has at least `k` roots, counted with multiplicity, exactly when it is divisible by a product of
`k` linear factors `X - x j`.

Fifth, the roots of a product of linear factors over a finite family are the values of the
family. For split monic polynomials, a relation `Multiset.Rel r` between the root multisets is
the same as a pair of enumerations of the roots, indexed by `Fin f.natDegree`, factoring the two
polynomials into linear factors with entries of equal index related by `r`.

Finally, the roots of a polynomial gcd form the multiset intersection of the roots of its
inputs. So when the inputs split, the degree of their gcd counts their common roots, each with
the minimum of its two multiplicities. In characteristic zero this identifies the degree lost to
the gcd with the derivative as the number of distinct roots.

## Main results

* `Polynomial.nodup_roots_of_forall_derivative_eval_ne_zero`: nonvanishing of the derivative at
  every rational root suffices for the rational root multiset to have no repetitions.
* `Polynomial.rootSet_mul`: the root set of a product of polynomials whose base changes to `E` are
  nonzero is the union of the root sets of the factors.
* `Polynomial.roots_prod_toFinset`: the distinct roots of a finite product of nonzero polynomials
  are those of the factors together.
* `Polynomial.aroots_prod_toFinset`: the distinct roots of a finite product of polynomials whose
  base changes to `E` are nonzero are those of the factors together.
* `Polynomial.Separable.pairwiseDisjoint_rootSet`: the factors of a separable product have
  pairwise disjoint root sets.
* `Polynomial.rootSet_divByMonic_X_sub_C`: if `f a = 0` and `f' a ≠ 0` in `E`, then the roots of
  `f /ₘ (X - C a)` are the roots of `f` other than `a`.
* `Polynomial.rootSet_comp_X_add_C`: the roots of `f(X + t)` are the roots of `f` moved by `-t`.
* `Polynomial.rootSetCompXAddCEquiv`: the bijection `x ↦ x + t` from the roots of `f(X + t)` to
  the roots of `f`.
* `Polynomial.separable_comp_X_add_C_iff`: `f(X + t)` is separable exactly when `f` is.
* `Polynomial.isRoot_iff_of_rootMultiplicity`: if every root of a nonzero polynomial is among
  the `θ i`, then its roots are the `θ i` in which it has positive multiplicity.
* `Polynomial.le_card_roots_iff_exists_prod_X_sub_C_dvd`: a nonzero polynomial over a domain has
  at least `k` roots exactly when it is divisible by a product of `k` linear factors.
* `Polynomial.roots_prod_X_sub_C_map`: the roots of a product of linear factors over a finite
  family are the values of the family.
* `Polynomial.roots_C_mul_prod_X_sub_C`: the roots of a nonzero constant times a product of
  linear factors over a finite family are the values of the family.
* `Polynomial.roots_eq_map_of_eq_C_mul_prod_X_sub_C`: the same for a nonzero polynomial presented
  as its leading coefficient times such a product.
* `Polynomial.Monic.rel_roots_iff_exists_prod_X_sub_C`: for split monic polynomials, the root
  multisets are related by `Multiset.Rel r` exactly when the polynomials factor over enumerations
  of their roots with entries of equal index related by `r`.
* `Polynomial.rootMultiplicity_gcd`: a root's multiplicity in a gcd is the minimum of its
  multiplicities in the two inputs.
* `Polynomial.card_roots_inter_eq_sum_min_rootMultiplicity`: the common roots counted with
  multiplicity in the multiset intersection are counted with the minimum of their two
  multiplicities.
* `Polynomial.natDegree_gcd_eq_card_roots_inter_of_splits`: the degree of the gcd of two nonzero
  polynomials, one of them split, is the number of their common roots counted with the minimum
  of their multiplicities.
* `Polynomial.natDegree_gcd_eq_card_aroots_inter`: the same count for the common roots in an
  algebraically closed field of two polynomials over a field `k`, with the gcd taken over `k`.
* `Polynomial.natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset`: over an
  algebraically closed field of characteristic zero, degree minus the degree of the derivative
  gcd counts distinct roots.
* `Polynomial.natDegree_sub_natDegree_gcd_derivative_eq_card_aroots_toFinset`: the same count for
  the distinct roots in such a field of a polynomial over a field `k`, with the gcd taken over
  `k`.
-/

public section

namespace TauCeti

open Finset Polynomial

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

/-- If the derivative is nonzero at every rational root, the rational root multiset has no
repetitions. Unlike separability, this imposes no condition on roots in larger fields. -/
theorem _root_.Polynomial.nodup_roots_of_forall_derivative_eval_ne_zero [IsDomain F]
    (h : ∀ x ∈ f.roots, f.derivative.eval x ≠ 0) : f.roots.Nodup := by
  first
  | classical
    refine Multiset.nodup_iff_count_le_one.mpr fun x ↦ ?_
    by_cases hx : x ∈ f.roots
    · have hd : f.derivative ≠ 0 := fun he ↦ h x hx (by simp [he])
      have hm := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero f x hd
      rw [rootMultiplicity_eq_zero (h x hx)] at hm
      rw [count_roots]
      omega
    · simp [Multiset.count_eq_zero_of_notMem hx]

/-- The root set of a product of polynomials is the union of the root sets of the factors,
provided neither factor vanishes after base change to `E`. -/
@[simp]
theorem _root_.Polynomial.rootSet_mul {g : F[X]} (hf : f.map (algebraMap F E) ≠ 0)
    (hg : g.map (algebraMap F E) ≠ 0) : (f * g).rootSet E = f.rootSet E ∪ g.rootSet E := by
  first
  | ext x
    simp only [Set.mem_union, mem_rootSet', Polynomial.map_mul, map_mul, mul_eq_zero, ne_eq, hf, hg,
      or_self, not_false_eq_true, true_and]

/-- The distinct roots of a finite product of nonzero polynomials are those of the factors
together. -/
theorem _root_.Polynomial.roots_prod_toFinset [IsDomain F] [DecidableEq F]
    {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (hf : ∀ k ∈ s, f k ≠ 0) :
    (s.prod f).roots.toFinset = s.biUnion fun k ↦ (f k).roots.toFinset := by
  first
  | classical
    rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hf), Finset.bind_toFinset, s.val_toFinset]

/-- The distinct roots in `E` of a finite product of polynomials are those of the factors together,
provided no factor vanishes after base change to `E`. -/
theorem _root_.Polynomial.aroots_prod_toFinset [DecidableEq E] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (hf : ∀ k ∈ s, (f k).map (algebraMap F E) ≠ 0) :
    ((∏ k ∈ s, f k).aroots E).toFinset = s.biUnion fun k ↦ ((f k).aroots E).toFinset := by
  first
  | ext z
    simp only [Multiset.mem_toFinset, Finset.mem_biUnion, mem_aroots', Polynomial.map_prod,
      Finset.prod_ne_zero_iff.2 hf, ne_eq, not_false_eq_true, true_and, map_prod,
      Finset.prod_eq_zero_iff]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, hf k hk, h⟩, fun ⟨k, hk, _, h⟩ ↦ ⟨k, hk, h⟩⟩

/-- The factors of a separable product have pairwise disjoint root sets: a common root of two
factors would be a repeated root of the product. Together with `Polynomial.rootSet_prod`, the
root set of the product is the disjoint union of the root sets of the factors. -/
theorem _root_.Polynomial.Separable.pairwiseDisjoint_rootSet {ι : Type*} {s : Finset ι}
    {g : ι → F[X]} (hsep : (∏ i ∈ s, g i).Separable) :
    (s : Set ι).PairwiseDisjoint fun i => (g i).rootSet E := by
  first
  | classical
    intro i hi j hj hij
    refine Set.disjoint_left.mpr fun y hyi hyj => ?_
    have hdvd : g i * g j ∣ ∏ k ∈ s, g k := by
      rw [← Finset.prod_pair hij]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.insert_subset hi (by simpa using hj))
    obtain ⟨a, b, hab⟩ := (hsep.of_dvd hdvd).isCoprime
    have := congrArg (aeval y) hab
    simp [(mem_rootSet'.mp hyi).2, (mem_rootSet'.mp hyj).2] at this

/-- Removing the linear factor of a simple root `a` removes exactly that root: if, in `E`, `f a`
vanishes and `f' a` does not, then the roots of `f /ₘ (X - C a)` in `E` are the roots of `f`
other than `a`. -/
@[simp]
theorem _root_.Polynomial.rootSet_divByMonic_X_sub_C {a : F} (ha : algebraMap F E (f.eval a) = 0)
    (ha' : algebraMap F E (f.derivative.eval a) ≠ 0) :
    (f /ₘ (X - C a)).rootSet E = f.rootSet E \ {algebraMap F E a} := by
  first
    -- `a` is not a root of the quotient in `E`: the quotient takes the value `f' a` there.
  | have hq := congrArg (eval a) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f a)
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hq
    have hq0 : aeval (algebraMap F E a) (f /ₘ (X - C a)) ≠ 0 := by
      rwa [aeval_algebraMap_apply_eq_algebraMap_eval, hq]
    -- In `E`, `f = (X - C a) * (f /ₘ (X - C a))`, since the remainder `f a` vanishes there.
    have hmap : ((X - C a) * (f /ₘ (X - C a))).map (algebraMap F E) = f.map (algebraMap F E) := by
      rw [X_sub_C_mul_divByMonic_eq_sub_modByMonic, modByMonic_X_sub_C_eq_C_eval,
        Polynomial.map_sub, map_C, ha, C_0, sub_zero]
    -- So the roots of `f` are those of the two factors.
    have hsplit : f.rootSet E = (X - C a).rootSet E ∪ (f /ₘ (X - C a)).rootSet E := by
      rw [← rootSet_map E E f, ← hmap, rootSet_map, rootSet_mul ((monic_X_sub_C a).map _).ne_zero
        fun h ↦ hq0 (by rw [← eval_map_algebraMap, h, eval_zero])]
    -- The linear factor contributes only `a`, which is not a root of the quotient.
    ext x
    rw [hsplit]
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, (monic_X_sub_C a).mem_rootSet,
      map_sub, aeval_X, aeval_C, sub_eq_zero]
    constructor
    · exact fun hx ↦ ⟨Or.inr hx, fun hxa ↦ hq0 (hxa ▸ aeval_eq_zero_of_mem_rootSet hx)⟩
    · rintro ⟨hxa | hx, hxa'⟩
      · exact absurd hxa hxa'
      · exact hx

/-- The roots of `f(X + t)` are the points `x` with `x + t` a root of `f`. -/
theorem _root_.Polynomial.rootSet_comp_X_add_C (f : F[X]) (t : F) :
    (f.comp (X + C t)).rootSet E = (· + algebraMap F E t) ⁻¹' f.rootSet E := by
  first
  | ext x
    simp [mem_rootSet', Polynomial.map_comp, comp_X_add_C_ne_zero_iff, aeval_comp]

/-- The bijection `x ↦ x + t` from the roots of `f(X + t)` to the roots of `f`. -/
def _root_.Polynomial.rootSetCompXAddCEquiv (f : F[X]) (t : F) (E : Type*) [CommRing E]
    [IsDomain E] [Algebra F E] :
    (f.comp (X + C t)).rootSet E ≃ f.rootSet E :=
  (Equiv.addRight (algebraMap F E t)).subtypeEquiv fun x => by
    rw [rootSet_comp_X_add_C, Set.mem_preimage, Equiv.coe_addRight]

/-- The bijection `Polynomial.rootSetCompXAddCEquiv` adds `t`. -/
@[simp]
theorem _root_.Polynomial.coe_rootSetCompXAddCEquiv_apply (f : F[X]) (t : F)
    (x : (f.comp (X + C t)).rootSet E) :
    (rootSetCompXAddCEquiv f t E x : E) = x + algebraMap F E t :=
  (rfl)

/-- The inverse of `Polynomial.rootSetCompXAddCEquiv` subtracts `t`. -/
@[simp]
theorem _root_.Polynomial.coe_rootSetCompXAddCEquiv_symm_apply (f : F[X]) (t : F)
    (x : f.rootSet E) :
    ((rootSetCompXAddCEquiv f t E).symm x : E) = x - algebraMap F E t := by
  first
  | obtain ⟨y, rfl⟩ := (rootSetCompXAddCEquiv f t E).surjective x
    simp

/-- Translating the variable preserves separability. -/
theorem _root_.Polynomial.Separable.comp_X_add_C (hf : f.Separable) (t : F) :
    (f.comp (X + C t)).Separable := by
  first
  | rw [Separable, derivative_comp, derivative_X_add_C, one_mul]
    exact IsCoprime.map hf (compRingHom (X + C t))

/-- `f(X + t)` is separable exactly when `f` is. -/
@[simp]
theorem _root_.Polynomial.separable_comp_X_add_C_iff {t : F} :
    (f.comp (X + C t)).Separable ↔ f.Separable := by
  first
  | refine ⟨fun h => ?_, fun h => h.comp_X_add_C t⟩
    simpa [comp_assoc, add_assoc] using h.comp_X_add_C (-t)

/-- If every root of a nonzero polynomial `p` is some `θ i`, and the multiplicity of each `θ i`
as a root of `p` is `m i`, then the roots of `p` are the `θ i` with `0 < m i`. -/
theorem _root_.Polynomial.isRoot_iff_of_rootMultiplicity {ι : Type*} {p : F[X]} {θ : ι → F}
    {m : ι → ℕ} (hm : ∀ i, p.rootMultiplicity (θ i) = m i)
    (hθ : ∀ t, p.IsRoot t → ∃ i, θ i = t) (hp : p ≠ 0) (t : F) :
    p.IsRoot t ↔ ∃ i, θ i = t ∧ 0 < m i := by
  first
  | refine ⟨fun ht ↦ ?_, fun ⟨i, hi, hpos⟩ ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := hθ t ht
      exact ⟨i, rfl, hm i ▸ (rootMultiplicity_pos hp).2 ht⟩
    · rw [← hi, ← rootMultiplicity_pos hp, hm i]
      exact hpos

/-- A nonzero polynomial over a domain has at least `k` roots, counted with multiplicity, exactly
when it is divisible by `∏ j, (X - x j)` for some `x : Fin k → R`. This is
`Multiset.prod_X_sub_C_dvd_iff_le_roots` with the submultiset of roots listed by `Fin k`. -/
theorem _root_.Polynomial.le_card_roots_iff_exists_prod_X_sub_C_dvd {R : Type*} [CommRing R]
    [IsDomain R] {p : R[X]} (hp : p ≠ 0) {k : ℕ} :
    k ≤ p.roots.card ↔ ∃ x : Fin k → R, (∏ j, (X - C (x j))) ∣ p := by
  first
  | have key (x : Fin k → R) :
        ∏ j, (X - C (x j)) = ((univ.val.map x).map fun a ↦ X - C a).prod := by
      rw [prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
    constructor
    · -- List the first `k` roots.
      intro h
      set l := p.roots.toList
      have hl : k ≤ l.length := by simpa [l] using h
      refine ⟨fun j ↦ l[j.1], ?_⟩
      rw [key, Multiset.prod_X_sub_C_dvd_iff_le_roots hp, Fin.univ_val_map]
      conv_rhs => rw [← Multiset.coe_toList p.roots]
      have : List.ofFn (fun j : Fin k ↦ l[j.1]) = l.take k :=
        List.ext_getElem (by simp; omega) fun i _ _ ↦ by simp
      rw [this]
      exact Multiset.coe_le.2 (List.take_sublist k l).subperm
    · rintro ⟨x, hx⟩
      rw [key] at hx
      have := Polynomial.roots.le_of_dvd hp hx
      rw [roots_multiset_prod_X_sub_C] at this
      simpa using Multiset.card_le_card this

section Rel

variable [IsDomain F]

/-- The roots of the product of the linear factors of a finite family are the values of the
family, with multiplicity. -/
@[simp]
theorem _root_.Polynomial.roots_prod_X_sub_C_map {ι : Type*} (s : Finset ι) (x : ι → F) :
    (∏ i ∈ s, (X - C (x i))).roots = s.val.map x := by
  first
  | simp [roots_prod, X_sub_C_ne_zero, prod_ne_zero_iff]

/-- The roots of a nonzero constant times the product of the linear factors of a finite family are
the values of the family, with multiplicity. -/
theorem _root_.Polynomial.roots_C_mul_prod_X_sub_C {ι : Type*} (s : Finset ι) (x : ι → F) {c : F}
    (hc : c ≠ 0) : (C c * ∏ i ∈ s, (X - C (x i))).roots = s.val.map x := by
  first
  | rw [roots_C_mul _ hc, roots_prod_X_sub_C_map]

/-- The roots of a nonzero polynomial presented as its leading coefficient times the product of the
linear factors of a finite family are the values of the family, with multiplicity. -/
theorem _root_.Polynomial.roots_eq_map_of_eq_C_mul_prod_X_sub_C {ι : Type*} {s : Finset ι}
    {x : ι → F} {p : F[X]} (hp : p ≠ 0) (hpx : p = C p.leadingCoeff * ∏ i ∈ s, (X - C (x i))) :
    p.roots = s.val.map x := by
  first
  | rw [hpx]
    exact roots_C_mul_prod_X_sub_C s x (leadingCoeff_ne_zero.2 hp)

/-- **Matching roots as a multiset relation.** For split monic polynomials `f` and `g`, the root
multisets are related by `Multiset.Rel r` exactly when `f` and `g` are the products of the linear
factors of enumerations `a` and `b` of their roots, indexed by `Fin f.natDegree`, with
`r (a i) (b i)` for every `i`. -/
theorem _root_.Polynomial.Monic.rel_roots_iff_exists_prod_X_sub_C {f g : F[X]} (hf : f.Monic)
    (hg : g.Monic) (hfs : f.Splits) (hgs : g.Splits) {r : F → F → Prop} :
    f.roots.Rel r g.roots ↔ ∃ a b : Fin f.natDegree → F,
      f = ∏ i, (X - C (a i)) ∧ g = ∏ i, (X - C (b i)) ∧ ∀ i, r (a i) (b i) := by
  first
  | refine ⟨fun h => ?_, fun ⟨a, b, hfa, hgb, hab⟩ => ?_⟩
    · obtain ⟨n, a, b, hfa, hgb, hab⟩ := Multiset.rel_iff_exists_fin.1 h
      obtain rfl : n = f.natDegree := by simp [hfs.natDegree_eq_card_roots, hfa]
      exact ⟨a, b, eq_prod_X_sub_C_of_monic_of_roots_eq hf (by simp) hfa,
        eq_prod_X_sub_C_of_monic_of_roots_eq hg (by simp [hgs.natDegree_eq_card_roots, hgb]) hgb,
        hab⟩
    · exact Multiset.rel_iff_exists_fin.2 ⟨_, a, b,
        (congrArg roots hfa).trans (roots_prod_X_sub_C_map _ a),
        (congrArg roots hgb).trans (roots_prod_X_sub_C_map _ b), hab⟩

end Rel

section Inter

variable [IsDomain F] [DecidableEq F]

/-- The size of the multiset intersection of the roots of two polynomials is the sum, over their
distinct common roots, of the minimum of the two multiplicities. -/
theorem _root_.Polynomial.card_roots_inter_eq_sum_min_rootMultiplicity (p q : F[X]) :
    Multiset.card (p.roots ∩ q.roots) =
      ∑ x ∈ p.roots.toFinset ∩ q.roots.toFinset,
        min (p.rootMultiplicity x) (q.rootMultiplicity x) := by
  first
  | rw [← Multiset.sum_count_eq_card (s := p.roots.toFinset ∩ q.roots.toFinset)
      fun x hx => by simpa using Multiset.mem_inter.mp hx]
    simp [Multiset.count_inter, count_roots]

end Inter

section GCD

variable {K : Type*} [Field K] [DecidableEq K]

/-- The multiplicity of a root in the gcd of two nonzero polynomials is the minimum of its
multiplicities in the two polynomials. -/
theorem _root_.Polynomial.rootMultiplicity_gcd (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : K) :
    (EuclideanDomain.gcd p q).rootMultiplicity x =
      min (p.rootMultiplicity x) (q.rootMultiplicity x) := by
  first
  | have hg : EuclideanDomain.gcd p q ≠ 0 := by
      intro h
      exact hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
    apply le_antisymm
    · exact le_min
        (rootMultiplicity_le_rootMultiplicity_of_dvd hp (EuclideanDomain.gcd_dvd_left p q) x)
        (rootMultiplicity_le_rootMultiplicity_of_dvd hq (EuclideanDomain.gcd_dvd_right p q) x)
    · rw [le_rootMultiplicity_iff hg]
      apply EuclideanDomain.dvd_gcd
      · exact (le_rootMultiplicity_iff hp).mp (min_le_left _ _)
      · exact (le_rootMultiplicity_iff hq).mp (min_le_right _ _)

/-- The roots of the gcd of two nonzero polynomials are the multiset intersection of their roots.
Thus a common root occurs with the minimum of its two input multiplicities. -/
theorem _root_.Polynomial.roots_gcd (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    (EuclideanDomain.gcd p q).roots = p.roots ∩ q.roots := by
  first
  | ext x
    simp [count_roots, rootMultiplicity_gcd p q hp hq]

/-- **Multiplicity formula for common roots.** If `p` and `q` are nonzero and `p` splits, then
the degree of their gcd is the number of their common roots, each counted with the minimum of its
multiplicities in `p` and in `q`. -/
theorem _root_.Polynomial.natDegree_gcd_eq_card_roots_inter_of_splits {p q : K[X]} (hp : p ≠ 0)
    (hq : q ≠ 0) (hsplit : p.Splits) :
    (EuclideanDomain.gcd p q).natDegree = Multiset.card (p.roots ∩ q.roots) := by
  first
  | rw [← roots_gcd p q hp hq]
    exact (hsplit.of_dvd hp (EuclideanDomain.gcd_dvd_left p q)).natDegree_eq_card_roots

section CharZero

variable [CharZero K]

/-- In characteristic zero, the roots of a polynomial's derivative gcd, together with one copy
of each distinct root, recover all roots with multiplicity. -/
theorem _root_.Polynomial.roots_gcd_derivative_add_dedup (p : K[X]) :
    (EuclideanDomain.gcd p p.derivative).roots + p.roots.dedup = p.roots := by
  first
  | by_cases hdeg : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hdeg, roots_C, Multiset.dedup_zero, add_zero]
      simp
    · have hp : p ≠ 0 := fun h ↦ hdeg (h ▸ natDegree_zero)
      have hd : p.derivative ≠ 0 := derivative_ne_zero.mpr hdeg
      ext x
      rw [Multiset.count_add, count_roots, rootMultiplicity_gcd p p.derivative hp hd,
        count_roots]
      by_cases hx : p.IsRoot x
      · rw [derivative_rootMultiplicity_of_root hx]
        have hm : 0 < p.rootMultiplicity x := (rootMultiplicity_pos hp).mpr hx
        rw [Multiset.count_dedup, ite_eq_left ((mem_roots hp).mpr hx)]
        omega
      · have hm : p.rootMultiplicity x = 0 := rootMultiplicity_eq_zero hx
        have hmem : x ∉ p.roots := fun h => hx ((mem_roots hp).mp h)
        rw [hm, zero_min, Multiset.count_dedup, ite_eq_right hmem]

/-- For a split polynomial in characteristic zero, the number of distinct roots of a nonzero
polynomial is its degree minus the degree of its gcd with its derivative. -/
theorem _root_.Polynomial.natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset_of_splits
    {p : K[X]} (hp : p ≠ 0) (hsplit : p.Splits) :
    p.natDegree - (EuclideanDomain.gcd p p.derivative).natDegree = p.roots.toFinset.card := by
  first
  | by_cases hdeg : p.natDegree = 0
    · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
      rw [hdeg, hpC, roots_C]
      simp
    · have hsplitg : (EuclideanDomain.gcd p p.derivative).Splits :=
        hsplit.of_dvd hp (EuclideanDomain.gcd_dvd_left p p.derivative)
      have hcard := congrArg Multiset.card (roots_gcd_derivative_add_dedup p)
      rw [Multiset.card_add] at hcard
      rw [hsplit.natDegree_eq_card_roots, hsplitg.natDegree_eq_card_roots,
        Multiset.card_toFinset]
      omega

end CharZero

section IsAlgClosed

variable [IsAlgClosed K]

/-- **Multiplicity formula for common roots.** The degree of the gcd of two nonzero polynomials
over a field `k`, taken over `k`, is the number of their common roots in an algebraically closed
field `K`, each counted with the minimum of its two multiplicities. -/
theorem _root_.Polynomial.natDegree_gcd_eq_card_aroots_inter {k : Type*} [Field k]
    [DecidableEq k] [Algebra k K] {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (EuclideanDomain.gcd p q).natDegree = Multiset.card (p.aroots K ∩ q.aroots K) := by
  first
  | have hinj := (algebraMap k K).injective
    rw [aroots_def, aroots_def, ← natDegree_gcd_eq_card_roots_inter_of_splits
      ((Polynomial.map_ne_zero_iff hinj).2 hp) ((Polynomial.map_ne_zero_iff hinj).2 hq)
      (IsAlgClosed.splits _), gcd_map, natDegree_map]

variable [CharZero K]

/-- Over an algebraically closed field of characteristic zero, the number of distinct roots of a
nonzero polynomial is its degree minus the degree of its gcd with its derivative. -/
theorem _root_.Polynomial.natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset
    {p : K[X]} (hp : p ≠ 0) :
    p.natDegree - (EuclideanDomain.gcd p p.derivative).natDegree = p.roots.toFinset.card :=
  natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset_of_splits hp
    (IsAlgClosed.splits p)

/-- The number of distinct roots of a nonzero polynomial over a field `k` in an algebraically
closed field `K` of characteristic zero is its degree minus the degree of its gcd with its
derivative, both taken over `k`. -/
theorem _root_.Polynomial.natDegree_sub_natDegree_gcd_derivative_eq_card_aroots_toFinset
    {k : Type*} [Field k] [DecidableEq k] [Algebra k K] {p : k[X]} (hp : p ≠ 0) :
    p.natDegree - (EuclideanDomain.gcd p p.derivative).natDegree =
      (p.aroots K).toFinset.card := by
  first
  | rw [aroots_def, ← natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset
      ((Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 hp), derivative_map, gcd_map,
      natDegree_map, natDegree_map]

end IsAlgClosed

end GCD

end TauCeti
end -- closes the original EOF section from source line 98
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Roots.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Projection/Collins.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The Collins projection set

For a finite family `F` of univariate polynomials over a commutative ring `R`, the Collins
projection `F.collinsProjection` is a finite subset of `R`. Write `T` for the set of all reducta
of all members of `F`. The projection contains

* every coefficient `r.coeff i`, `i ≤ r.natDegree`, of every `r ∈ T`;
* every principal subresultant coefficient of `r` and `r.derivative` for `r ∈ T`;
* every principal subresultant coefficient of `r` and `s` for `r, s ∈ T`,

where the principal subresultant coefficients are taken at the actual degrees of the reducta,
at every index from zero through the smaller of the two degrees. Zero and constant entries, and
pairs coming from the same member of `F`, are retained: this gives a simple finite superset of
Collins' projection which needs no preprocessing of the family.

The intended coefficient ring is `R = MvPolynomial (Fin n) A`, so that `F` is a family of
polynomials in one distinguished variable over the base coordinates. Specializing the base
coordinates is a ring homomorphism `φ : R →+* S`, and it can lower degrees. Truncation and
principal coefficients are taken *before* specialization, and the reducta account for every
possible drop in degree. The coefficients of `p.map φ` are the images of the coefficients of
`p`, which lie in the projection. For commutative-ring targets, the specialization lemmas show
that pairwise principal subresultant coefficients at the actual specialized degrees are also
images under `φ` of elements of the projection; the derivative case requires an additively
torsion-free target. Thus the signs of the projection at a base point determine the degrees of
the specialized polynomials and, through the subresultant gcd criterion, the degrees of their
pairwise gcds and of their gcds with their derivatives. This is how the projection enters
Collins' delineability theorem.

The last section compares two specializations under which the same elements of the projection
vanish, for instance evaluation at two points of a base set on which the projection is
sign-invariant. Degrees and nullified members agree for arbitrary semiring targets. Pairwise
principal subresultant coefficients have the same zero patterns for commutative-ring targets;
the derivative case requires additively torsion-free targets. Pairwise gcd degrees agree for
field targets, and gcd degrees with derivatives agree for additively torsion-free field targets.
In characteristic-zero fields, a member that splits under both specializations has the same
number of distinct roots; algebraically closed fields satisfy the splitting hypotheses.

## Main definitions and results

* `Finset.collinsProjection`: the Collins projection set of a finite family.
* `Finset.mem_collinsProjection`: the explicit description of its elements.
* `Finset.collinsProjection_mono`: the projection is monotone in the family.
* `Finset.collinsProjection_image_map`: an injective coefficient map commutes with projection.
* `Finset.collinsProjection_image_finSuccEquiv'_map`,
  `Finset.collinsProjection_image_finSuccEquiv_map`: for a family of polynomials in `n + 1`
  variables, singling out a variable and projecting commutes with an injective coefficient map.
  In particular the projection of a family with integer coefficients, viewed over `ℝ`, is the
  image of the projection computed entirely over `ℤ`.
* `Finset.psc_map_mem_image_collinsProjection`,
  `Finset.psc_map_derivative_mem_image_collinsProjection`: principal subresultant coefficients
  of specialized polynomials, at the specialized degrees, come from the projection. The
  derivative case requires an additively torsion-free target.
* `Finset.natDegree_map_eq_of_collinsProjection`, `Finset.map_eq_zero_iff_of_collinsProjection`:
  two specializations into arbitrary semirings under which the same elements of the projection
  vanish give every member of the family the same degree, and nullify the same members.
* `Finset.natDegree_gcd_map_eq_of_collinsProjection`,
  `Finset.natDegree_gcd_map_derivative_eq_of_collinsProjection`: under the same hypothesis, the
  specialized pairwise gcds have the same degrees over fields. The gcds with derivatives have
  the same degrees over additively torsion-free fields.
* `Finset.card_roots_toFinset_map_eq_of_collinsProjection_of_splits`: over characteristic-zero
  fields, a member that splits under both specializations has the same number of distinct roots.
* `Finset.card_roots_toFinset_map_eq_of_collinsProjection`: the algebraically closed case.

## References

* G. E. Collins, *Quantifier elimination for real closed fields by cylindrical algebraic
  decomposition*, Lecture Notes in Computer Science 33 (1975), 134–183.
* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Chapters 5 and 11.
* D. Jovanović, *Solving Non-Linear Arithmetic*, dissertation, New York University, 2012,
  Definition 2.5 and Theorem 2.6.
-/

public section

open Polynomial

namespace Finset

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Collins projection of a finite family of polynomials. With `T` the set of all reducta of
members of `F`, it consists of all coefficients of members of `T`, and the principal
subresultant coefficients of `(r, r.derivative)` and of `(r, s)` for `r, s ∈ T`, at the actual
degrees of these polynomials and at every index through the smaller degree. -/
noncomputable def collinsProjection (F : Finset R[X]) : Finset R := by
  first
  | classical
    let T := F.biUnion reducta
    exact (T.biUnion fun r ↦ (range (r.natDegree + 1)).image r.coeff) ∪
      (T.biUnion fun r ↦ (range (min r.natDegree r.derivative.natDegree + 1)).image
        (psc r r.derivative r.natDegree r.derivative.natDegree)) ∪
      T.biUnion fun r ↦ T.biUnion fun s ↦ (range (min r.natDegree s.natDegree + 1)).image
        (psc r s r.natDegree s.natDegree)

/-- The elements of the Collins projection: coefficients of reducta, principal subresultant
coefficients of a reductum and its derivative, and principal subresultant coefficients of two
reducta, all at actual degrees. -/
theorem mem_collinsProjection {F : Finset R[X]} {a : R} :
    a ∈ F.collinsProjection ↔
      (∃ p ∈ F, ∃ r ∈ p.reducta, ∃ i ≤ r.natDegree, r.coeff i = a) ∨
      (∃ p ∈ F, ∃ r ∈ p.reducta, ∃ j ≤ min r.natDegree r.derivative.natDegree,
        psc r r.derivative r.natDegree r.derivative.natDegree j = a) ∨
      ∃ p ∈ F, ∃ r ∈ p.reducta, ∃ q ∈ F, ∃ s ∈ q.reducta, ∃ j ≤ min r.natDegree s.natDegree,
        psc r s r.natDegree s.natDegree j = a := by
  first
  | classical
    simp only [collinsProjection, mem_union, mem_biUnion, mem_image, mem_range, Nat.lt_succ_iff,
      or_assoc]
    grind

/-- Every coefficient of a reductum of a member of the family, up to its degree, lies in the
Collins projection. -/
theorem coeff_mem_collinsProjection {F : Finset R[X]} {p r : R[X]} (hp : p ∈ F)
    (hr : r ∈ p.reducta) {i : ℕ} (hi : i ≤ r.natDegree) : r.coeff i ∈ F.collinsProjection :=
  mem_collinsProjection.2 <| Or.inl ⟨p, hp, r, hr, i, hi, rfl⟩

/-- The principal subresultant coefficients of a reductum of a member of the family and its
derivative, at their actual degrees, lie in the Collins projection. -/
theorem psc_derivative_mem_collinsProjection {F : Finset R[X]} {p r : R[X]} (hp : p ∈ F)
    (hr : r ∈ p.reducta) {j : ℕ} (hj : j ≤ min r.natDegree r.derivative.natDegree) :
    psc r r.derivative r.natDegree r.derivative.natDegree j ∈ F.collinsProjection :=
  mem_collinsProjection.2 <| Or.inr <| Or.inl ⟨p, hp, r, hr, j, hj, rfl⟩

/-- The principal subresultant coefficients of two reducta of members of the family, at their
actual degrees, lie in the Collins projection. -/
theorem psc_mem_collinsProjection {F : Finset R[X]} {p q r s : R[X]} (hp : p ∈ F)
    (hr : r ∈ p.reducta) (hq : q ∈ F) (hs : s ∈ q.reducta) {j : ℕ}
    (hj : j ≤ min r.natDegree s.natDegree) :
    psc r s r.natDegree s.natDegree j ∈ F.collinsProjection :=
  mem_collinsProjection.2 <| Or.inr <| Or.inr ⟨p, hp, r, hr, q, hq, s, hs, j, hj, rfl⟩

/-- The Collins projection of the empty family is empty. -/
@[simp]
theorem collinsProjection_empty : (∅ : Finset R[X]).collinsProjection = ∅ := by
  first
  | ext a
    simp [mem_collinsProjection]

/-- Enlarging the family enlarges its Collins projection. -/
@[gcongr]
theorem collinsProjection_mono {F G : Finset R[X]} (h : F ⊆ G) :
    F.collinsProjection ⊆ G.collinsProjection := by
  first
  | intro a ha
    rw [mem_collinsProjection] at ha ⊢
    rcases ha with ⟨p, hp, r, hr, i, hi, rfl⟩ | ⟨p, hp, r, hr, j, hj, rfl⟩ |
      ⟨p, hp, r, hr, q, hq, s, hs, j, hj, rfl⟩
    · exact Or.inl ⟨p, h hp, r, hr, i, hi, rfl⟩
    · exact Or.inr <| Or.inl ⟨p, h hp, r, hr, j, hj, rfl⟩
    · exact Or.inr <| Or.inr ⟨p, h hp, r, hr, q, h hq, s, hs, j, hj, rfl⟩

open scoped Classical in
/-- An injective coefficient map commutes with the Collins projection. Injectivity preserves the
degrees of all reducta and of their derivatives, so the principal subresultant coefficients are
taken at the same formal bounds before and after the map. Without injectivity degrees can drop,
and the two sides use different bounds. -/
theorem collinsProjection_image_map {φ : R →+* S} (hφ : Function.Injective φ)
    (F : Finset R[X]) :
    (F.image (Polynomial.map φ)).collinsProjection = F.collinsProjection.image φ := by
  first
  | have hdeg (r : R[X]) : (r.map φ).natDegree = r.natDegree := natDegree_map_eq_of_injective hφ r
    have hcoeff (r : R[X]) : (r.map φ).coeff = φ ∘ r.coeff := funext (coeff_map φ)
    have hpsc (r s : R[X]) (m n : ℕ) : psc (r.map φ) (s.map φ) m n = φ ∘ psc r s m n :=
      funext (psc_map_map φ r s m n)
    simp only [collinsProjection, image_union, image_biUnion, biUnion_image, biUnion_biUnion,
      reducta_map, image_image, hdeg, derivative_map, hpsc, hcoeff]

section MvPolynomial

variable {n : ℕ} [DecidableEq (MvPolynomial (Fin n) S)] [DecidableEq (MvPolynomial (Fin n) R)[X]]
  [DecidableEq (MvPolynomial (Fin n) S)[X]]

/-- **Projection of multivariate families along an injective coefficient map.** Let `P` be a
finite family of polynomials in the variables `X 0, …, X n` over `R`, viewed as polynomials in
the distinguished variable `X i` over the polynomials in the other variables. Mapping the
coefficients along an injective `φ : R →+* S` before singling out `X i` gives a family whose
Collins projection is the image of the Collins projection computed over `R`. -/
theorem collinsProjection_image_finSuccEquiv'_map {φ : R →+* S} (hφ : Function.Injective φ)
    (P : Finset (MvPolynomial (Fin (n + 1)) R)) (i : Fin (n + 1)) :
    (P.image fun f ↦ MvPolynomial.finSuccEquiv' S i (f.map φ)).collinsProjection =
      (P.image (MvPolynomial.finSuccEquiv' R i)).collinsProjection.image (MvPolynomial.map φ) := by
  first
    -- `collinsProjection_image_map` is stated with classical `DecidableEq` instances; `convert`
    -- identifies them with the ones here, leaving the two descriptions of the mapped family.
  | convert collinsProjection_image_map (MvPolynomial.map_injective φ hφ) _ using 2
    ext
    simp [MvPolynomial.finSuccEquiv'_map]

/-- **Projection of multivariate families along an injective coefficient map**, for the
distinguished variable `X 0` singled out by `MvPolynomial.finSuccEquiv`. For
`φ = Int.castRingHom ℝ`, this says that the Collins projection of a family of polynomials with
integer coefficients, read over `ℝ`, is the image of the Collins projection computed entirely
over `ℤ`. -/
theorem collinsProjection_image_finSuccEquiv_map {φ : R →+* S} (hφ : Function.Injective φ)
    (P : Finset (MvPolynomial (Fin (n + 1)) R)) :
    (P.image fun f ↦ MvPolynomial.finSuccEquiv S n (f.map φ)).collinsProjection =
      (P.image (MvPolynomial.finSuccEquiv R n)).collinsProjection.image (MvPolynomial.map φ) := by
  first
  | simpa only [MvPolynomial.finSuccEquiv'_zero] using
      collinsProjection_image_finSuccEquiv'_map hφ P 0

end MvPolynomial

/-- **Specialization of principal subresultant coefficients.** For members `p, q` of the family
and any coefficient map `φ`, the principal subresultant coefficients of `p.map φ` and `q.map φ`
at their actual degrees are images of elements of the Collins projection. The witnesses are the
corresponding coefficients of the reducta cut off just above the specialized degrees. -/
theorem psc_map_mem_image_collinsProjection [DecidableEq S] (φ : R →+* S) {F : Finset R[X]}
    {p q : R[X]} (hp : p ∈ F) (hq : q ∈ F) {j : ℕ}
    (hj : j ≤ min (p.map φ).natDegree (q.map φ).natDegree) :
    psc (p.map φ) (q.map φ) (p.map φ).natDegree (q.map φ).natDegree j ∈
      F.collinsProjection.image φ := by
  first
  | have hr := natDegree_reductum_natDegree_map_add_one φ p
    have hs := natDegree_reductum_natDegree_map_add_one φ q
    refine mem_image.2 ⟨_, psc_mem_collinsProjection hp (p.reductum_mem_reducta _) hq
      (q.reductum_mem_reducta _) (j := j) (by rwa [hr, hs]), ?_⟩
    rw [← psc_map_map, map_reductum_natDegree_map_add_one, map_reductum_natDegree_map_add_one,
      hr, hs]

/-- **Specialization of derivative principal subresultant coefficients.** For a member `p` of the
family and a coefficient map `φ` into an additively torsion-free ring, the principal subresultant
coefficients of `p.map φ` and its derivative at their actual degrees are images of elements of the
Collins projection. Torsion-freeness ensures that the specialized derivative has the expected
degree; in positive characteristic the derivative of a reductum can drop further in degree under
specialization. -/
theorem psc_map_derivative_mem_image_collinsProjection [HasUniqueDiv S] [DecidableEq S]
    (φ : R →+* S) {F : Finset R[X]} {p : R[X]} (hp : p ∈ F) {j : ℕ}
    (hj : j ≤ min (p.map φ).natDegree (p.map φ).derivative.natDegree) :
    psc (p.map φ) (p.map φ).derivative (p.map φ).natDegree (p.map φ).derivative.natDegree j ∈
      F.collinsProjection.image φ := by
  first
  | set r := p.reductum ((p.map φ).natDegree + 1)
    have hmap : r.map φ = p.map φ := map_reductum_natDegree_map_add_one φ p
    have hr : r.natDegree = (p.map φ).natDegree := natDegree_reductum_natDegree_map_add_one φ p
    have hr' : r.derivative.natDegree = (p.map φ).derivative.natDegree := by
      rw [← hmap, derivative_map,
        natDegree_map_derivative_eq_of_natDegree_map_eq (by rw [hmap, hr])]
    refine mem_image.2 ⟨_, psc_derivative_mem_collinsProjection hp (p.reductum_mem_reducta _)
      (j := j) (by rwa [hr, hr']), ?_⟩
    rw [← psc_map_map, ← derivative_map, hmap, hr, hr']

/-! ### Invariance of the specialized family

Throughout, `φ` and `ψ` are two specializations under which the same elements of the Collins
projection vanish. Nullification and degree invariance allow arbitrary semiring targets. The zero
patterns of pairwise principal subresultant coefficients agree for commutative-ring targets,
with additively torsion-free targets required for the derivative case. Pairwise gcd degrees agree
for field targets, and gcd degrees with derivatives agree for additively torsion-free field
targets. Root-count invariance requires characteristic-zero fields and splitting of the member
under both specializations; the algebraically closed case follows. -/

section Invariance

section

variable {A B : Type*} [Semiring A] [Semiring B] {φ : R →+* A} {ψ : R →+* B} {F : Finset R[X]}
  {p q : R[X]}

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then a member of the
family is nullified by `φ` exactly when it is nullified by `ψ`. -/
theorem map_eq_zero_iff_of_collinsProjection
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) :
    p.map φ = 0 ↔ p.map ψ = 0 :=
  map_eq_zero_iff_of_map_coeff_eq_zero_iff fun _ hi ↦
    h _ (coeff_mem_collinsProjection hp p.self_mem_reducta hi)

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then every member of
the family has the same degree after either specialization. -/
theorem natDegree_map_eq_of_collinsProjection
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) :
    (p.map φ).natDegree = (p.map ψ).natDegree :=
  natDegree_map_eq_of_map_coeff_eq_zero_iff fun _ hi ↦
    h _ (coeff_mem_collinsProjection hp p.self_mem_reducta hi)

/-- A single reductum of a member of the family specializes to the member under both `φ` and `ψ`,
and its own degree is the specialized degree under each of them. -/
private theorem exists_mem_reducta_map_eq_and_map_eq
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) :
    ∃ r ∈ p.reducta, r.natDegree = (p.map φ).natDegree ∧ r.natDegree = (p.map ψ).natDegree ∧
      r.map φ = p.map φ ∧ r.map ψ = p.map ψ := by
  first
  | have hdeg := natDegree_map_eq_of_collinsProjection h hp
    refine ⟨_, p.reductum_mem_reducta _, natDegree_reductum_natDegree_map_add_one φ p, ?_,
      map_reductum_natDegree_map_add_one φ p, ?_⟩ <;> rw [hdeg]
    exacts [natDegree_reductum_natDegree_map_add_one ψ p, map_reductum_natDegree_map_add_one ψ p]

end

variable {A B : Type*} [CommRing A] [CommRing B] {φ : R →+* A} {ψ : R →+* B} {F : Finset R[X]}
  {p q : R[X]}

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then for two members
of the family the principal subresultant coefficients of their specializations, at the
specialized degrees, vanish at the same indices. -/
theorem psc_map_eq_zero_iff_of_collinsProjection
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) (hq : q ∈ F) {j : ℕ}
    (hj : j ≤ min (p.map φ).natDegree (q.map φ).natDegree) :
    psc (p.map φ) (q.map φ) (p.map φ).natDegree (q.map φ).natDegree j = 0 ↔
      psc (p.map ψ) (q.map ψ) (p.map ψ).natDegree (q.map ψ).natDegree j = 0 := by
  first
  | obtain ⟨r, hrT, hrφd, hrψd, hrφ, hrψ⟩ := exists_mem_reducta_map_eq_and_map_eq h hp
    obtain ⟨s, hsT, hsφd, hsψd, hsφ, hsψ⟩ := exists_mem_reducta_map_eq_and_map_eq h hq
    have hc := psc_mem_collinsProjection hp hrT hq hsT (j := j) (by rwa [hrφd, hsφd])
    -- Both sides are the images under `φ` and `ψ` of the projection element `hc`, since `r` and
    -- `s` specialize to `p` and `q` with the same degrees.
    have eφ : φ (psc r s r.natDegree s.natDegree j) =
        psc (p.map φ) (q.map φ) (p.map φ).natDegree (q.map φ).natDegree j := by
      simp only [← psc_map_map, hrφ, hsφ, hrφd, hsφd]
    have eψ : ψ (psc r s r.natDegree s.natDegree j) =
        psc (p.map ψ) (q.map ψ) (p.map ψ).natDegree (q.map ψ).natDegree j := by
      simp only [← psc_map_map, hrψ, hsψ, hrψd, hsψd]
    rw [← eφ, ← eψ]
    exact h _ hc

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then for a member of
the family the principal subresultant coefficients of its specialization and their derivative,
at the specialized degrees, vanish at the same indices. The targets are additively torsion-free,
so that the derivative of a specialization has the expected degree. -/
theorem psc_map_derivative_eq_zero_iff_of_collinsProjection [HasUniqueDiv A]
    [HasUniqueDiv B] (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F)
    {j : ℕ} (hj : j ≤ min (p.map φ).natDegree (p.map φ).derivative.natDegree) :
    psc (p.map φ) (p.map φ).derivative (p.map φ).natDegree (p.map φ).derivative.natDegree j = 0 ↔
      psc (p.map ψ) (p.map ψ).derivative (p.map ψ).natDegree
        (p.map ψ).derivative.natDegree j = 0 := by
  first
  | obtain ⟨r, hrT, hrφd, hrψd, hrφ, hrψ⟩ := exists_mem_reducta_map_eq_and_map_eq h hp
    -- Over torsion-free targets, `r` keeps its derivative degree under both specializations.
    have hrφd' : r.derivative.natDegree = (p.map φ).derivative.natDegree := by
      rw [← hrφ, derivative_map, natDegree_map_derivative_eq_of_natDegree_map_eq (hrφ ▸ hrφd.symm)]
    have hrψd' : r.derivative.natDegree = (p.map ψ).derivative.natDegree := by
      rw [← hrψ, derivative_map, natDegree_map_derivative_eq_of_natDegree_map_eq (hrψ ▸ hrψd.symm)]
    have hc := psc_derivative_mem_collinsProjection hp hrT (j := j) (by rwa [hrφd, hrφd'])
    -- Both sides are the images under `φ` and `ψ` of the projection element `hc`.
    have eφ : φ (psc r r.derivative r.natDegree r.derivative.natDegree j) =
        psc (p.map φ) (p.map φ).derivative (p.map φ).natDegree
          (p.map φ).derivative.natDegree j := by
      simp only [← psc_map_map, ← derivative_map, hrφ, hrφd, hrφd']
    have eψ : ψ (psc r r.derivative r.natDegree r.derivative.natDegree j) =
        psc (p.map ψ) (p.map ψ).derivative (p.map ψ).natDegree
          (p.map ψ).derivative.natDegree j := by
      simp only [← psc_map_map, ← derivative_map, hrψ, hrψd, hrψd']
    rw [← eφ, ← eψ]
    exact h _ hc

end Invariance

section Field

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] {φ : R →+* K}
  {ψ : R →+* L} {F : Finset R[X]} {p q : R[X]}

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then for any two
members of the family the gcds of their specializations have the same degree. -/
theorem natDegree_gcd_map_eq_of_collinsProjection
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) (hq : q ∈ F) :
    (EuclideanDomain.gcd (p.map φ) (q.map φ)).natDegree =
      (EuclideanDomain.gcd (p.map ψ) (q.map ψ)).natDegree := by
  first
  | rcases eq_or_ne (p.map ψ) 0 with hp0 | hp0
    · rw [hp0, (map_eq_zero_iff_of_collinsProjection h hp).2 hp0, EuclideanDomain.gcd_zero_left,
        EuclideanDomain.gcd_zero_left, natDegree_map_eq_of_collinsProjection h hq]
    rcases eq_or_ne (q.map ψ) 0 with hq0 | hq0
    · rw [hq0, (map_eq_zero_iff_of_collinsProjection h hq).2 hq0, EuclideanDomain.gcd_zero_right,
        EuclideanDomain.gcd_zero_right, natDegree_map_eq_of_collinsProjection h hp]
    refine natDegree_gcd_eq_of_psc_eq_zero_iff hp0 hq0 fun j hj => ?_
    refine psc_map_eq_zero_iff_of_collinsProjection h hp hq ?_
    rwa [natDegree_map_eq_of_collinsProjection h hp, natDegree_map_eq_of_collinsProjection h hq]

/-- If the same elements of the Collins projection vanish under `φ` and `ψ`, then for every member
of the family the gcd of its specialization with its derivative has the same degree under both
specializations. The targets are additively torsion-free. -/
theorem natDegree_gcd_map_derivative_eq_of_collinsProjection [HasUniqueDiv K]
    [HasUniqueDiv L]
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) :
    (EuclideanDomain.gcd (p.map φ) (p.map φ).derivative).natDegree =
      (EuclideanDomain.gcd (p.map ψ) (p.map ψ).derivative).natDegree := by
  first
  | have hdeg := natDegree_map_eq_of_collinsProjection h hp
    rcases eq_or_ne (p.map ψ).derivative 0 with h0 | h0
    · have h0' : (p.map φ).derivative = 0 := by
        rw [derivative_eq_zero, hdeg, ← derivative_eq_zero, h0]
      rw [h0, h0', EuclideanDomain.gcd_zero_right, EuclideanDomain.gcd_zero_right, hdeg]
    have hp0 : p.map ψ ≠ 0 := fun hp0 => h0 (by rw [hp0, derivative_zero])
    refine natDegree_gcd_eq_of_psc_eq_zero_iff hp0 h0 fun j hj => ?_
    refine psc_map_derivative_eq_zero_iff_of_collinsProjection h hp ?_
    rwa [natDegree_derivative, hdeg, ← natDegree_derivative]

/-- If two specializations into characteristic-zero fields nullify the same elements of the
Collins projection and a member splits under both specializations, then it has the same number of
distinct roots after either specialization. The zero polynomial has an empty root multiset by
convention. -/
theorem card_roots_toFinset_map_eq_of_collinsProjection_of_splits [CharZero K] [CharZero L]
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F)
    (hφ : (p.map φ).Splits) (hψ : (p.map ψ).Splits) :
    (p.map φ).roots.toFinset.card = (p.map ψ).roots.toFinset.card := by
  first
  | rcases eq_or_ne (p.map ψ) 0 with h0 | h0
    · simp [h0, (map_eq_zero_iff_of_collinsProjection h hp).2 h0]
    rw [← natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset_of_splits h0 hψ,
      ← natDegree_sub_natDegree_gcd_derivative_eq_card_roots_toFinset_of_splits
        ((map_eq_zero_iff_of_collinsProjection h hp).not.2 h0) hφ,
      natDegree_map_eq_of_collinsProjection h hp,
      natDegree_gcd_map_derivative_eq_of_collinsProjection h hp]

/-- If the same elements of the Collins projection vanish under specializations `φ` and `ψ` into
algebraically closed fields of characteristic zero, then every member of the family has the same
number of distinct roots after either specialization. A member nullified by one is nullified by
both, and `Polynomial.roots` of the zero polynomial is empty by convention, so both counts are
then zero. -/
theorem card_roots_toFinset_map_eq_of_collinsProjection [CharZero K] [CharZero L]
    [IsAlgClosed K] [IsAlgClosed L]
    (h : ∀ a ∈ F.collinsProjection, φ a = 0 ↔ ψ a = 0) (hp : p ∈ F) :
    (p.map φ).roots.toFinset.card = (p.map ψ).roots.toFinset.card :=
  card_roots_toFinset_map_eq_of_collinsProjection_of_splits h hp
    (IsAlgClosed.splits _) (IsAlgClosed.splits _)

end Field

end Finset
end -- closes the original EOF section from source line 90
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Projection/Collins.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/Polynomial.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Subresultant polynomials

This file defines the fixed-bound subresultant polynomial of two polynomials.  At a strict index
`j < min m n`, its coefficient of degree `k ≤ j` is the Sylvester minor obtained by replacing the
first row of the principal subresultant matrix at index `j` by the row of coefficients of degree
`k`; in particular, its coefficient of degree `j` is the principal subresultant coefficient.
Outside the strict range the minors remain scalar data (for instance the terminal empty
determinant recorded by `psc`), and the subresultant polynomial is zero.

The construction retains explicit degree bounds, so it commutes with coefficient maps even when
specialization lowers the degrees.  Its degree bound and top coefficient identify the scalar minor
that controls the subresultant gcd criterion.

## Main results

* `Polynomial.subresultantCoeffMatrix_eq_updateRow`: the coefficient matrix replaces the first row
  of the principal matrix.
* `Polynomial.subresultantCoeffMatrix_mulVec`: the coefficient matrix reads the coefficients of
  `A * q + B * p`, with degree `k` in the first row.
* `Polynomial.coeff_subresultant`: at a strict index `j < min m n`, the coefficients are the
  prescribed minors through degree `j`, and vanish above `j`; outside that range they all
  vanish.
* `Polynomial.degree_subresultant_le`: the subresultant polynomial has degree at most
  `j`.
* `Polynomial.subresultant_map_map`: fixed-bound subresultant polynomials commute with
  coefficient maps.
* `Polynomial.subresultant_map_of_natDegree_eq`: at the actual degrees, they commute with
  coefficient maps that preserve both degrees.
* `Polynomial.subresultant_comm`: swapping the inputs gives the Sylvester block-swap
  sign.
* `Polynomial.psc_C_mul_left`, `Polynomial.psc_C_mul_right`: scaling one polynomial by a constant
  scales the principal subresultant coefficient by a power of that constant.
* `Polynomial.subresultant_zero_left`, `Polynomial.subresultant_zero_right`: a zero input gives
  zero subresultant polynomials; the minors with a nonempty column block of the zero input vanish.
* `Polynomial.subresultant_succ_succ_self`: with equal bounds `j + 1`, the subresultant at index
  `j` is `p_{j+1} q - q_{j+1} p`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Chapter 4.
* Q. Vermande, *Cylindrical Algebraic Decomposition in Coq/Rocq*, §3.
-/

public section

namespace Polynomial

open TauCeti

variable {R S : Type*}

/-- The coefficient matrix whose determinant is the coefficient of degree `k` in the subresultant
polynomial at a strict index `j < min m n` and formal degree bounds `m` and `n`.  The matrix is
defined for all indices; outside the strict range its determinant is only scalar data.

The first row of `subresultantMatrix p q m n j`, which reads coefficients of degree `j`, is
replaced by the row reading coefficients of degree `k`.  Applications use `k ≤ j`. -/
def subresultantCoeffMatrix [Semiring R]
    (p q : R[X]) (m n j k : ℕ) :
    Matrix (Fin ((m - j) + (n - j))) (Fin ((m - j) + (n - j))) R :=
  Matrix.of fun i l =>
    let d := if i.val = 0 then k else i.val + j
    l.addCases
      (fun l => if (l : ℕ) ≤ d ∧ d ≤ l.val + n then q.coeff (d - l.val) else 0)
      (fun l => if (l : ℕ) ≤ d ∧ d ≤ l.val + m then p.coeff (d - l.val) else 0)

/-- An entry in the first, `q`-column block of a subresultant coefficient matrix. -/
@[simp]
theorem subresultantCoeffMatrix_castAdd [Semiring R]
    (p q : R[X]) (m n j k : ℕ) (i : Fin ((m - j) + (n - j))) (l : Fin (m - j)) :
    subresultantCoeffMatrix p q m n j k i (Fin.castAdd (n - j) l) =
      let d := if i.val = 0 then k else i.val + j
      if (l : ℕ) ≤ d ∧ d ≤ l.val + n then q.coeff (d - l.val) else 0 := by
  first
  | simp [subresultantCoeffMatrix]

/-- An entry in the second, `p`-column block of a subresultant coefficient matrix. -/
@[simp]
theorem subresultantCoeffMatrix_natAdd [Semiring R]
    (p q : R[X]) (m n j k : ℕ) (i : Fin ((m - j) + (n - j))) (l : Fin (n - j)) :
    subresultantCoeffMatrix p q m n j k i (Fin.natAdd (m - j) l) =
      let d := if i.val = 0 then k else i.val + j
      if (l : ℕ) ≤ d ∧ d ≤ l.val + m then p.coeff (d - l.val) else 0 := by
  first
  | simp [subresultantCoeffMatrix]

/-- When the formal bounds dominate the input degrees, coefficient-matrix entries are
coefficients of shifted input polynomials, including the replaced first row. -/
theorem subresultantCoeffMatrix_apply_eq_coeff [Semiring R]
    {p q : R[X]} {m n : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (j k : ℕ) (i l : Fin ((m - j) + (n - j))) :
    subresultantCoeffMatrix p q m n j k i l =
      l.addCases
        (fun l => (X ^ l.val * q).coeff (if i.val = 0 then k else i.val + j))
        (fun l => (X ^ l.val * p).coeff (if i.val = 0 then k else i.val + j)) := by
  first
  | induction l using Fin.addCases <;>
      simp [subresultantCoeffMatrix, coeff_X_pow_mul_of_natDegree_le hm,
        coeff_X_pow_mul_of_natDegree_le hn]

/-- A subresultant coefficient matrix replaces the row of degree `j` of the principal
matrix by the row of degree `k`. -/
theorem subresultantCoeffMatrix_eq_updateRow [Semiring R]
    (p q : R[X]) (m n j k : ℕ)
    (i₀ : Fin ((m - j) + (n - j))) (hi₀ : i₀.val = 0) :
    subresultantCoeffMatrix p q m n j k =
      (subresultantMatrix p q m n j).updateRow i₀
        (subresultantCoeffMatrix p q m n j k i₀) := by
  first
  | ext i l
    by_cases hi : i = i₀
    · subst i
      simp
    · have hi' : i.val ≠ 0 := fun h => hi (Fin.ext (h.trans hi₀.symm))
      induction l using Fin.addCases <;> simp [Matrix.updateRow_apply, hi, hi']

/-- A subresultant coefficient matrix reads coefficients of `A * q + B * p` from the
coefficient vector of `(A, B)`. Its first row reads degree `k`; the other rows read degrees
`i.val + j`. The formal bounds dominate the actual input degrees. -/
theorem subresultantCoeffMatrix_mulVec [CommSemiring R] [DecidableEq R]
    {p q : R[X]} {m n : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (j k : ℕ)
    (v : Fin ((m - j) + (n - j)) → R) (i : Fin ((m - j) + (n - j))) :
    (subresultantCoeffMatrix p q m n j k).mulVec v i =
      (ofFn (m - j) (fun l => v (Fin.castAdd (n - j) l)) * q +
        ofFn (n - j) (fun l => v (Fin.natAdd (m - j) l)) * p).coeff
        (if i.val = 0 then k else i.val + j) :=
  coefficientRow_dotProduct hm hn (m - j) (n - j) (if i.val = 0 then k else i.val + j) v

/-- At `k = j`, the coefficient matrix is the principal subresultant matrix. -/
@[simp]
theorem subresultantCoeffMatrix_self [Semiring R]
    (p q : R[X]) (m n j : ℕ) :
    subresultantCoeffMatrix p q m n j j = subresultantMatrix p q m n j := by
  first
  | ext i l
    induction l using Fin.addCases <;> by_cases hi : i.val = 0 <;> simp [hi]

/-- Mapping coefficients maps every entry of a fixed-bound subresultant coefficient matrix. -/
@[simp]
theorem subresultantCoeffMatrix_map_map [Semiring R] [Semiring S]
    (f : R →+* S) (p q : R[X]) (m n j k : ℕ) :
    subresultantCoeffMatrix (p.map f) (q.map f) m n j k =
      f.mapMatrix (subresultantCoeffMatrix p q m n j k) := by
  first
  | ext i l
    induction l using Fin.addCases <;>
      simp [subresultantCoeffMatrix, apply_ite f]

/-- Swapping the polynomials and bounds swaps the column blocks of every subresultant coefficient
matrix. -/
theorem subresultantCoeffMatrix_comm [Semiring R]
    (p q : R[X]) (m n j k : ℕ) :
    subresultantCoeffMatrix p q m n j k =
      (subresultantCoeffMatrix q p n m j k).reindex
        (finCongr (add_comm (n - j) (m - j))) finAddFlip := by
  first
  | ext i l
    induction l using Fin.addCases <;> simp [subresultantCoeffMatrix, finAddFlip]

/-- The scalar minor used as the coefficient of degree `k ≤ j` in the subresultant polynomial at
a strict index `j < min m n`.  It is defined for all indices; outside the strict range it is
scalar data only (the subresultant polynomial is then zero), e.g. the empty determinant `1` at
`m = n = j = 0`. -/
def subresultantCoeff [CommRing R]
    (p q : R[X]) (m n j k : ℕ) : R :=
  (subresultantCoeffMatrix p q m n j k).det

/-- A subresultant coefficient is the determinant of its coefficient matrix. -/
theorem subresultantCoeff_def [CommRing R]
    (p q : R[X]) (m n j k : ℕ) :
    subresultantCoeff p q m n j k = (subresultantCoeffMatrix p q m n j k).det := by
  first
  | rw [subresultantCoeff]

/-- At the smaller right terminal index, a coefficient minor reads a coefficient of the right
input times a power of its coefficient at the bound. The empty determinant is excluded. -/
theorem subresultantCoeff_right_bound [CommRing R] (p q : R[X]) {m n k : ℕ}
    (hnm : n < m) (hk : k ≤ n) :
    subresultantCoeff p q m n n k = q.coeff k * q.coeff n ^ (m - n - 1) := by
  first
  | let i₀ : Fin ((m - n) + (n - n)) := ⟨0, by omega⟩
    have htri : (subresultantCoeffMatrix p q m n n k).IsUpperTriangular := by
      intro i l hli
      induction l using Fin.addCases with
      | left l =>
        have : l.val < i.val := hli
        simp [show i.val ≠ 0 by omega, show ¬ i.val + n ≤ l.val + n by omega]
      | right l => exact Fin.elim0 (Fin.cast (by simp) l)
    have hdiag (i : Fin ((m - n) + (n - n))) : subresultantCoeffMatrix p q m n n k i i =
        if i = i₀ then q.coeff k else q.coeff n := by
      induction i using Fin.addCases with
      | left i => by_cases hi : i.val = 0 <;> simp [i₀, Fin.ext_iff, hi, hk]
      | right i => exact Fin.elim0 (Fin.cast (by simp) i)
    rw [subresultantCoeff_def, Matrix.det_of_isUpperTriangular htri]
    simp [hdiag, Finset.prod_ite, Finset.filter_ne', Finset.filter_eq', Finset.card_erase_of_mem]

/-- The coefficient minor at `k = j` is the principal subresultant coefficient. -/
@[simp]
theorem subresultantCoeff_self [CommRing R]
    (p q : R[X]) (m n j : ℕ) :
    subresultantCoeff p q m n j j = psc p q m n j := by
  first
  | simp [subresultantCoeff_def, psc_def]

/-- Subresultant coefficient minors commute with coefficient maps at fixed bounds. -/
@[simp]
theorem subresultantCoeff_map_map [CommRing R] [CommRing S]
    (f : R →+* S) (p q : R[X]) (m n j k : ℕ) :
    subresultantCoeff (p.map f) (q.map f) m n j k =
      f (subresultantCoeff p q m n j k) := by
  first
  | simp [subresultantCoeff_def, RingHom.map_det]

/-- At the actual degrees, subresultant coefficient minors commute with a coefficient map that
preserves both degrees. -/
theorem subresultantCoeff_map_of_natDegree_eq [CommRing R] [CommRing S] (f : R →+* S)
    {p q : R[X]} (hp : (p.map f).natDegree = p.natDegree) (hq : (q.map f).natDegree = q.natDegree)
    (j k : ℕ) :
    subresultantCoeff (p.map f) (q.map f) (p.map f).natDegree (q.map f).natDegree j k =
      f (subresultantCoeff p q p.natDegree q.natDegree j k) := by
  first
  | rw [hp, hq, subresultantCoeff_map_map]

/-- Swapping the inputs changes every coefficient minor by the Sylvester block-swap sign. -/
theorem subresultantCoeff_comm [CommRing R]
    (p q : R[X]) (m n j k : ℕ) :
    subresultantCoeff p q m n j k =
      (-1) ^ ((m - j) * (n - j)) * subresultantCoeff q p n m j k := by
  first
  | rw [subresultantCoeff_def, subresultantCoeff_def, subresultantCoeffMatrix_comm,
      Matrix.det_reindex, finCongr_symm, sign_finAddFlip_trans_finCongr, mul_comm (n - j)]
    simp

/-- At the smaller left terminal index, a coefficient minor reads a coefficient of the left
input times a power of its coefficient at the bound. The empty determinant is excluded. -/
theorem subresultantCoeff_left_bound [CommRing R] (p q : R[X]) {m n k : ℕ}
    (hmn : m < n) (hk : k ≤ m) :
    subresultantCoeff p q m n m k = p.coeff k * p.coeff m ^ (n - m - 1) := by
  first
  | rw [subresultantCoeff_comm, subresultantCoeff_right_bound q p hmn hk]
    simp

/-- Scaling the left polynomial by `r` scales every coefficient minor by `r ^ (n - j)`. -/
theorem subresultantCoeff_C_mul_left [CommRing R]
    (p q : R[X]) (r : R) (m n j k : ℕ) :
    subresultantCoeff (C r * p) q m n j k =
      r ^ (n - j) * subresultantCoeff p q m n j k := by
  first
  | have hmatrix : subresultantCoeffMatrix (C r * p) q m n j k = .of fun i l =>
        Fin.addCases (fun _ => 1) (fun _ => r) l * subresultantCoeffMatrix p q m n j k i l := by
      ext i l
      induction l using Fin.addCases <;> simp [subresultantCoeffMatrix, coeff_C_mul]
    rw [subresultantCoeff_def, subresultantCoeff_def, hmatrix, Matrix.det_mul_row,
      Fin.prod_univ_add]
    simp

/-- Scaling the right polynomial by `r` scales every coefficient minor by `r ^ (m - j)`. -/
theorem subresultantCoeff_C_mul_right [CommRing R]
    (p q : R[X]) (r : R) (m n j k : ℕ) :
    subresultantCoeff p (C r * q) m n j k =
      r ^ (m - j) * subresultantCoeff p q m n j k := by
  first
  | rw [subresultantCoeff_comm, subresultantCoeff_C_mul_left, mul_left_comm,
      ← subresultantCoeff_comm]

/-- Scaling the left polynomial by a constant `r` scales the principal subresultant coefficient by
`r ^ (n - j)`, where `n - j` counts the columns of the principal subresultant matrix that read
shifts of the left polynomial. At index `0` it recovers `Polynomial.resultant_C_mul_left`. -/
theorem psc_C_mul_left [CommRing R] (p q : R[X]) (r : R) (m n j : ℕ) :
    psc (C r * p) q m n j = r ^ (n - j) * psc p q m n j := by
  first
  | simpa using subresultantCoeff_C_mul_left p q r m n j j

/-- Scaling the right polynomial by a constant `r` scales the principal subresultant coefficient by
`r ^ (m - j)`, where `m - j` counts the columns of the principal subresultant matrix that read
shifts of the right polynomial. At index `0` it recovers `Polynomial.resultant_C_mul_right`. -/
theorem psc_C_mul_right [CommRing R] (p q : R[X]) (r : R) (m n j : ℕ) :
    psc p (C r * q) m n j = r ^ (m - j) * psc p q m n j := by
  first
  | simpa using subresultantCoeff_C_mul_right p q r m n j j

/-- The fixed-bound subresultant polynomial at index `j`.

Its coefficient of degree `k ≤ j` is `subresultantCoeff p q m n j k`; all coefficients above
`j` vanish.  This definition is the subresultant polynomial only at strict indices
`j < min m n` and returns zero outside that range; terminal data, including the empty
determinant, is represented by `psc` instead. -/
noncomputable def subresultant [CommRing R]
    (p q : R[X]) (m n j : ℕ) : R[X] := by
  first
  | classical
    exact if j < min m n then
        ofFn (j + 1) fun k => subresultantCoeff p q m n j k
      else 0

/-- The coefficient formula for a fixed-bound subresultant polynomial. -/
@[simp]
theorem coeff_subresultant [CommRing R]
    (p q : R[X]) (m n j k : ℕ) :
    (subresultant p q m n j).coeff k =
      if j < min m n ∧ k ≤ j then subresultantCoeff p q m n j k else 0 := by
  first
  | by_cases hj : j < min m n
    · by_cases hkj : k ≤ j
      · simp [subresultant, hj, hkj]
      · have hk : j + 1 ≤ k := by omega
        simp [subresultant, hj, hkj, hk]
    · simp [subresultant, hj]

/-- `subresultant` returns zero at and beyond the terminal index `min m n`. -/
@[simp]
theorem subresultant_eq_zero_of_min_le [CommRing R]
    (p q : R[X]) (m n j : ℕ) (hj : min m n ≤ j) :
    subresultant p q m n j = 0 := by
  first
  | simp [subresultant, Nat.not_lt.mpr hj]

/-- When both formal bounds are positive, the subresultant polynomial at index zero is the
constant resultant. -/
@[simp]
theorem subresultant_zero [CommRing R]
    (p q : R[X]) (m n : ℕ) (h : 0 < min m n) :
    subresultant p q m n 0 = C (Polynomial.resultant p q m n) := by
  first
  | ext k
    by_cases hk : k = 0
    · subst k
      simp [h]
    · rw [coeff_C_of_ne_zero hk]
      simp [h, hk]

/-- The subresultant polynomial at index `j` has degree at most `j`. -/
theorem degree_subresultant_le [CommRing R]
    (p q : R[X]) (m n j : ℕ) :
    (subresultant p q m n j).degree ≤ j := by
  first
  | rw [degree_le_iff_coeff_zero]
    intro k hk
    simp [show ¬ k ≤ j by exact_mod_cast hk.not_ge]

/-- At a strict index `j < min m n`, the subresultant polynomial has degree exactly `j`
precisely when its principal coefficient does not vanish. -/
theorem degree_subresultant_eq_iff [CommRing R]
    (p q : R[X]) (m n j : ℕ) (hj : j < min m n) :
    (subresultant p q m n j).degree = j ↔ psc p q m n j ≠ 0 := by
  first
  | constructor
    · intro h
      simpa [hj] using coeff_ne_zero_of_eq_degree h
    · intro h
      apply degree_eq_of_le_of_coeff_ne_zero (degree_subresultant_le ..)
      simpa [hj]

/-- Fixed-bound subresultant polynomials commute with coefficient maps.  No degree-preservation
hypothesis is required. -/
@[simp]
theorem subresultant_map_map [CommRing R] [CommRing S]
    (f : R →+* S) (p q : R[X]) (m n j : ℕ) :
    subresultant (p.map f) (q.map f) m n j =
      (subresultant p q m n j).map f := by
  first
  | ext k
    by_cases hj : j < min m n <;> by_cases hkj : k ≤ j <;> simp [hj, hkj]

/-- At the actual degrees, subresultant polynomials commute with a coefficient map that preserves
both degrees, for instance one that does not kill the leading coefficients
(`Polynomial.natDegree_map_of_leadingCoeff_ne_zero`). When a degree drops, the degree-drop formulas
`Polynomial.map_subresultant_of_right_degree_drop` and
`Polynomial.map_subresultant_of_left_degree_drop` apply instead. -/
theorem subresultant_map_of_natDegree_eq [CommRing R] [CommRing S] (f : R →+* S)
    {p q : R[X]} (hp : (p.map f).natDegree = p.natDegree) (hq : (q.map f).natDegree = q.natDegree)
    (j : ℕ) :
    subresultant (p.map f) (q.map f) (p.map f).natDegree (q.map f).natDegree j =
      (subresultant p q p.natDegree q.natDegree j).map f := by
  first
  | rw [hp, hq, subresultant_map_map]

/-- Scaling the left input by `r` scales its subresultant polynomial at index `j` by
`r ^ (n - j)`. -/
theorem subresultant_C_mul_left [CommRing R]
    (p q : R[X]) (r : R) (m n j : ℕ) :
    subresultant (C r * p) q m n j = C (r ^ (n - j)) * subresultant p q m n j := by
  first
  | ext k
    rw [coeff_C_mul]
    by_cases hj : j < min m n <;> by_cases hkj : k ≤ j <;>
      simp [hj, hkj, subresultantCoeff_C_mul_left]

/-- Scaling the right input by `r` scales its subresultant polynomial at index `j` by
`r ^ (m - j)`. -/
theorem subresultant_C_mul_right [CommRing R]
    (p q : R[X]) (r : R) (m n j : ℕ) :
    subresultant p (C r * q) m n j = C (r ^ (m - j)) * subresultant p q m n j := by
  first
  | ext k
    rw [coeff_C_mul]
    by_cases hj : j < min m n <;> by_cases hkj : k ≤ j <;>
      simp [hj, hkj, subresultantCoeff_C_mul_right]

/-- Swapping the inputs and their bounds changes the subresultant polynomial by the Sylvester
block-swap sign. -/
theorem subresultant_comm [CommRing R]
    (p q : R[X]) (m n j : ℕ) :
    subresultant p q m n j =
      C ((-1) ^ ((m - j) * (n - j))) * subresultant q p n m j := by
  first
  | ext k
    rw [coeff_subresultant, coeff_C_mul, coeff_subresultant, min_comm n m, subresultantCoeff_comm,
      mul_ite, mul_zero]

/-! ### Zero inputs -/

/-- A zero left input makes a coefficient minor vanish when its column block, of size `n - j`,
is nonempty. -/
@[simp]
theorem subresultantCoeff_zero_left [CommRing R] (q : R[X]) {m n j : ℕ} (hjn : j < n) (k : ℕ) :
    subresultantCoeff 0 q m n j k = 0 := by
  first
  | simpa [zero_pow (Nat.sub_ne_zero_of_lt hjn)] using
      subresultantCoeff_C_mul_left (0 : R[X]) q 0 m n j k

/-- A zero right input makes a coefficient minor vanish when its column block, of size `m - j`,
is nonempty. -/
@[simp]
theorem subresultantCoeff_zero_right [CommRing R] (p : R[X]) {m n j : ℕ} (hjm : j < m) (k : ℕ) :
    subresultantCoeff p 0 m n j k = 0 := by
  first
  | simpa [zero_pow (Nat.sub_ne_zero_of_lt hjm)] using
      subresultantCoeff_C_mul_right p (0 : R[X]) 0 m n j k

/-- A zero left input makes the principal coefficient vanish below the right bound. At `j = n`
the empty column block gives instead `psc 0 q m n n = q.coeff n ^ (m - n)`
(`Polynomial.psc_right_bound`). -/
@[simp]
theorem psc_zero_left [CommRing R] (q : R[X]) {m n j : ℕ} (hjn : j < n) :
    psc 0 q m n j = 0 := by
  first
  | simpa using subresultantCoeff_zero_left q (m := m) hjn j

/-- A zero right input makes the principal coefficient vanish below the left bound. At `j = m`
the empty column block gives instead `psc p 0 m n m = p.coeff m ^ (n - m)`
(`Polynomial.psc_left_bound`). -/
@[simp]
theorem psc_zero_right [CommRing R] (p : R[X]) {m n j : ℕ} (hjm : j < m) :
    psc p 0 m n j = 0 := by
  first
  | simpa using subresultantCoeff_zero_right p (n := n) hjm j

/-- Every subresultant polynomial with a zero left input vanishes. -/
@[simp]
theorem subresultant_zero_left [CommRing R] (q : R[X]) (m n j : ℕ) :
    subresultant 0 q m n j = 0 := by
  first
  | ext k
    rw [coeff_subresultant, coeff_zero]
    split_ifs with h
    · exact subresultantCoeff_zero_left q (by omega) k
    · rfl

/-- Every subresultant polynomial with a zero right input vanishes. -/
@[simp]
theorem subresultant_zero_right [CommRing R] (p : R[X]) (m n j : ℕ) :
    subresultant p 0 m n j = 0 := by
  first
  | ext k
    rw [coeff_subresultant, coeff_zero]
    split_ifs with h
    · exact subresultantCoeff_zero_right p (by omega) k
    · rfl

/-! ### Equal degree bounds -/

/-- With equal bounds `j + 1`, the coefficient minors at index `j` are the `2 × 2`
determinants `p_{j+1} q_k - q_{j+1} p_k`. -/
theorem subresultantCoeff_succ_succ_self [CommRing R] (p q : R[X]) {j k : ℕ} (hk : k ≤ j + 1) :
    subresultantCoeff p q (j + 1) (j + 1) j k =
      p.coeff (j + 1) * q.coeff k - q.coeff (j + 1) * p.coeff k := by
  first
  | have h1 : j + 1 - j = 1 := by omega
    let e : Fin ((j + 1 - j) + (j + 1 - j)) ≃ Fin 2 := finCongr (by omega)
    have hq : (e.symm 0 : Fin _) = Fin.castAdd (j + 1 - j) ⟨0, by omega⟩ := Fin.ext (by simp [e])
    have hp : (e.symm 1 : Fin _) = Fin.natAdd (j + 1 - j) ⟨0, by omega⟩ :=
      Fin.ext (by simp [e, h1])
    rw [subresultantCoeff_def, ← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, hq, hp, subresultantCoeffMatrix_castAdd,
      subresultantCoeffMatrix_natAdd, Fin.val_castAdd, Fin.val_natAdd]
    simp [hk, mul_comm, add_comm 1 j]

/-- With equal bounds `j + 1`, the principal coefficient at index `j` is
`p_{j+1} q_j - q_{j+1} p_j`. -/
theorem psc_succ_succ_self [CommRing R] (p q : R[X]) (j : ℕ) :
    psc p q (j + 1) (j + 1) j = p.coeff (j + 1) * q.coeff j - q.coeff (j + 1) * p.coeff j := by
  first
  | simpa using subresultantCoeff_succ_succ_self p q (Nat.le_succ j)

/-- **Equal degrees.** With equal bounds `j + 1` dominating both degrees, the subresultant
polynomial at index `j` is `p_{j+1} q - q_{j+1} p`, the first step of a pseudo-division of
polynomials of the same degree. -/
theorem subresultant_succ_succ_self [CommRing R] {p q : R[X]} {j : ℕ}
    (hp : p.natDegree ≤ j + 1) (hq : q.natDegree ≤ j + 1) :
    subresultant p q (j + 1) (j + 1) j = C (p.coeff (j + 1)) * q - C (q.coeff (j + 1)) * p := by
  first
  | ext k
    rw [coeff_subresultant, coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases hk : k ≤ j
    · simp only [min_self, Nat.lt_succ_self j, hk, and_self, ↓reduceIte]
      exact subresultantCoeff_succ_succ_self p q (by omega)
    · simp only [hk, and_false, ↓reduceIte]
      obtain rfl | hk' : k = j + 1 ∨ j + 1 < k := by omega
      · ring
      · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk'),
          coeff_eq_zero_of_natDegree_lt (hq.trans_lt hk')]
        ring

end Polynomial

end -- closes the original EOF section from source line 57
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/Polynomial.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/Bezout.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Bézout identities for subresultant polynomials

At every index, the fixed-bound subresultant polynomial is a combination
`A * q + B * p`, where `A` and `B` have degrees below `m - j` and `n - j`, respectively.
Outside the strict range `j < min m n`, the subresultant is zero and both coefficients can be
chosen zero.
The identity holds over any commutative ring, including rings with zero divisors, and allows the
actual degrees of the inputs to be smaller than their formal bounds. Consequently every common
divisor of the inputs divides the subresultant polynomial.

These identities place subresultants in the ideal generated by the inputs and allow common
factors to be tracked through the subresultant family. No invertibility or nonvanishing of a
principal subresultant coefficient is required.

## Main results

* `TauCeti.exists_mul_add_mul_eq_subresultant`: the Bézout identity with strict degree bounds.
* `TauCeti.dvd_subresultant`: every common divisor divides the fixed-bound subresultant.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Chapter 4: the determinant construction of subresultant Bézout identities.
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R]

-- Cramer's rule reads a replaced-row determinant against the first adjugate column.
private theorem subresultantCoeff_eq_coeff_adjugate [DecidableEq R]
    {p q : R[X]} {m n : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (j k : ℕ)
    (i₀ : Fin ((m - j) + (n - j))) (hi₀ : i₀.val = 0) :
    subresultantCoeff p q m n j k =
      (ofFn (m - j) (fun l => (subresultantMatrix p q m n j).adjugate
          (Fin.castAdd (n - j) l) i₀) * q +
        ofFn (n - j) (fun l => (subresultantMatrix p q m n j).adjugate
          (Fin.natAdd (m - j) l) i₀) * p).coeff k := by
  first
  | classical
    have hrow := subresultantCoeffMatrix_mulVec hm hn j k
      (fun l => (subresultantMatrix p q m n j).adjugate l i₀) i₀
    simp only [hi₀, ↓reduceIte] at hrow
    rw [subresultantCoeff_def, Polynomial.subresultantCoeffMatrix_eq_updateRow p q m n j k i₀ hi₀,
      ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
      ← Matrix.adjugate_transpose, ← hrow]
    exact dotProduct_comm _ _

/-- At every index, a subresultant polynomial is a Bézout combination of its inputs.
The coefficients of `q` and `p` have degrees strictly below `m - j` and `n - j`, respectively.
The formal bounds may exceed the actual degrees, and neither input nor the subresultant is
required to be nonzero. Outside the strict range, both Bézout coefficients can be zero. -/
theorem exists_mul_add_mul_eq_subresultant {p q : R[X]} {m n j : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) :
    ∃ A B : R[X], A.degree < (m - j : ℕ) ∧ B.degree < (n - j : ℕ) ∧
      A * q + B * p = subresultant p q m n j := by
  first
  | classical
    by_cases hj : j < min m n
    · let i₀ : Fin ((m - j) + (n - j)) := ⟨0, by omega⟩
      let M := subresultantMatrix p q m n j
      let v : Fin ((m - j) + (n - j)) → R := fun l => M.adjugate l i₀
      let A := ofFn (m - j) (fun l => v (Fin.castAdd (n - j) l))
      let B := ofFn (n - j) (fun l => v (Fin.natAdd (m - j) l))
      have hA : A.degree < (m - j : ℕ) := ofFn_degree_lt _
      have hB : B.degree < (n - j : ℕ) := ofFn_degree_lt _
      -- The product degree bound handles coefficients beyond the matrix's coefficient window.
      have hdeg := degree_mul_add_mul_lt_of_degree_lt_of_natDegree_le
        hm hn (by omega : j ≤ m) (by omega : j ≤ n) hA hB
      -- The first adjugate column maps to a vector supported in the first row only.
      have hMv (i : Fin ((m - j) + (n - j))) :
          M.mulVec v i = if i = i₀ then M.det else 0 := by
        have h : M.mulVec v = M.det • Pi.single i₀ 1 := by
          -- `v` is definitionally this adjugate column; expose it for `Matrix.mulVec_single_one`.
          change M.mulVec (M.adjugate.col i₀) = _
          rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
            Matrix.smul_mulVec, Matrix.one_mulVec]
        simpa [Pi.smul_apply, Pi.single_apply, eq_comm] using congrFun h i
      refine ⟨A, B, hA, hB, ?_⟩
      ext k
      rw [coeff_subresultant]
      by_cases hk : k ≤ j
      · rw [ite_eq_left ⟨hj, hk⟩]
        exact (subresultantCoeff_eq_coeff_adjugate hm hn j k i₀ rfl).symm
      · rw [ite_eq_right (by simp [hk])]
        by_cases hwin : k < (m - j) + (n - j) + j
        · let i : Fin ((m - j) + (n - j)) := ⟨k - j, by omega⟩
          have hi : i ≠ i₀ := by
            intro h
            have := congrArg Fin.val h
            dsimp [i, i₀] at this
            omega
          have h := subresultantMatrix_mulVec hm hn j v i
          rw [hMv, ite_eq_right hi] at h
          simpa [A, B, i, Nat.sub_add_cancel (by omega : j ≤ k)] using h.symm
        · exact coeff_eq_zero_of_degree_lt (hdeg.trans_le
            (WithBot.coe_le_coe.mpr (by omega : (m - j) + (n - j) + j ≤ k)))
    · refine ⟨0, 0, ?_, ?_, ?_⟩
      · simp
      · simp
      · rw [subresultant_eq_zero_of_min_le _ _ _ _ _ (by omega)]
        simp

/-- Every common divisor of the inputs divides their fixed-bound subresultant polynomial.
This also covers indices outside the strict range, where the subresultant polynomial is zero. -/
theorem dvd_subresultant {p q d : R[X]} {m n j : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (hp : d ∣ p) (hq : d ∣ q) :
    d ∣ subresultant p q m n j := by
  first
  | obtain ⟨A, B, _, _, h⟩ := exists_mul_add_mul_eq_subresultant hm hn
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right hq A) (dvd_mul_of_dvd_right hp B)

end TauCeti
end -- closes the original EOF section from source line 38
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/Bezout.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/FirstNonzero.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The first nonzero subresultant polynomial

Subresultant polynomials vanish below the degree of any common divisor. At the degree of a
monic common divisor, the subresultant is that divisor multiplied by its principal coefficient.
Over a field, the first nonzero subresultant polynomial therefore recovers the monic gcd, with
its scalar fixed by the determinant convention. This identifies the terminal polynomial in
comparisons of subresultants with Euclidean remainder sequences.

The polynomial identification requires a strict index: when the gcd degree equals the smaller
input degree, the terminal principal coefficient is scalar data, not a subresultant polynomial.
Formal degree bounds are retained throughout; the nonvanishing assertion uses an actual left
degree and a right degree bound, as in the principal-coefficient gcd criterion.

## References

S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
Chapter 4, Proposition 4.25 and Corollary 4.26 (subresultants and the gcd).
-/

public section

namespace TauCeti

open Polynomial

section Domain

variable {R : Type*} [CommRing R]

/-- Subresultant polynomials vanish below the degree of any common divisor, even when their
formal degree bounds exceed the input degrees. -/
theorem _root_.Polynomial.subresultant_eq_zero_of_lt_natDegree_commonDivisor
    [IsDomain R] {p q g : R[X]} {m n j : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hgp : g ∣ p) (hgq : g ∣ q) (hj : j < g.natDegree) :
    subresultant p q m n j = 0 := by
  first
  | have hg : g ≠ 0 := by
      intro h
      simp [h] at hj
    apply eq_zero_of_dvd_of_degree_lt (dvd_subresultant hm hn hgp hgq)
    exact (degree_subresultant_le p q m n j).trans_lt (by
      rw [degree_eq_natDegree hg]
      exact WithBot.coe_lt_coe.mpr hj)

/-- At the degree of a monic common divisor, a strict-index subresultant polynomial is exactly
that divisor scaled by the principal subresultant coefficient. The scalar is allowed to vanish.
No field hypothesis or actual-degree equality is required. -/
theorem _root_.Polynomial.subresultant_eq_C_mul_of_monic_commonDivisor
    {p q g : R[X]} {m n : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hg : g.Monic) (hgp : g ∣ p) (hgq : g ∣ q) (hj : g.natDegree < min m n) :
    subresultant p q m n g.natDegree = C (psc p q m n g.natDegree) * g := by
  first
  | let s := subresultant p q m n g.natDegree
    have hs : s = C s.leadingCoeff * g :=
      eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hg
        (dvd_subresultant hm hn hgp hgq)
        (natDegree_le_of_degree_le (degree_subresultant_le p q m n g.natDegree))
    have hcoeff := congrArg (fun r : R[X] => r.coeff g.natDegree) hs
    have hlc : s.leadingCoeff = psc p q m n g.natDegree := by
      simpa only [s, coeff_subresultant, hj, le_refl, and_self, ↓reduceIte,
        subresultantCoeff_self, coeff_C_mul, coeff_natDegree, hg.leadingCoeff, mul_one]
        using hcoeff.symm
    exact hs.trans (by rw [hlc])

end Domain

section Field

variable {K : Type*} [Field K] [DecidableEq K]

/-- At the gcd degree, a strict-index subresultant is the monic normalization of the Euclidean
gcd scaled by its principal coefficient. This formula also permits oversized formal bounds,
where that coefficient can vanish. -/
theorem _root_.Polynomial.subresultant_natDegree_gcd {p q : K[X]} {m n : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hj : (EuclideanDomain.gcd p q).natDegree < min m n) :
    subresultant p q m n (EuclideanDomain.gcd p q).natDegree =
      C (psc p q m n (EuclideanDomain.gcd p q).natDegree) *
        normalize (EuclideanDomain.gcd p q) := by
  first
  | by_cases hg : EuclideanDomain.gcd p q = 0
    · have hs := dvd_subresultant (j := (EuclideanDomain.gcd p q).natDegree) hm hn
        (EuclideanDomain.gcd_dvd_left p q) (EuclideanDomain.gcd_dvd_right p q)
      rw [hg, zero_dvd_iff] at hs
      simpa only [hg, normalize_zero, mul_zero] using hs
    simpa only [natDegree_normalize] using
      subresultant_eq_C_mul_of_monic_commonDivisor hm hn (monic_normalize hg)
        (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left p q))
        (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right p q))
        (by simpa only [natDegree_normalize] using hj)

/-- With an actual left degree, the subresultant at a strict gcd index is associated to the gcd.
Together with vanishing below that index, this identifies the first nonzero subresultant
polynomial. A right degree bound suffices; neither squarefreeness nor monicity is assumed. -/
theorem _root_.Polynomial.subresultant_natDegree_gcd_associated {p q : K[X]} {m n : ℕ}
    (hm : p.natDegree = m) (hn : q.natDegree ≤ n)
    (hj : (EuclideanDomain.gcd p q).natDegree < min m n) :
    Associated (subresultant p q m n (EuclideanDomain.gcd p q).natDegree)
      (EuclideanDomain.gcd p q) := by
  first
  | have hp : p ≠ 0 := by
      rintro rfl
      simp only [natDegree_zero] at hm
      omega
    rw [subresultant_natDegree_gcd hm.le hn hj]
    have hc : IsUnit (C (psc p q m n (EuclideanDomain.gcd p q).natDegree)) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (psc_natDegree_gcd_ne_zero hp hm hn))
    exact (associated_unit_mul_left _ _ hc).trans (normalize_associated _)

end Field

end TauCeti
end -- closes the original EOF section from source line 31
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/FirstNonzero.lean -/

/- BEGIN SOURCE: TauCeti/Data/Sym/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Basic lemmas for symmetric powers

This file records small API extensions for Mathlib's symmetric powers, and the map
`TauCeti.Sym.ofFn` reading an ordered `n`-tuple `f : Fin n → α` as an unordered one.

`ofFn` presents `Sym α n` as a quotient of `Fin n → α`: it is surjective, and its fibres are the
orbits of the permutation action, by `TauCeti.Sym.ofFn_eq_ofFn_iff`. Nothing here is topological;
`TauCeti/Topology/Sym/Basic.lean` uses this to give `Sym α n` the quotient topology coinduced along
`ofFn`.

## Main declarations

* `TauCeti.Sym.ofFn`: the ordered tuple `f : Fin n → α` read as a point of `Sym α n`, and
  `TauCeti.Sym.ofFn_surjective`, that every unordered tuple arises this way.
* `TauCeti.Sym.map_ofFn`, `TauCeti.Sym.map_comp_ofFn` and `TauCeti.Sym.ofFn_fin_append`: `ofFn`
  intertwines postcomposition with `Sym.map`, and concatenation of ordered tuples with
  `Sym.append`.
* `TauCeti.Sym.ofFn_eq_ofFn_iff`: two ordered tuples have the same underlying unordered tuple
  exactly when one is a reindexing of the other by a permutation.
* `TauCeti.Sym.count_coe_ofFn`: the multiplicity of a value in an unordered tuple is the number
  of entries of the ordered tuple taking that value.
* `TauCeti.Sym.basepointDivisor` is the set of unordered tuples containing a fixed point;
  `TauCeti.Sym.range_cons` identifies it with the range of adjoining that point.
* `TauCeti.symFinTwoEquiv`: an unordered `d`-tuple over `Fin 2` is determined by how many of its
  entries are `0`, so there are `d + 1` of them.
-/

public section

namespace Sym

variable {X Y : Type*} {d e : ℕ}

/-- Mapping a function over an appended symmetric-power point is the append of the mapped
symmetric-power points. -/
@[simp]
theorem map_append (f : X → Y) (s : Sym X d) (t : Sym X e) :
    Sym.map f (s.append t) = (Sym.map f s).append (Sym.map f t) :=
  Subtype.ext <| by simp [Multiset.map_add]

end Sym

namespace TauCeti

namespace Sym

variable {α β : Type*} {m n : ℕ}

/-! ### Ordered tuples as unordered ones -/

/-- The ordered `n`-tuple `f : Fin n → α` read as an unordered `n`-tuple.

This is Mathlib's quotient map `Sym.ofVector` precomposed with `List.Vector.ofFn`; the `Fin n → α`
form is the one that carries a product topology, so it is the map that `Sym α n` carries the
quotient topology along in `TauCeti/Topology/Sym/Basic.lean`. -/
def ofFn (f : Fin n → α) : Sym α n :=
  Sym.ofVector (List.Vector.ofFn f)

/-- The multiset underlying `ofFn f` is the list of values of `f`. -/
@[simp]
theorem coe_ofFn (f : Fin n → α) : (ofFn f : Multiset α) = ↑(List.ofFn f) :=
  congrArg _ (List.Vector.toList_ofFn f)

/-- The multiplicity of a value in `ofFn f` is the number of entries of `f` equal to it. -/
theorem count_coe_ofFn [DecidableEq α] (f : Fin n → α) (a : α) :
    Multiset.count a (ofFn f : Multiset α) = (Finset.univ.filter fun i => f i = a).card := by
  first
  | have hmap : (ofFn f : Multiset α) = Multiset.map f Finset.univ.val := by
      simp [List.ofFn_eq_map, Finset.val_univ_fin]
    rw [hmap, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
    simp only [eq_comm]

/-- The points of `ofFn f` are exactly the values of `f`. -/
@[simp]
theorem mem_ofFn {a : α} {f : Fin n → α} : a ∈ ofFn f ↔ ∃ i, f i = a := by
  first
  | rw [← _root_.Sym.mem_coe, coe_ofFn]
    simp

/-- Every unordered `n`-tuple is the image of an ordered one: `ofFn` is the quotient map
presenting `Sym α n` as a quotient of `Fin n → α`. -/
theorem ofFn_surjective : Function.Surjective (ofFn : (Fin n → α) → Sym α n) := by
  first
  | rintro ⟨s, hs⟩
    obtain ⟨l, rfl⟩ : ∃ l : List α, (l : Multiset α) = s := ⟨s.toList, s.coe_toList⟩
    have hlen : l.length = n := by simpa using hs
    subst hlen
    exact ⟨l.get, Subtype.ext (by simp)⟩

/-- Prepending a point to an ordered tuple adjoins it to the unordered one. -/
@[simp]
theorem ofFn_cons (a : α) (f : Fin n → α) : ofFn (Fin.cons a f) = a ::ₛ ofFn f :=
  Subtype.ext <| by simp [Sym.coe_cons, List.ofFn_succ]

/-- Applying a function to every entry of an ordered tuple applies it to every point of the
unordered one. -/
@[simp]
theorem map_ofFn (f : α → β) (g : Fin n → α) : Sym.map f (ofFn g) = ofFn (f ∘ g) :=
  Sym.coe_injective <| by simp [Sym.coe_map]

/-- The compatibility of `Sym.map` with `ofFn`, as an equality of maps out of ordered tuples. -/
theorem map_comp_ofFn (f : α → β) :
    (Sym.map f : Sym α n → Sym β n) ∘ ofFn = ofFn ∘ Pi.map fun _ : Fin n => f := by
  first
  | funext g
    simp only [Function.comp_apply, map_ofFn]
    exact congrArg ofFn (funext fun _ => rfl)

/-- The range of the map on symmetric powers consists of the unordered tuples whose every point
lies in the range of the original map. -/
theorem mem_range_map (f : α → β) {w : Sym β n} :
    w ∈ Set.range (Sym.map f) ↔ ∀ b ∈ w, b ∈ Set.range f := by
  first
  | constructor
    · rintro ⟨s, rfl⟩ b hb
      rw [← _root_.Sym.mem_coe, Sym.coe_map] at hb
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hb
      exact Set.mem_range_self a
    · intro hw
      let g : {b // b ∈ w} → α := fun b => (hw b b.2).choose
      have hg : ∀ b : {b // b ∈ w}, f (g b) = b := fun b => (hw b b.2).choose_spec
      refine ⟨Sym.map g w.attach, ?_⟩
      rw [Sym.map_map]
      convert w.attach_map_coe using 1
      exact congrArg (fun h => Sym.map h w.attach) (funext hg)

/-- Concatenating two ordered tuples adjoins the two unordered ones. -/
@[simp]
theorem ofFn_fin_append (f : Fin m → α) (g : Fin n → α) :
    ofFn (Fin.append f g) = (ofFn f).append (ofFn g) :=
  Sym.coe_injective <| by simp [Sym.coe_append, List.ofFn_fin_append]

/-! ### The fibres of the quotient map -/

/-- Reindexing an ordered tuple by a permutation leaves the underlying unordered tuple unchanged. -/
theorem ofFn_comp_perm (σ : Equiv.Perm (Fin n)) (f : Fin n → α) : ofFn (f ∘ σ) = ofFn f :=
  Sym.coe_injective <| by simpa using Multiset.coe_eq_coe.2 (σ.ofFn_comp_perm f)

/-- Two ordered tuples have the same underlying unordered tuple exactly when one is a reindexing
of the other: the fibres of `ofFn` are the orbits of the permutation action. -/
theorem ofFn_eq_ofFn_iff {f g : Fin n → α} :
    ofFn f = ofFn g ↔ ∃ σ : Equiv.Perm (Fin n), f ∘ σ = g := by
  first
  | classical
    refine ⟨fun h => ?_, ?_⟩
    · -- the two tuples take each value the same number of times, so their fibres are equinumerous
      have hcard : ∀ c : α, Fintype.card {i // g i = c} = Fintype.card {i // f i = c} := fun c => by
        rw [Fintype.card_subtype, Fintype.card_subtype, ← count_coe_ofFn g c, ← count_coe_ofFn f c, h]
      exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hcard c),
        funext fun i => Equiv.ofFiberEquiv_map _ i⟩
    · rintro ⟨σ, rfl⟩
      exact (ofFn_comp_perm σ f).symm

/-! ### Adjoining a fixed point -/

/-- The divisor of unordered tuples containing the fixed point `a`. -/
def basepointDivisor (a : α) : Set (Sym α n) := {s | a ∈ s}

@[simp]
theorem mem_basepointDivisor {a : α} {s : Sym α n} :
    s ∈ basepointDivisor a ↔ a ∈ s := Iff.rfl

/-- No unordered tuple of length zero contains a point. -/
@[simp]
theorem basepointDivisor_zero (a : α) : (basepointDivisor a : Set (Sym α 0)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun s => by simp [_root_.Sym.eq_nil_of_card_zero s]

/-- The unordered `(n + 1)`-tuples obtained by adjoining the point `a` are exactly those that
contain `a`. -/
@[simp]
theorem range_cons (a : α) :
    Set.range (Sym.cons a : Sym α n → Sym α (n + 1)) = basepointDivisor a := by
  first
  | ext s
    refine ⟨?_, fun hs => ?_⟩
    · rintro ⟨t, rfl⟩
      exact Sym.mem_cons_self a t
    · obtain ⟨t, rfl⟩ := Sym.exists_cons_of_mem hs
      exact ⟨t, rfl⟩

end Sym

/-! ### Unordered tuples over a two-element type -/

/-- **A multiset of size `d` over `Fin 2` is determined by how many of its entries are `0`**, and
that count can be anything from `0` to `d`: the two counts sum to `d`, so the pair of them runs
over the antidiagonal of `d`.  This is the rank-two instance of the count
`#(Sym α d) = (#α + d - 1).choose d`. -/
noncomputable def symFinTwoEquiv (d : ℕ) : Sym (Fin 2) d ≃ Fin (d + 1) :=
  (Sym.equivNatSumOfFintype (Fin 2) d).trans <|
    ((finTwoArrowEquiv ℕ).subtypeEquiv fun _ => by
      simp [Fin.sum_univ_two, Finset.mem_antidiagonal]).trans
        (Finset.Nat.antidiagonalEquivFin d)

/-- `TauCeti.symFinTwoEquiv` is the number of entries equal to `0`. -/
@[simp]
theorem coe_symFinTwoEquiv_apply (d : ℕ) (s : Sym (Fin 2) d) :
    (symFinTwoEquiv d s : ℕ) = Multiset.count 0 (s : Multiset (Fin 2)) := (rfl)

/-- The inverse of `TauCeti.symFinTwoEquiv` spelled out: `i` many `0`s and `d - i` many `1`s. -/
@[simp]
theorem coe_symFinTwoEquiv_symm_apply (d : ℕ) (i : Fin (d + 1)) :
    (((symFinTwoEquiv d).symm i : Sym (Fin 2) d) : Multiset (Fin 2))
      = Multiset.replicate (i : ℕ) 0 + Multiset.replicate (d - (i : ℕ)) 1 := by
  first
  | simp [symFinTwoEquiv, Fin.sum_univ_two, Multiset.nsmul_singleton]

end TauCeti
end -- closes the original EOF section from source line 47
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/Sym/Basic.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/MvPolynomial/Symmetric/Substitution.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Substitution in symmetric multivariate polynomials

Substituting into a symmetric multivariate polynomial a family of polynomials that is permuted
along with the variables, for instance the same univariate polynomial in every variable,
preserves symmetry. For finitely many variables over a commutative ring, Mathlib's fundamental
theorem of symmetric polynomials (`MvPolynomial.esymmAlgHom_surjective`) then expresses the
substituted polynomial in the elementary symmetric polynomials.

## Main declarations

* `MvPolynomial.IsSymmetric.bind₁`: substituting an equivariant family of polynomials preserves
  symmetry.
* `MvPolynomial.IsSymmetric.bind₁_aeval_X`: uniform univariate substitution preserves
  symmetry.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}

/-- Substituting into a symmetric polynomial a family of polynomials `f` that is equivariant
under permutations of the variables, `rename e (f i) = f (e i)`, yields a symmetric
polynomial. -/
protected theorem IsSymmetric.bind₁ (hp : p.IsSymmetric) {f : σ → MvPolynomial σ R}
    (hf : ∀ (e : Equiv.Perm σ) (i : σ), rename e (f i) = f (e i)) :
    (bind₁ f p).IsSymmetric := fun e => by
  conv_rhs => rw [← hp e, bind₁_rename, Function.comp_def]
  simp_rw [rename_bind₁, hf]

/-- Substituting the same univariate polynomial into every variable of a symmetric multivariate
polynomial preserves symmetry. -/
theorem IsSymmetric.bind₁_aeval_X (hp : p.IsSymmetric) (q : Polynomial R) :
    (bind₁ (fun i => Polynomial.aeval (X i) q) p).IsSymmetric :=
  hp.bind₁ fun e i => by rw [← Polynomial.aeval_algHom_apply, rename_X]

end MvPolynomial
end -- closes the original EOF section from source line 29
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/MvPolynomial/Symmetric/Substitution.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Monic/OfCoeff.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The monic polynomial with prescribed lower coefficients

A monic polynomial of degree `n` is exactly its `n` lower coefficients: the leading term is forced
to be `X ^ n`. This file names the resulting polynomial `TauCeti.Polynomial.monicOfCoeff c` for a
tuple `c : Fin n → R`, and records that reading the coefficients back off is inverse to it.

The point of naming it is that it is the object against which analytic dependence on the
coefficients is stated: `TauCeti/Analysis/Polynomial/SimpleRoots/Basic.lean` differentiates
`(c, z) ↦ (monicOfCoeff c).eval z` in `c` and `z` jointly, so the lower coefficients must appear as
a *free* tuple rather than as the data of a polynomial subtype.

## Main declarations

* `TauCeti.Polynomial.monicOfCoeff`: the monic polynomial `X ^ n + ∑ i, c i * X ^ i` of degree `n`
  whose `n` lower coefficients are `c`.
* `TauCeti.Polynomial.monic_monicOfCoeff`, `TauCeti.Polynomial.natDegree_monicOfCoeff`,
  `TauCeti.Polynomial.eval_monicOfCoeff`: its monicity, its degree and its values.
* `TauCeti.Polynomial.coeff_monicOfCoeff` and `TauCeti.Polynomial.monicOfCoeff_coeff`: the
  coefficients are read back off, and every monic polynomial of degree `n` arises this way, so the
  two constructions are mutually inverse.
* `TauCeti.Polynomial.monicOfCoeff_add_single_zero`: moving the constant coefficient by `t` adds
  the constant `t`.

Mathlib writes the same polynomial in the same shape one universe up: `Polynomial.freeMonic R n`,
in `Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean`, is
`X ^ n + ∑ i, monomial i (MvPolynomial.X i)` over `MvPolynomial (Fin n) R`, of which
`monicOfCoeff c` is the specialization at `c`. Mathlib also has the same correspondence in bundled
form, as the composite of `Polynomial.monicEquivDegreeLT` with `Polynomial.degreeLTEquiv`;
`monicOfCoeff c` is by definition the image of `c` under the inverse of that composite, with the
degree-`< n` and monic subtypes unbundled away and without the `Nontrivial R` that
`monicEquivDegreeLT` carries. `TauCeti.Sym.coeffEquiv` is built from the bundled form, and
`TauCeti.Sym.toMonic_coeffEquiv_symm` identifies its inverse with `monicOfCoeff`.
-/

public section

namespace TauCeti

open Polynomial

namespace Polynomial

section OfCoeff

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The monic polynomial of degree `n` whose `n` lower coefficients are `c`, that is, the
specialization of Mathlib's `Polynomial.freeMonic` at the coefficient tuple `c`. It is the inverse
of the coefficient-reading half of `TauCeti.Sym.coeffEquiv`, and is the natural object to state
analytic dependence on the coefficients against: `TauCeti.Sym.coeffEquiv_symm_apply` describes the
inverse chart as its root multiset. -/
noncomputable def monicOfCoeff (c : Fin n → R) : R[X] :=
  X ^ n + ∑ i : Fin n, monomial (i : ℕ) (c i)

/-- The lower part of `TauCeti.Polynomial.monicOfCoeff` has degree less than `n`, which is where its
monicity and its degree come from. -/
private theorem degree_sum_monomial_lt (c : Fin n → R) :
    degree (∑ i : Fin n, monomial (i : ℕ) (c i)) < n := by
  first
  | simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt c

/-- The polynomial attached to a coefficient tuple is monic: its lower part has degree `< n`, so the
term `X ^ n` leads. -/
@[simp]
theorem monic_monicOfCoeff (c : Fin n → R) : (monicOfCoeff c).Monic :=
  monic_X_pow_add (degree_sum_monomial_lt c)

/-- The prescribed coefficients are read back off: this is the defining property of
`TauCeti.Polynomial.monicOfCoeff`. -/
@[simp]
theorem coeff_monicOfCoeff (c : Fin n → R) (i : Fin n) : (monicOfCoeff c).coeff (i : ℕ) = c i := by
  first
  | have hne : (i : ℕ) ≠ n := i.2.ne
    simp [monicOfCoeff, coeff_X_pow, coeff_monomial, hne, Fin.val_eq_val]

/-- The coefficient of `X ^ n` in `TauCeti.Polynomial.monicOfCoeff c` is its leading coefficient
`1`. -/
@[simp]
theorem coeff_monicOfCoeff_self (c : Fin n → R) : (monicOfCoeff c).coeff n = 1 := by
  first
  | simp [monicOfCoeff, coeff_monomial, fun i : Fin n ↦ i.2.ne]

/-- Monic polynomials with prescribed lower coefficients agree exactly when their
coefficient tuples agree. -/
@[simp]
theorem monicOfCoeff_inj (c d : Fin n → R) : monicOfCoeff c = monicOfCoeff d ↔ c = d := by
  first
  | refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    exact funext fun i ↦ by
      simpa only [coeff_monicOfCoeff] using congrArg (fun p : R[X] ↦ p.coeff i) h

/-- Evaluating the monic polynomial attached to a coefficient tuple: the leading power plus the
prescribed lower part. -/
theorem eval_monicOfCoeff (c : Fin n → R) (z : R) :
    (monicOfCoeff c).eval z = z ^ n + ∑ i : Fin n, c i * z ^ (i : ℕ) := by
  first
  | simp [monicOfCoeff, eval_finsetSum]

/-- Mapping coefficients commutes with forming the monic polynomial with prescribed lower
coefficients. -/
@[simp]
theorem map_monicOfCoeff {S : Type*} [CommSemiring S] (φ : R →+* S) (c : Fin n → R) :
    (monicOfCoeff c).map φ = monicOfCoeff (fun i ↦ φ (c i)) := by
  first
  | simp [monicOfCoeff, Polynomial.map_sum]

/-- Adding `t` to the constant coefficient of the tuple adds the constant polynomial `t`. -/
@[simp]
theorem monicOfCoeff_add_single_zero (c : Fin (n + 1) → R) (t : R) :
    monicOfCoeff (c + Pi.single 0 t) = monicOfCoeff c + C t := by
  first
  | have h : ∑ i : Fin (n + 1), monomial (i : ℕ) ((Pi.single 0 t : Fin (n + 1) → R) i) = C t := by
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hi]) (by simp)]
      simp
    simp only [monicOfCoeff, Pi.add_apply, map_add, Finset.sum_add_distrib, h, add_assoc]

variable [Nontrivial R]

/-- The polynomial attached to a tuple of `n` coefficients has degree exactly `n`, the degree of its
leading term `X ^ n`. -/
@[simp]
theorem natDegree_monicOfCoeff (c : Fin n → R) : (monicOfCoeff c).natDegree = n := by
  first
  | have hlt : degree (∑ i : Fin n, monomial (i : ℕ) (c i)) < degree (X ^ n : R[X]) := by
      rw [degree_X_pow]
      exact degree_sum_monomial_lt c
    rw [monicOfCoeff, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

/-- Every monic polynomial of degree `n` is the monic polynomial attached to its own lower
coefficients: together with `TauCeti.Polynomial.coeff_monicOfCoeff` this identifies the monic
polynomials of degree `n` with the coefficient tuples. -/
theorem monicOfCoeff_coeff {p : R[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    monicOfCoeff (fun i : Fin n => p.coeff (i : ℕ)) = p := by
  first
  | refine Polynomial.ext fun k => ?_
    rcases lt_trichotomy k n with hk | hk | hk
    · exact coeff_monicOfCoeff _ ⟨k, hk⟩
    · rw [hk, coeff_monicOfCoeff_self, ← hdeg, hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_monicOfCoeff]),
        coeff_eq_zero_of_natDegree_lt (by rwa [hdeg])]

end OfCoeff

end Polynomial

end TauCeti
end -- closes the original EOF section from source line 47
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Monic/OfCoeff.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/SymmetricPower.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The symmetric power of a field, charted by elementary symmetric functions

A point of the `n`-th symmetric power `Sym R n` is an unordered `n`-tuple of scalars, and the monic
polynomial `∏_{a ∈ s} (X - a)` records exactly that information: its coefficients are the
elementary symmetric functions of the tuple, up to sign. Over an algebraically closed field the
correspondence is a bijection in both directions, and composing it with Mathlib's identification of
monic degree-`n` polynomials with their lower coefficients presents `Sym K n` as the affine space
`Fin n → K`.

This is the algebraic heart of the *symmetric product chart*: for a Riemann surface `Σ` the
symmetric product `Sym^g(Σ)` is given its complex manifold structure by exactly this map, read in a
holomorphic coordinate on `Σ` — a local identification `Sym^g(ℂ) ≅ ℂ^g` whose coordinates are the
elementary symmetric functions of the `g` points. Only the pointwise algebra is settled here, and
it takes no analytic input: everything below is a statement about polynomials over a commutative
ring or a field. The topology of `Sym^g(Σ)`, its complex structure, and the analysis that uses them
are separate later steps.

## Main declarations

* `TauCeti.Sym.toMonic`: the monic polynomial of degree `n` whose roots, with multiplicity, are the
  points of `s : Sym R n`. This is Mathlib's `Polynomial.ofMultiset` restricted to a fixed
  cardinality, repackaged so that the target subtype records the degree.
* `TauCeti.Sym.coeff_toMonic`: Vieta's formulas, that the `k`-th coefficient of `toMonic s` is
  `(-1) ^ (n - k)` times the `(n - k)`-th elementary symmetric function of `s`.
* `TauCeti.Sym.toMonic_append`, `TauCeti.Sym.toMonic_cons`, `TauCeti.Sym.toMonic_replicate`: the
  map is multiplicative in the tuple, so adjoining a point multiplies by a linear factor and a
  constant tuple gives a pure power.
* `TauCeti.Sym.roots_toMonic`, `TauCeti.Sym.toMonic_injective`, `TauCeti.Sym.mem_iff_isRoot`: over
  an integral domain the tuple is recovered from the polynomial as its root multiset, and
  `TauCeti.Sym.toMonic_ofFn_eq_of_forall_isRoot`, that a monic polynomial of degree `n` with `n`
  distinct roots is the monic polynomial of the unordered tuple of those roots.
* `TauCeti.Sym.toMonic_coeffEquiv_symm`: the inverse chart, read as a polynomial rather than as a
  root multiset, is `TauCeti.Polynomial.monicOfCoeff`, the monic polynomial with prescribed lower
  coefficients of `TauCeti/RingTheory/Polynomial/Monic/OfCoeff.lean`.
* `TauCeti.Sym.monicEquiv`: over an algebraically closed field, taking roots with multiplicity
  inverts `toMonic`, so `Sym K n` is equivalent to the monic polynomials of degree `n`.
* `TauCeti.Sym.coeffEquiv`: the resulting chart `Sym K n ≃ (Fin n → K)`, with
  `TauCeti.Sym.coeffEquiv_apply` naming its coordinates as the signed elementary symmetric
  functions and `TauCeti.Sym.coeffEquiv_symm_apply` describing the inverse as a root-taking map.
* `TauCeti.Sym.mem_iff_pow_add_sum_coeffEquiv_mul_pow_eq_zero`: membership in the basepoint
  divisor is characterized by an affine equation in the chart.
* `TauCeti.Sym.coeffEquiv_one_apply` and `TauCeti.Sym.coeffEquiv_two_apply`: the chart in degrees
  one and two, pinning down the sign convention.
* `TauCeti.Sym.toMonic_ofFn` and `TauCeti.Sym.coeffEquiv_ofFn_apply`: read on an ordered tuple
  `f : Fin n → R` through `TauCeti.Sym.ofFn`, the monic polynomial is the product
  `∏ i, (X - C (f i))` of linear factors and the chart reads off its coefficients.
* `TauCeti.Sym.exists_map_eval_esymm_eq_eval`: over a commutative ring, applying a univariate
  polynomial to every point of a tuple acts on each elementary symmetric function by evaluating a
  multivariate polynomial at the elementary symmetric functions of the tuple.
* `TauCeti.Sym.exists_coeffEquiv_map_eval_coeffEquiv_symm_eq_eval`: applying a univariate
  polynomial to every point acts by multivariate polynomials in the chart coordinates, including
  at tuples where points collide.

Lane F4.1 of the analytic Heegaard Floer roadmap opens with "`Sym^g(Σ)` geometry: smooth complex
structure (elementary symmetric functions), the totally real tori `T_α`, `T_β`, …", after
Ozsváth--Szabó ([arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1). This file supplies
the algebra the first clause rests on, the correspondence between an unordered tuple and its monic
polynomial, and stops there; the linear algebra behind the second clause is
`TauCeti.IsMaximalTotallyReal.finrank_eq_half` in
`TauCeti/LinearAlgebra/TotallyReal/Finrank.lean`. Vieta's formulas,
the root multiset of a split monic polynomial, the multiset-to-polynomial map itself, and the
equivalence between monic polynomials of degree `n` and polynomials of degree `< n` are all
Mathlib's (`Multiset.prod_X_sub_C_coeff`,
`Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq`, `Polynomial.ofMultiset`,
`Polynomial.monicEquivDegreeLT`); nothing is vendored here.
-/

public section

open Multiset Polynomial

namespace TauCeti

namespace Sym

section Basic

variable {R : Type*} [CommRing R] {m n : ℕ}

/-! ### The monic polynomial of an unordered tuple -/

section Defs

variable [Nontrivial R]

/-- The monic polynomial `∏_{a ∈ s} (X - a)` of an unordered `n`-tuple `s`, bundled with its
monicity and the fact that its degree is `n`.

The underlying polynomial is Mathlib's `Polynomial.ofMultiset`; the point of the subtype is that
the degree is pinned to `n` rather than to the cardinality of the underlying multiset, which is
what `Polynomial.monicEquivDegreeLT` consumes. -/
@[expose]
noncomputable def toMonic (s : Sym R n) : { p : R[X] // p.Monic ∧ p.natDegree = n } :=
  ⟨ofMultiset (s : Multiset R), by simpa using monic_multisetProd_X_sub_C (s : Multiset R),
    by simp [Sym.card_coe]⟩

theorem coe_toMonic (s : Sym R n) : (toMonic s : R[X]) = ofMultiset (s : Multiset R) :=
  rfl

@[simp]
theorem monic_toMonic (s : Sym R n) : (toMonic s : R[X]).Monic :=
  (toMonic s).2.1

@[simp]
theorem natDegree_toMonic (s : Sym R n) : (toMonic s : R[X]).natDegree = n :=
  (toMonic s).2.2

@[simp]
theorem toMonic_nil : (toMonic (Sym.nil : Sym R 0) : R[X]) = 1 := by
  first
  | rw [coe_toMonic]
    simp

/-- Adjoining a point to a tuple multiplies its monic polynomial by the corresponding linear
factor. -/
@[simp]
theorem toMonic_cons (a : R) (s : Sym R n) :
    (toMonic (a ::ₛ s) : R[X]) = (X - C a) * (toMonic s : R[X]) := by
  first
  | simp only [coe_toMonic, Sym.coe_cons]
    simp

/-- The monic polynomial of a union of two tuples is the product of their monic polynomials: this
is the multiplicativity that makes `Polynomial.ofMultiset` an additive character. -/
@[simp]
theorem toMonic_append (s : Sym R n) (t : Sym R m) :
    (toMonic (s.append t) : R[X]) = (toMonic s : R[X]) * (toMonic t : R[X]) := by
  first
  | simp only [coe_toMonic, Sym.coe_append]
    exact ofMultiset.map_add_eq_mul _ _

/-- The monic polynomial of the unordered tuple underlying an ordered one `f : Fin n → R` is the
product of the corresponding linear factors. -/
theorem toMonic_ofFn (f : Fin n → R) : (toMonic (ofFn f) : R[X]) = ∏ i, (X - C (f i)) := by
  first
  | rw [coe_toMonic, coe_ofFn]
    simp [← List.prod_ofFn, List.map_ofFn, Function.comp_def]

/-- The monic polynomial of a constant tuple is a pure power of a linear factor. -/
@[simp]
theorem toMonic_replicate (a : R) : (toMonic (Sym.replicate n a) : R[X]) = (X - C a) ^ n := by
  first
  | rw [coe_toMonic, Sym.coe_replicate]
    simp

/-- Evaluating the monic polynomial of a tuple at `x` multiplies together the differences between
`x` and the points of the tuple. -/
@[simp]
theorem eval_toMonic (s : Sym R n) (x : R) :
    (toMonic s : R[X]).eval x = ((s : Multiset R).map fun a => x - a).prod := by
  first
  | rw [coe_toMonic]
    simp [eval_multiset_prod, Multiset.map_map]

/-- **Vieta's formulas** on the symmetric power: the `k`-th coefficient of the monic polynomial of
an unordered `n`-tuple is the `(n - k)`-th elementary symmetric function of the tuple, up to the
sign `(-1) ^ (n - k)`. -/
theorem coeff_toMonic (s : Sym R n) {k : ℕ} (hk : k ≤ n) :
    (toMonic s : R[X]).coeff k = (-1) ^ (n - k) * (s : Multiset R).esymm (n - k) := by
  first
  | have hcard : Multiset.card (s : Multiset R) = n := Sym.card_coe
    have hk' : k ≤ Multiset.card (s : Multiset R) := by rw [hcard]; exact hk
    rw [coe_toMonic]
    simpa [hcard] using (s : Multiset R).prod_X_sub_C_coeff hk'

/-- The constant term of the monic polynomial of a tuple is the signed product of its points. -/
@[simp]
theorem coeff_zero_toMonic (s : Sym R n) :
    (toMonic s : R[X]).coeff 0 = (-1) ^ n * (s : Multiset R).prod := by
  first
  | rw [coeff_zero_eq_eval_zero, eval_toMonic]
    simp [Sym.card_coe]

end Defs

section Domain

variable [IsDomain R]

/-- Over an integral domain the points of a tuple are recovered, with multiplicity, as the roots of
its monic polynomial. -/
@[simp]
theorem roots_toMonic (s : Sym R n) : (toMonic s : R[X]).roots = (s : Multiset R) := by
  first
  | rw [coe_toMonic]
    exact roots_ofMultiset _

/-- Over an integral domain a tuple is determined by its monic polynomial: two unordered `n`-tuples
with the same monic polynomial are equal. -/
theorem toMonic_injective : Function.Injective (toMonic (R := R) (n := n)) := fun s t h =>
  Sym.coe_injective <| ofMultiset_injective R <| by
    rw [← coe_toMonic s, ← coe_toMonic t, h]

/-- A scalar lies in a tuple exactly when it is a root of the tuple's monic polynomial. -/
theorem mem_iff_isRoot {a : R} {s : Sym R n} :
    a ∈ (s : Multiset R) ↔ (toMonic s : R[X]).IsRoot a := by
  first
  | rw [← roots_toMonic s, mem_roots (monic_toMonic s).ne_zero]

/-- A monic polynomial of degree `n` with `n` pairwise distinct roots is the monic polynomial of
the unordered tuple of those roots: a full set of simple roots pins the polynomial down. -/
theorem toMonic_ofFn_eq_of_forall_isRoot {p : R[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    {w : Fin n → R} (hw : Function.Injective w) (hroot : ∀ i, (p : R[X]).IsRoot (w i)) :
    (toMonic (ofFn w) : R[X]) = p := by
  first
  | have hle : (ofFn w : Multiset R) ≤ p.roots := by
      refine (Multiset.le_iff_subset (by rw [coe_ofFn]; simpa using List.nodup_ofFn.2 hw)).2
        fun a ha => ?_
      obtain ⟨i, rfl⟩ := mem_ofFn.1 (by simpa using ha)
      exact (mem_roots' (p := p)).2 ⟨hp.ne_zero, hroot i⟩
    have hcard : Multiset.card (ofFn w : Multiset R) = n := Sym.card_coe
    have hroots : (ofFn w : Multiset R) = p.roots :=
      Multiset.eq_of_le_of_card_le hle (by rw [hcard, ← hdeg]; exact p.card_roots')
    rw [coe_toMonic, ofMultiset_apply, hroots]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (by rw [← hroots, hcard, hdeg])

end Domain

end Basic

/-! ### The chart over an algebraically closed field -/

section Components

variable {K : Type*} [Field K] {n : ℕ}

/-! Mathlib builds `Polynomial.monicEquivDegreeLT` and `Polynomial.degreeLTEquiv` as anonymous
structure instances and states no `apply` or `symm_apply` lemma for either — it unfolds their
definitions where it needs them, as in `Mathlib/ModelTheory/Algebra/Field/IsAlgClosed.lean`. The
four lemmas here supply those missing component lemmas once, so that the chart proofs below rewrite
with named equations instead of reducing the composite equivalence. -/

/-- `Polynomial.degreeLTEquiv` reads off coefficients. -/
private theorem degreeLTEquiv_toEquiv_apply (p : degreeLT K n) (i : Fin n) :
    (degreeLTEquiv K n).toEquiv p i = (p : K[X]).coeff (i : ℕ) :=
  rfl

/-- `Polynomial.monicEquivDegreeLT` removes the leading term. -/
private theorem coe_monicEquivDegreeLT_apply (p : { p : K[X] // p.Monic ∧ p.natDegree = n }) :
    ((monicEquivDegreeLT n p : degreeLT K n) : K[X]) = (p : K[X]).eraseLead :=
  rfl

/-- The inverse of `Polynomial.degreeLTEquiv` assembles a polynomial from its coefficients. -/
private theorem coe_degreeLTEquiv_toEquiv_symm_apply (f : Fin n → K) :
    (((degreeLTEquiv K n).toEquiv.symm f : degreeLT K n) : K[X]) =
      ∑ i : Fin n, monomial (i : ℕ) (f i) :=
  rfl

/-- The inverse of `Polynomial.monicEquivDegreeLT` restores the leading term `X ^ n`. -/
private theorem coe_monicEquivDegreeLT_symm_apply (p : degreeLT K n) :
    (((monicEquivDegreeLT n).symm p : { p : K[X] // p.Monic ∧ p.natDegree = n }) : K[X]) =
      X ^ n + (p : K[X]) :=
  rfl

end Components

section AlgClosed

variable (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ)

/-- Over an algebraically closed field, `TauCeti.Sym.toMonic` is a bijection from the `n`-th
symmetric power onto the monic polynomials of degree `n`, inverted by taking roots with
multiplicity. -/
@[expose]
noncomputable def monicEquiv : Sym K n ≃ { p : K[X] // p.Monic ∧ p.natDegree = n } where
  toFun := toMonic
  invFun p := Sym.mk p.1.roots <| by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits p.1), p.2.2]
  left_inv s := Sym.coe_injective (roots_toMonic s)
  right_inv p := Subtype.ext <| by
    rw [coe_toMonic]
    simpa using prod_multiset_X_sub_C_of_monic_of_roots_card_eq p.2.1
      (splits_iff_card_roots.mp (IsAlgClosed.splits p.1))

@[simp]
theorem monicEquiv_apply (s : Sym K n) : monicEquiv K n s = toMonic s :=
  rfl

@[simp]
theorem coe_monicEquiv_symm_apply (p : { p : K[X] // p.Monic ∧ p.natDegree = n }) :
    (((monicEquiv K n).symm p : Sym K n) : Multiset K) = p.1.roots :=
  rfl

/-- The **elementary symmetric chart** on the `n`-th symmetric power of an algebraically closed
field: an unordered `n`-tuple is determined by, and freely determines, the `n` lower coefficients of
its monic polynomial.

By `TauCeti.Sym.coeffEquiv_apply` the `i`-th coordinate is `(-1) ^ (n - i)` times the `(n - i)`-th
elementary symmetric function of the tuple. -/
noncomputable def coeffEquiv : Sym K n ≃ (Fin n → K) :=
  (monicEquiv K n).trans ((monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv)

variable {K n}

/-- The chart reads off the lower coefficients of the monic polynomial of the tuple. -/
theorem coeffEquiv_apply_eq_coeff (s : Sym K n) (i : Fin n) :
    coeffEquiv K n s i = (toMonic s : K[X]).coeff i := by
  first
  | have hne : (i : ℕ) ≠ (toMonic s : K[X]).natDegree := by
      rw [natDegree_toMonic]
      exact i.2.ne
    rw [coeffEquiv, Equiv.trans_apply, Equiv.trans_apply, monicEquiv_apply,
      degreeLTEquiv_toEquiv_apply, coe_monicEquivDegreeLT_apply]
    exact eraseLead_coeff_of_ne _ hne

/-- The coordinates of the elementary symmetric chart are the elementary symmetric functions of the
tuple, in decreasing order and with alternating signs. -/
@[simp]
theorem coeffEquiv_apply (s : Sym K n) (i : Fin n) :
    coeffEquiv K n s i = (-1) ^ (n - (i : ℕ)) * (s : Multiset K).esymm (n - (i : ℕ)) := by
  first
  | rw [coeffEquiv_apply_eq_coeff, coeff_toMonic s i.2.le]

/-- The chart of an unordered tuple presented by an ordered one `f : Fin n → K` reads off the
coefficients of the product of the linear factors of `f`. -/
theorem coeffEquiv_ofFn_apply (f : Fin n → K) (i : Fin n) :
    coeffEquiv K n (ofFn f) i = (∏ j, (X - C (f j))).coeff i := by
  first
  | rw [coeffEquiv_apply_eq_coeff, toMonic_ofFn]

/-- The inverse chart, read as a polynomial rather than as a root multiset, is
`TauCeti.Polynomial.monicOfCoeff`: the monic polynomial of the tuple with prescribed coordinates is
the monic polynomial with those lower coefficients. Equivalently, the chart itself reads off the
lower coefficients of `TauCeti.Sym.toMonic`, which is `TauCeti.Sym.coeffEquiv_apply_eq_coeff`. -/
@[simp]
theorem toMonic_coeffEquiv_symm (c : Fin n → K) :
    (toMonic ((coeffEquiv K n).symm c) : K[X]) = Polynomial.monicOfCoeff c := by
  first
  | symm
    simpa only [← coeffEquiv_apply_eq_coeff, Equiv.apply_symm_apply] using
      Polynomial.monicOfCoeff_coeff (monic_toMonic ((coeffEquiv K n).symm c))
        (natDegree_toMonic (s := (coeffEquiv K n).symm c))

/-- The inverse chart sends a coefficient tuple to the root multiset of the monic polynomial it
determines. -/
@[simp]
theorem coeffEquiv_symm_apply (f : Fin n → K) : (((coeffEquiv K n).symm f : Sym K n) : Multiset K) =
      (Polynomial.monicOfCoeff f).roots := by
  first
  | rw [← roots_toMonic ((coeffEquiv K n).symm f), toMonic_coeffEquiv_symm]

/-- **The tuples through a point satisfy an affine equation in the elementary symmetric chart.** A
point `a` belongs to `s` exactly when the monic polynomial whose lower coefficients are the
coordinates of `s` vanishes at `a`. For `0 < n`, the equation has coefficient `1` on the
constant coordinate. In degree zero it reads `1 = 0`, so its locus is empty. -/
theorem mem_iff_pow_add_sum_coeffEquiv_mul_pow_eq_zero {a : K} {s : Sym K n} :
    s ∈ basepointDivisor a ↔ a ^ n + ∑ i : Fin n, coeffEquiv K n s i * a ^ (i : ℕ) = 0 := by
  first
  | simp only [mem_basepointDivisor]
    have h := toMonic_coeffEquiv_symm (coeffEquiv K n s)
    rw [Equiv.symm_apply_apply] at h
    rw [← _root_.Sym.mem_coe, mem_iff_isRoot, h, IsRoot.def, Polynomial.eval_monicOfCoeff]

/-- In degree one the chart is negation: the single coordinate of a one-point tuple is minus that
point. -/
theorem coeffEquiv_one_apply {s : Sym K 1} {a : K} (hs : (s : Multiset K) = {a}) :
    coeffEquiv K 1 s 0 = -a := by
  first
  | rw [coeffEquiv_apply, hs]
    simp [Multiset.esymm, Multiset.powersetCard_one]

/-- In degree two the chart is `{a, b} ↦ (ab, -(a + b))`: the two lower coefficients of
`(X - a) (X - b) = X ^ 2 - (a + b) X + ab`. -/
theorem coeffEquiv_two_apply {s : Sym K 2} {a b : K} (hs : (s : Multiset K) = {a, b}) :
    coeffEquiv K 2 s = ![a * b, -(a + b)] := by
  first
  | ext i
    fin_cases i <;> rw [coeffEquiv_apply, hs] <;> simp

end AlgClosed

/-! ### The action of a polynomial map in coefficient coordinates -/

section PolynomialMapAlg

open _root_.MvPolynomial Finset

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The `j`-th variable of a fundamental-theorem polynomial, read in elementary symmetric
coefficients: the `(j+1)`-st elementary symmetric function of a root tuple is `(-1) ^ (j+1)` times
coefficient `j.rev`, by Vieta's formulas. -/
private noncomputable def esymmInCoeff (j : Fin n) : MvPolynomial (Fin n) K :=
  MvPolynomial.C ((-1 : K) ^ ((j : ℕ) + 1)) * MvPolynomial.X j.rev

/-- Substituting the signed coefficient coordinates for the elementary symmetric polynomials. -/
private noncomputable def coeffSubst :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval esymmInCoeff

/-- Evaluating the coefficient substitution reads a fundamental-theorem polynomial in the signed
coefficient coordinates. -/
private theorem aeval_coeffSubst (c : Fin n → K) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval c (coeffSubst p) =
      MvPolynomial.aeval
        (fun j : Fin n => (-1 : K) ^ ((j : ℕ) + 1) * c j.rev) p := by
  first
  | rw [coeffSubst, MvPolynomial.comp_aeval_apply]
    refine congrArg (fun g => MvPolynomial.aeval g p) (funext fun j => ?_)
    rw [MvPolynomial.aeval_eq_eval]
    simp only [esymmInCoeff, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]

/-- **Applying a polynomial to a tuple acts polynomially on the elementary symmetric functions.**
Over any commutative ring, for every degree `k` there is a multivariate polynomial `Q k` such that
the `k`-th elementary symmetric function of the tuple obtained by applying `q` pointwise is the
evaluation of `Q k` at the elementary symmetric functions of the original tuple, with no
hypothesis excluding tuples of colliding points. This is the algebraic core of
`exists_coeffEquiv_map_eval_coeffEquiv_symm_eq_eval`, which reads the same statement in chart
coordinates. -/
theorem exists_map_eval_esymm_eq_eval (q : K[X]) :
    ∃ Q : ℕ → MvPolynomial (Fin n) K, ∀ (s : Sym K n) (k : ℕ),
      (Sym.map (fun z => eval z q) s : Multiset K).esymm k =
        MvPolynomial.eval (fun j : Fin n => (s : Multiset K).esymm ((j : ℕ) + 1)) (Q k) := by
  first
  | classical
    have hftsf : ∀ k : ℕ, ∃ W : MvPolynomial (Fin n) K,
        MvPolynomial.aeval (fun j : Fin n => esymm (Fin n) K ((j : ℕ) + 1)) W =
          MvPolynomial.bind₁ (fun i : Fin n => Polynomial.aeval (MvPolynomial.X i) q)
            (esymm (Fin n) K k) := fun k => by
      obtain ⟨W, hW⟩ := (esymmAlgHom_fin_bijective K n).surjective
        ⟨_, (esymm_isSymmetric (Fin n) K k).bind₁_aeval_X q⟩
      exact ⟨W, by rw [← esymmAlgHom_apply, hW]⟩
    choose W hW using hftsf
    refine ⟨W, fun s k => ?_⟩
    obtain ⟨v, hv⟩ := ofFn_surjective s
    have hcoe : (s : Multiset K) = univ.val.map v := by
      rw [← hv, Sym.coe_ofFn, ← Fin.univ_val_map]
    have hmap : (Sym.map (fun z => eval z q) s : Multiset K) =
        univ.val.map (fun j => Polynomial.eval (v j) q) := by
      rw [Sym.coe_map, hcoe, Multiset.map_map]
      rfl
    calc
      (Sym.map (fun z => eval z q) s : Multiset K).esymm k =
          MvPolynomial.aeval (fun j => Polynomial.eval (v j) q) (esymm (Fin n) K k) := by
        rw [hmap]
        exact (MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) K k
          (fun j => Polynomial.eval (v j) q)).symm
      _ = MvPolynomial.aeval (fun j => Polynomial.aeval (v j) q) (esymm (Fin n) K k) := by
        refine congrArg (fun g => MvPolynomial.aeval g (esymm (Fin n) K k))
          (funext fun j => (congrFun (Polynomial.coe_aeval_eq_eval (v j)) q).symm)
      _ = MvPolynomial.aeval v
            (MvPolynomial.bind₁ (fun j : Fin n => Polynomial.aeval (MvPolynomial.X j) q)
              (esymm (Fin n) K k)) := by
        rw [MvPolynomial.aeval_bind₁]
        refine congrArg (fun g => MvPolynomial.aeval g (esymm (Fin n) K k)) (funext fun j => ?_)
        calc
          Polynomial.aeval (v j) q =
              Polynomial.aeval (MvPolynomial.aeval v (MvPolynomial.X j)) q := by
            rw [MvPolynomial.aeval_X]
          _ = MvPolynomial.aeval v (Polynomial.aeval (MvPolynomial.X j) q) :=
            Polynomial.aeval_algHom_apply (MvPolynomial.aeval v) (MvPolynomial.X j) q
      _ = MvPolynomial.aeval v
            (MvPolynomial.aeval (fun j : Fin n => esymm (Fin n) K ((j : ℕ) + 1)) (W k)) := by
        rw [hW]
      _ = MvPolynomial.aeval (fun j : Fin n => (s : Multiset K).esymm ((j : ℕ) + 1)) (W k) := by
        rw [MvPolynomial.comp_aeval_apply]
        refine congrArg (fun g => MvPolynomial.aeval g (W k)) (funext fun j => ?_)
        rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hcoe]
      _ = MvPolynomial.eval (fun j : Fin n => (s : Multiset K).esymm ((j : ℕ) + 1)) (W k) := rfl

end PolynomialMapAlg

section PolynomialMap

open _root_.MvPolynomial Finset

variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}

/-- The `(j+1)`-st elementary symmetric function of a tuple equals its corresponding signed
coefficient coordinate. -/
private theorem _root_.Sym.esymm_succ_eq_neg_one_pow_mul_coeffEquiv (s : Sym K n) (j : Fin n) :
    (s : Multiset K).esymm ((j : ℕ) + 1) =
      (-1 : K) ^ ((j : ℕ) + 1) * coeffEquiv K n s j.rev := by
  first
  | rw [coeffEquiv_apply, Fin.val_rev, Nat.sub_sub_self (by have := j.isLt; omega)]
    have hsign : (-1 : K) ^ ((j : ℕ) + 1) * (-1 : K) ^ ((j : ℕ) + 1) = 1 := by
      rw [← pow_add, ← Nat.two_mul, pow_mul]
      norm_num
    rw [← mul_assoc, hsign, one_mul]

/-- **Applying a polynomial to a tuple acts polynomially in elementary symmetric
coefficients.** For every coefficient tuple `c`, including those representing colliding points,
the coefficients after applying `q` pointwise are evaluations of multivariate polynomials `Q`:
`exists_map_eval_esymm_eq_eval` read in the signed chart coordinates given by Vieta's formulas. -/
theorem exists_coeffEquiv_map_eval_coeffEquiv_symm_eq_eval (q : K[X]) :
    ∃ Q : Fin n → MvPolynomial (Fin n) K, ∀ c : Fin n → K,
      coeffEquiv K n (Sym.map (fun z => eval z q) ((coeffEquiv K n).symm c)) =
        fun i => eval c (Q i) := by
  first
  | obtain ⟨Wgen, hWgen⟩ := exists_map_eval_esymm_eq_eval (K := K) (n := n) q
    refine ⟨fun i => MvPolynomial.C ((-1 : K) ^ (n - (i : ℕ))) *
      coeffSubst (Wgen (n - (i : ℕ))), fun c => ?_⟩
    funext i
    have hsymm : ∀ j : Fin n, ((coeffEquiv K n).symm c : Multiset K).esymm ((j : ℕ) + 1) =
        (-1 : K) ^ ((j : ℕ) + 1) * c j.rev := by
      intro j
      rw [Sym.esymm_succ_eq_neg_one_pow_mul_coeffEquiv, Equiv.apply_symm_apply]
    calc
      coeffEquiv K n (Sym.map (fun z => eval z q) ((coeffEquiv K n).symm c)) i =
          (-1 : K) ^ (n - (i : ℕ)) *
            (Sym.map (fun z => eval z q) ((coeffEquiv K n).symm c) : Multiset K).esymm
              (n - (i : ℕ)) := by rw [coeffEquiv_apply]
      _ = (-1 : K) ^ (n - (i : ℕ)) * MvPolynomial.eval
            (fun j : Fin n => ((coeffEquiv K n).symm c : Multiset K).esymm ((j : ℕ) + 1))
            (Wgen (n - (i : ℕ))) := by
        rw [hWgen ((coeffEquiv K n).symm c) (n - (i : ℕ))]
      _ = (-1 : K) ^ (n - (i : ℕ)) * MvPolynomial.aeval
            (fun j : Fin n => ((coeffEquiv K n).symm c : Multiset K).esymm ((j : ℕ) + 1))
            (Wgen (n - (i : ℕ))) := rfl
      _ = (-1 : K) ^ (n - (i : ℕ)) * MvPolynomial.aeval
            (fun j : Fin n => (-1 : K) ^ ((j : ℕ) + 1) * c j.rev) (Wgen (n - (i : ℕ))) := by
        rw [funext hsymm]
      _ = MvPolynomial.eval c
          (MvPolynomial.C ((-1 : K) ^ (n - (i : ℕ))) * coeffSubst (Wgen (n - (i : ℕ)))) := by
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, ← MvPolynomial.aeval_eq_eval,
          ← aeval_coeffSubst]

end PolynomialMap

end Sym

end TauCeti
end -- closes the original EOF section from source line 85
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/SymmetricPower.lean -/

/- BEGIN SOURCE: TauCeti/Topology/Algebra/Polynomial/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Continuity of polynomial families

For a family of polynomials `f x` over a topological semiring, indexed by a parameter `x`, the
coefficients of a product are finite sums of products of coefficients of the factors. Hence if
every coefficient of each factor is continuous at a point, so is every coefficient of the product.
This is used to treat the product of a finite family of polynomials with continuous coefficients
as a single polynomial family.

If the degrees of the family are bounded and its coefficients are continuous, then the evaluation
`(x, t) ↦ (f x).eval t` is jointly continuous, since it is a finite sum of products of
coefficients with powers of `t`. The basic example of a family with continuous coefficients is
the monic polynomial `TauCeti.Polynomial.monicOfCoeff a` as a function of its coefficient tuple
`a`.

## Main results

* `Polynomial.continuousAt_eval`: evaluation along a continuous point for a family of locally
  bounded degree.
* `Polynomial.continuousAt_coeff_mul`: coefficients of a product of two families.
* `Polynomial.continuousAt_coeff_prod`: coefficients of a finite product of families.
* `Polynomial.continuous_eval_of_continuous_coeff`: joint continuity of the evaluation of a family
  of bounded degree.
* `Polynomial.continuous_evalEval`: joint continuity of bivariate polynomial evaluation.
* `TauCeti.Polynomial.continuous_coeff_monicOfCoeff`: the coefficients of `monicOfCoeff a` are
  continuous in `a`.
* `TauCeti.Polynomial.continuous_coeff_prod_X_sub_C`: the coefficients of `∏ i ∈ s, (X - C (f i))`
  are continuous in the tuple of roots `f`.
-/

public section

open Filter Topology
open scoped Polynomial.Bivariate

namespace Polynomial

/-- Evaluation of a bivariate polynomial is jointly continuous in its two arguments. -/
theorem continuous_evalEval {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] (P : R[X][Y]) :
    Continuous fun z : R × R ↦ P.evalEval z.1 z.2 := by
  first
  | have key (x y : R) : P.evalEval x y =
        ∑ j ∈ P.support, (P.coeff j).eval x * y ^ j := by
      rw [Polynomial.evalEval, Polynomial.eval_eq_sum (p := P)]
      simp only [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C]
    simp only [key]
    exact continuous_finsetSum _ fun j _ ↦
      ((P.coeff j).continuous.comp continuous_fst).mul (continuous_snd.pow j)

end Polynomial

namespace Polynomial

/-- Evaluation along a point continuous at `x₀` is continuous at `x₀` if the coefficients of
index at most `d` are continuous there and the family has degree bounded by `d` nearby. -/
theorem continuousAt_eval {X R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [Semiring R] [IsTopologicalSemiring R] {f : X → R[X]} {r : X → R} {x₀ : X} {d : ℕ}
    (hf : ∀ i ≤ d, ContinuousAt (fun x ↦ (f x).coeff i) x₀)
    (hd : ∀ᶠ x in 𝓝 x₀, (f x).natDegree ≤ d) (hr : ContinuousAt r x₀) :
    ContinuousAt (fun x ↦ (f x).eval (r x)) x₀ := by
  first
  | have heq : (fun x ↦ (f x).eval (r x)) =ᶠ[𝓝 x₀]
        fun x ↦ ∑ i ∈ Finset.range (d + 1), (f x).coeff i * r x ^ i := by
      filter_upwards [hd] with x hx
      exact eval_eq_sum_range' (Nat.lt_succ_of_le hx) _
    have hc : ContinuousAt (fun x ↦ ∑ i ∈ Finset.range (d + 1),
        (f x).coeff i * r x ^ i) x₀ :=
      tendsto_finsetSum _ fun i hi ↦ (hf i (Finset.mem_range_succ_iff.1 hi)).mul (hr.pow i)
    exact hc.congr_of_eventuallyEq heq

variable {X R ι : Type*} [TopologicalSpace X] [TopologicalSpace R] {x₀ : X}

/-- The coefficient of index `i` in a product of two polynomial families is continuous at `x₀`
if the coefficients of indices at most `i` in both factors are continuous there. -/
theorem continuousAt_coeff_mul [Semiring R] [IsTopologicalSemiring R] {f g : X → R[X]} {i : ℕ}
    (hf : ∀ j ≤ i, ContinuousAt (fun x ↦ (f x).coeff j) x₀)
    (hg : ∀ j ≤ i, ContinuousAt (fun x ↦ (g x).coeff j) x₀) :
    ContinuousAt (fun x ↦ (f x * g x).coeff i) x₀ := by
  first
  | simp only [coeff_mul]
    refine tendsto_finsetSum _ fun p hp ↦ ?_
    have hp := Finset.mem_antidiagonal.mp hp
    exact (hf p.1 (by omega)).mul (hg p.2 (by omega))

/-- The coefficient of index `i` in a finite product of polynomial families is continuous at `x₀`
if the coefficients of indices at most `i` in every factor are continuous there. -/
theorem continuousAt_coeff_prod [CommSemiring R] [IsTopologicalSemiring R]
    {f : ι → X → R[X]} (s : Finset ι) {i : ℕ}
    (hf : ∀ k ∈ s, ∀ j ≤ i, ContinuousAt (fun x ↦ (f k x).coeff j) x₀) :
    ContinuousAt (fun x ↦ (∏ k ∈ s, f k x).coeff i) x₀ := by
  first
  | classical
    induction s using Finset.induction_on generalizing i with
    | empty =>
      simp only [Finset.prod_empty]
      exact continuousAt_const
    | insert k s hk ih =>
      simp only [Finset.prod_insert hk]
      exact continuousAt_coeff_mul (hf k (Finset.mem_insert_self k s))
        (fun j hj ↦ ih fun l hl m hm ↦ hf l (Finset.mem_insert_of_mem hl) m (hm.trans hj))

/-- If a family of polynomials has degree at most `d` and its coefficients of index at most `d` are
continuous, then its evaluation is jointly continuous in the parameter and the point. -/
theorem continuous_eval_of_continuous_coeff [Semiring R] [IsTopologicalSemiring R]
    {f : X → R[X]} {d : ℕ}
    (hf : ∀ i ≤ d, Continuous fun x => (f x).coeff i) (hd : ∀ x, (f x).natDegree ≤ d) :
    Continuous fun z : X × R => (f z.1).eval z.2 := by
  first
  | refine continuous_iff_continuousAt.2 fun z ↦ ?_
    exact continuousAt_eval (fun i hi ↦ ((hf i hi).comp continuous_fst).continuousAt)
      (.of_forall fun y ↦ hd y.1) continuous_snd.continuousAt

end Polynomial

namespace TauCeti.Polynomial

open _root_.Polynomial

/-- Each coefficient of the monic polynomial `monicOfCoeff a` is a continuous function of the
coefficient tuple `a`: it is either constant or a coordinate of `a`. -/
theorem continuous_coeff_monicOfCoeff {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {n : ℕ} (j : ℕ) : Continuous fun a : Fin n → R ↦ (monicOfCoeff a).coeff j := by
  first
  | rcases subsingleton_or_nontrivial R with hR | hR
    · exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
    rcases lt_trichotomy j n with hj | rfl | hj
    · rw [funext fun a ↦ coeff_monicOfCoeff a ⟨j, hj⟩]
      exact continuous_apply _
    · rw [funext (coeff_monicOfCoeff_self (R := R))]
      exact continuous_const
    · rw [funext fun a ↦ coeff_eq_zero_of_natDegree_lt ((natDegree_monicOfCoeff a).trans_lt hj)]
      exact continuous_const

/-- The coefficients of `∏ i ∈ s, (X - C (f i))` depend continuously on the tuple `f` of roots.

Each coefficient is, up to sign, an elementary symmetric function of the roots, so continuity of the
ring operations is all that is used. -/
theorem continuous_coeff_prod_X_sub_C {ι R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (s : Finset ι) (k : ℕ) :
    Continuous fun f : ι → R => (∏ i ∈ s, (X - C (f i))).coeff k := by
  first
  | refine continuous_iff_continuousAt.2 fun f₀ ↦ ?_
    refine continuousAt_coeff_prod (f := fun i (f : ι → R) ↦ X - C (f i)) s fun i _ j _ ↦ ?_
    simp only [coeff_sub, coeff_X, coeff_C]
    split_ifs <;>
      first
      | exact continuousAt_const
      | exact (continuous_const.sub (continuous_apply i)).continuousAt

end TauCeti.Polynomial
end -- closes the original EOF section from source line 45
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Topology/Algebra/Polynomial/Basic.lean -/

/- BEGIN SOURCE: TauCeti/Data/Sym/Disjoint.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Tuples mapped into pairwise disjoint ranges

An ordered tuple mapped pointwise into pairwise disjoint ranges is determined by the unordered
tuple it presents. This file proves that injectivity statement and characterizes the range by
counting how many points lie in each component range. The corresponding topological open embedding
is in `TauCeti/Topology/Sym/Disjoint.lean`.

## Main declarations

* `TauCeti.Sym.ofFn_map_injective`: ordered tuples mapped into pairwise disjoint ranges are
  determined by the unordered tuples they present, with `TauCeti.Sym.mem_range_ofFn_map`
  describing those unordered tuples.
-/

public section

namespace TauCeti

namespace Sym

variable {α : Type*} {n : ℕ}

/-! ### Tuples mapped into pairwise disjoint ranges -/

/-- An ordered tuple mapped pointwise into pairwise disjoint ranges is determined by the unordered
tuple it presents. A permutation matching two such tuples must fix every index. -/
theorem ofFn_map_injective {X : Fin n → Type*} (f : ∀ i, X i → α)
    (hf : ∀ i, Function.Injective (f i))
    (h : Pairwise (Function.onFun Disjoint fun i => Set.range (f i))) :
    Function.Injective fun x : ∀ i, X i => ofFn fun i => f i (x i) := by
  first
  | intro x y hxy
    obtain ⟨σ, hσ⟩ := ofFn_eq_ofFn_iff.1 hxy
    have hval : ∀ i, f (σ i) (x (σ i)) = f i (y i) := fun i => congrFun hσ i
    have hfix : ∀ i, σ i = i := fun i => by
      by_contra hne
      exact Set.disjoint_left.1 (h hne) (Set.mem_range_self (x (σ i)))
        ⟨y i, (hval i).symm⟩
    exact funext fun i => hf i <|
      (congrArg (fun j => f j (x j)) (hfix i)).symm.trans (hval i)

attribute [local instance] Classical.propDecidable

/-- The range of ordered tuples mapped pointwise into pairwise disjoint ranges consists exactly of
the unordered tuples having one point in each range. -/
theorem mem_range_ofFn_map {X : Fin n → Type*} (f : ∀ i, X i → α)
    (h : Pairwise (Function.onFun Disjoint fun i => Set.range (f i))) {w : Sym α n} :
    w ∈ Set.range (fun x : ∀ i, X i => ofFn fun i => f i (x i)) ↔
      ∀ i, Multiset.card
        (Multiset.filter (· ∈ Set.range (f i)) (w : Multiset α)) = 1 := by
  first
  | classical
    constructor
    · rintro ⟨x, rfl⟩ i
      set a : Fin n → α := fun j => f j (x j)
      have ha : Function.Injective a := by
        intro j k hjk
        by_contra hne
        exact Set.disjoint_left.1 (h hne) (Set.mem_range_self (x j))
          ⟨x k, hjk.symm⟩
      have hnodup : (ofFn a : Multiset α).Nodup := by
        rw [coe_ofFn]
        exact List.nodup_ofFn.2 ha
      have hfilter : Multiset.filter (· ∈ Set.range (f i)) (ofFn a : Multiset α) = {a i} := by
        apply (Multiset.Nodup.ext (hnodup.filter _) (Multiset.nodup_singleton _)).2
        intro b
        rw [Multiset.mem_filter, Multiset.mem_singleton]
        constructor
        · rintro ⟨hb, hbi⟩
          obtain ⟨j, hj⟩ := mem_ofFn.1 (_root_.Sym.mem_coe.1 hb)
          have hji : j = i := by
            by_contra hne
            exact Set.disjoint_left.1 (h hne) ⟨x j, hj⟩ hbi
          simpa [hji] using hj.symm
        · rintro rfl
          exact ⟨_root_.Sym.mem_coe.2 (mem_ofFn.2 ⟨i, rfl⟩), Set.mem_range_self (x i)⟩
      rw [hfilter]
      simp
    · intro hcount
      have hex : ∀ i, ∃ a, a ∈ w ∧ a ∈ Set.range (f i) := by
        intro i
        have hpos : 0 < Multiset.card
            (Multiset.filter (· ∈ Set.range (f i)) (w : Multiset α)) := by
          rw [hcount i]
          exact Nat.zero_lt_succ 0
        obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
        exact ⟨a, (_root_.Sym.mem_coe.1 (Multiset.mem_filter.1 ha).1),
          (Multiset.mem_filter.1 ha).2⟩
      choose a ha using hex
      have haw : ∀ i, a i ∈ w := fun i => (ha i).1
      have har : ∀ i, a i ∈ Set.range (f i) := fun i => (ha i).2
      have hainj : Function.Injective a := by
        intro i j hij
        by_contra hne
        exact Set.disjoint_left.1 (h hne) (har i) (hij.symm ▸ har j)
      choose x hx using har
      have hnodup : (↑(List.ofFn a) : Multiset α).Nodup := List.nodup_ofFn.2 hainj
      have hle : (↑(List.ofFn a) : Multiset α) ≤ (w : Multiset α) :=
        (Multiset.le_iff_subset hnodup).2 fun b hb => by
          rw [← coe_ofFn] at hb
          obtain ⟨i, hi⟩ := mem_ofFn.1 (_root_.Sym.mem_coe.1 hb)
          exact _root_.Sym.mem_coe.2 (hi ▸ haw i)
      have heq : (↑(List.ofFn a) : Multiset α) = (w : Multiset α) :=
        Multiset.eq_of_le_of_card_le hle (by simp)
      have hofa : ofFn a = w := Sym.coe_injective (by simpa using heq)
      refine ⟨x, ?_⟩
      exact (congrArg ofFn (funext hx)).trans hofa

end Sym

end TauCeti
end -- closes the original EOF section from source line 27
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/Sym/Disjoint.lean -/

/- BEGIN SOURCE: TauCeti/Topology/Sym/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The symmetric power of a topological space

The `n`-th symmetric power `Sym α n` of a type is the type of unordered `n`-tuples of points of
`α`. It is the quotient of the space `Fin n → α` of ordered tuples by the permutation action, and
this file gives it the corresponding quotient topology, together with the API that a quotient
topology is used through: the quotient map is continuous, and a map out of `Sym α n` is continuous
exactly when its composition with the quotient map is.

The quotient map is `TauCeti.Sym.ofFn` of `TauCeti/Data/Sym/Basic.lean`, which reads an ordered
tuple as an unordered one; the `Fin n → α` form is the one that carries a product topology, so it
is what the quotient topology is defined against. Its surjectivity and the description
`TauCeti.Sym.ofFn_eq_ofFn_iff` of its fibres as the orbits of the permutation action are the two
facts about it used below.

## Main declarations

* `TauCeti.Sym.preimage_image_ofFn`: the saturation of a set of ordered tuples under `ofFn` is the
  union of its reindexings.
* `TauCeti.Sym.instTopologicalSpace`: the quotient topology on `Sym α n`, coinduced along `ofFn`.
* `TauCeti.Sym.isQuotientMap_ofFn`, `TauCeti.Sym.continuous_ofFn` and
  `TauCeti.Sym.continuous_iff_comp_ofFn`: the resulting quotient-map API.
* `TauCeti.Sym.isOpenMap_ofFn`, `TauCeti.Sym.isClosedMap_ofFn` and
  `TauCeti.Sym.isOpenQuotientMap_ofFn`: the quotient map is open and closed, the permutation group
  being finite.
* `TauCeti.Sym.continuous_map`, `TauCeti.Sym.isOpenMap_map` and
  `TauCeti.Sym.isOpenEmbedding_map`: the `n`-th symmetric power of a continuous, open, or open
  embedding map is again one; in particular the symmetric power of an open subspace is an open
  subspace of the symmetric power.
* `TauCeti.Sym.isOpen_setOf_forall_mem`: the tuples with all their points in an open set form an
  open set.
* `TauCeti.Sym.continuous_append` and `TauCeti.Sym.isOpenMap_append`: concatenation of symmetric
  powers is continuous and open.
* `TauCeti.Sym.instCompactSpace` and `TauCeti.Sym.instT2Space`: the symmetric power of a compact
  space is compact, and that of a Hausdorff space is Hausdorff.

Lane F4.1 of the analytic Heegaard Floer roadmap needs `Sym^g(Σ)` as a space before it can be
given a complex structure; this file supplies the underlying topology, and
`TauCeti/Analysis/Polynomial/SymmetricPower.lean` identifies it, over an algebraically closed
normed field, with affine space through the elementary symmetric functions.
-/

public section

open Topology

namespace TauCeti

namespace Sym

variable {α β : Type*} {m n : ℕ}

/-! ### The fibres of the quotient map -/

/-- The saturation of a set of ordered tuples under `ofFn` is the union of its reindexings. -/
theorem preimage_image_ofFn (s : Set (Fin n → α)) :
    ofFn ⁻¹' (ofFn '' s) = ⋃ σ : Equiv.Perm (Fin n), (· ∘ σ) ⁻¹' s := by
  first
  | ext g
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨f, hf, hfg⟩
      obtain ⟨σ, rfl⟩ := ofFn_eq_ofFn_iff.1 hfg
      exact ⟨σ.symm, by simpa [Function.comp_assoc] using hf⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨g ∘ σ, hσ, ofFn_comp_perm σ g⟩

/-! ### The quotient topology -/

variable [TopologicalSpace α] [TopologicalSpace β]

/-- The `n`-th symmetric power of a topological space carries the quotient topology of the
permutation action on ordered `n`-tuples, presented as the topology coinduced along
`TauCeti.Sym.ofFn`. -/
instance instTopologicalSpace : TopologicalSpace (Sym α n) :=
  .coinduced ofFn inferInstance

/-- The quotient map onto the symmetric power is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofFn : Continuous (ofFn : (Fin n → α) → Sym α n) :=
  continuous_coinduced_rng

/-- `ofFn` presents `Sym α n` as a topological quotient of `Fin n → α`. -/
theorem isQuotientMap_ofFn : IsQuotientMap (ofFn : (Fin n → α) → Sym α n) :=
  ⟨⟨rfl⟩, ofFn_surjective⟩

/-- A map out of a symmetric power is continuous exactly when the associated map on ordered
tuples is; this is the universal property of the quotient topology. -/
theorem continuous_iff_comp_ofFn {g : Sym α n → β} : Continuous g ↔ Continuous (g ∘ ofFn) :=
  isQuotientMap_ofFn.continuous_iff

/-- The quotient map onto the symmetric power is open: the saturation of an open set is the union
of its reindexings, each of them open. -/
theorem isOpenMap_ofFn : IsOpenMap (ofFn : (Fin n → α) → Sym α n) := fun s hs => by
  rw [← isQuotientMap_ofFn.isCoinducing.isOpen_preimage, preimage_image_ofFn]
  exact isOpen_iUnion fun σ => hs.preimage (Pi.continuous_precomp σ)

/-- The quotient map onto the symmetric power is closed: the saturation of a closed set is the
union of its reindexings, a *finite* union of closed sets. -/
theorem isClosedMap_ofFn : IsClosedMap (ofFn : (Fin n → α) → Sym α n) := fun s hs => by
  rw [← isQuotientMap_ofFn.isCoinducing.isClosed_preimage, preimage_image_ofFn]
  exact isClosed_iUnion_of_finite fun σ => hs.preimage (Pi.continuous_precomp σ)

/-- The quotient map onto the symmetric power is an open quotient map. -/
theorem isOpenQuotientMap_ofFn : IsOpenQuotientMap (ofFn : (Fin n → α) → Sym α n) :=
  .of_isOpenMap_isQuotientMap isOpenMap_ofFn isQuotientMap_ofFn

/-! ### Functoriality -/

/-- The symmetric power of a continuous map is continuous. -/
@[continuity, fun_prop]
theorem continuous_map {f : α → β} (hf : Continuous f) :
    Continuous (Sym.map f : Sym α n → Sym β n) := by
  first
  | rw [continuous_iff_comp_ofFn, map_comp_ofFn]
    exact continuous_ofFn.comp (Continuous.piMap fun _ => hf)

/-- The symmetric power of an open map is open. -/
theorem isOpenMap_map {f : α → β} (hf : IsOpenMap f) :
    IsOpenMap (Sym.map f : Sym α n → Sym β n) := by
  first
  | rw [isOpenQuotientMap_ofFn.isOpenMap_iff, map_comp_ofFn]
    exact isOpenMap_ofFn.comp (IsOpenMap.piMap (fun _ => hf) (by simp))

/-- The symmetric power of an open embedding is an open embedding: the `n`-th symmetric power of
an open subspace is an open subspace of the `n`-th symmetric power. -/
theorem isOpenEmbedding_map {f : α → β} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (Sym.map f : Sym α n → Sym β n) :=
  .of_continuous_injective_isOpenMap (continuous_map hf.continuous)
    (Sym.map_injective hf.injective n) (isOpenMap_map hf.isOpenMap)

/-- The unordered tuples all of whose points lie in an open set form an open subset of the
symmetric power: the range of the symmetric power of the inclusion of that open set. -/
theorem isOpen_setOf_forall_mem {V : Set α} (hV : IsOpen V) :
    IsOpen {s : Sym α n | ∀ a ∈ s, a ∈ V} := by
  first
  | convert (isOpenEmbedding_map (n := n) hV.isOpenEmbedding_subtypeVal).isOpen_range using 1
    ext s
    rw [Set.mem_ofPred_eq, mem_range_map, Subtype.range_coe]

omit [TopologicalSpace α] in
/-- Concatenation of unordered tuples read on ordered ones: it is presented by `Fin.append`, as an
equality of maps out of pairs of ordered tuples. -/
private theorem append_comp_prodMap_ofFn :
    (fun p : Sym α n × Sym α m => p.1.append p.2) ∘ Prod.map ofFn ofFn =
      ofFn ∘ fun q : (Fin n → α) × (Fin m → α) => Fin.append q.1 q.2 := by
  first
  | funext p
    obtain ⟨f, g⟩ := p
    exact (ofFn_fin_append f g).symm

/-- Concatenation of two symmetric-power points is continuous. -/
@[continuity, fun_prop]
theorem continuous_append :
    Continuous fun p : Sym α n × Sym α m => p.1.append p.2 := by
  first
  | rw [← (isOpenQuotientMap_ofFn.prodMap isOpenQuotientMap_ofFn).continuous_comp_iff,
      append_comp_prodMap_ofFn]
    exact continuous_ofFn.comp (Fin.continuous_append n m)

/-- Concatenation of two symmetric-power points is an open map. -/
theorem isOpenMap_append :
    IsOpenMap fun p : Sym α n × Sym α m => p.1.append p.2 := by
  first
  | have hcoe : ⇑(Fin.appendHomeomorph (X := α) n m) =
        fun q : (Fin n → α) × (Fin m → α) => Fin.append q.1 q.2 := by
      funext q i
      simp
    rw [(isOpenQuotientMap_ofFn.prodMap isOpenQuotientMap_ofFn).isOpenMap_iff,
      append_comp_prodMap_ofFn, ← hcoe]
    exact isOpenMap_ofFn.comp (Fin.appendHomeomorph n m).isOpenMap

/-! ### Separation and compactness -/

/-- The symmetric power of a compact space is compact, being a continuous image of a finite power
of that space. -/
instance instCompactSpace [CompactSpace α] : CompactSpace (Sym α n) :=
  ⟨by
    rw [← Set.image_univ_of_surjective (ofFn_surjective (α := α) (n := n))]
    exact isCompact_univ.image continuous_ofFn⟩

/-- The symmetric power of a Hausdorff space is Hausdorff: `ofFn` is an open quotient map, and the
relation it induces is the finite union, over permutations, of the graphs of the reindexing maps,
hence closed. -/
instance instT2Space [T2Space α] : T2Space (Sym α n) := by
  first
  | rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_ofFn]
    have hrel : {q : (Fin n → α) × (Fin n → α) | ofFn q.1 = ofFn q.2} =
        ⋃ σ : Equiv.Perm (Fin n), {q : (Fin n → α) × (Fin n → α) | q.1 ∘ σ = q.2} := by
      ext q
      simpa using ofFn_eq_ofFn_iff
    rw [hrel]
    exact isClosed_iUnion_of_finite fun σ =>
      isClosed_eq ((Pi.continuous_precomp σ).comp continuous_fst) continuous_snd

end Sym

end TauCeti
end -- closes the original EOF section from source line 56
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Topology/Sym/Basic.lean -/

/- BEGIN SOURCE: TauCeti/Topology/Sym/Disjoint.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Disjoint open embeddings into a symmetric power

Given open embeddings with pairwise disjoint ranges, ordered tuples mapped pointwise through those
embeddings embed openly as unordered tuples. In particular, given pairwise disjoint open
neighbourhoods `U i` of `n` distinct points, their product is an open subspace of `Sym α n`;
obtaining such neighbourhoods in a Hausdorff space is a separate step. The proof comes from
`TauCeti.Sym.ofFn` being continuous and open together with `IsOpenEmbedding.piMap`.

Splitting over the distinct points of a tuple, with the multiplicities as the degrees, is how the
symmetric power of a surface is charted: a neighbourhood of a tuple with
distinct points `z₁, …, z_k` of multiplicities `n₁, …, n_k` is a product of the symmetric powers
`Sym^{n_j}` of disjoint coordinate discs, each of which is an open subspace of affine space by
`TauCeti.Sym.isOpenEmbedding_coeffEquiv_comp_map`. Lane F4.1 of the analytic Heegaard Floer
roadmap needs exactly this to give `Sym^g(Σ)` its complex structure, after Ozsváth--Szabó
([arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1). The coefficient homeomorphism
is in `TauCeti/Analysis/Polynomial/SymmetricPower.lean`, while the charts and charted structure are
in `TauCeti/Geometry/Manifold/SymmetricPower.lean`. Family-level concatenation along disjoint open
sets, and the Hausdorff separation producing the family that a given tuple needs, are in
`TauCeti/Topology/Sym/Family.lean`.

## Main declaration

* `TauCeti.Sym.isOpenEmbedding_ofFn_map`: open embeddings with pairwise disjoint ranges induce an
  open embedding from their product into the symmetric power.
-/

public section

open Topology

namespace TauCeti

namespace Sym

variable {α : Type*} [TopologicalSpace α] {n : ℕ}

/-! ### Tuples mapped into pairwise disjoint open ranges -/

/-- **Away from the diagonal the symmetric power is a product.** Open embeddings with pairwise
disjoint ranges induce an open embedding from their product into the symmetric power. Applied to
subtype inclusions, this says conditionally that given pairwise disjoint open neighbourhoods `U i`
of `n` distinct points, their product is an open subspace of `Sym α n`; constructing such a family
in a Hausdorff space is a separate step. -/
theorem isOpenEmbedding_ofFn_map {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]
    (f : ∀ i, X i → α) (hf : ∀ i, IsOpenEmbedding (f i))
    (h : Pairwise (Function.onFun Disjoint fun i => Set.range (f i))) :
    IsOpenEmbedding fun x : ∀ i, X i => ofFn fun i => f i (x i) := by
  first
  | refine .of_continuous_injective_isOpenMap ?_
      (ofFn_map_injective f (fun i => (hf i).injective) h) ?_
    · exact continuous_ofFn.comp (Continuous.piMap fun i => (hf i).continuous)
    · exact isOpenMap_ofFn.comp (IsOpenEmbedding.piMap hf).isOpenMap

end Sym

end TauCeti
end -- closes the original EOF section from source line 39
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Topology/Sym/Disjoint.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Polynomial/SymmetricPower.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The elementary symmetric chart is a homeomorphism

`TauCeti.Sym.coeffEquiv` presents the `n`-th symmetric power of an algebraically closed field `K`
as the affine space `Fin n → K`, by sending an unordered `n`-tuple to the lower coefficients of the
monic polynomial having it as its root multiset. That equivalence is pure algebra. This file proves
that, when `K` is a proper normed field — `ℂ` being the case of interest — it is a
**homeomorphism** for the quotient topology of `TauCeti.Sym.instTopologicalSpace`.

Both halves are elementary, but neither is formal:

* the coefficients are polynomial in the roots, so the chart is continuous;
* the roots are *not* a polynomial function of the coefficients, and continuity of the inverse is
  the classical statement that the roots of a monic polynomial depend continuously on its
  coefficients. It is obtained here from **Cauchy's bound** `Polynomial.cauchyBound`: a root of a
  monic polynomial is bounded by its coefficients, so the coefficient map is proper, hence closed,
  and a closed continuous bijection is a homeomorphism.

## Main declarations

* `TauCeti.Sym.continuous_coeffEquiv_comp_ofFn`: the coefficients depend continuously on an
  ordered tuple of roots.
* `TauCeti.Polynomial.analyticAt_coeff_prod_X_sub_C` and
  `TauCeti.Sym.analyticAt_coeffEquiv_ofFn`: the same forward coefficient map is analytic over any
  nontrivially normed field.
* `TauCeti.Sym.norm_le_norm_coeffEquiv_ofFn_add_one`: Cauchy's bound on the symmetric power, that
  an ordered tuple is bounded by one more than the norm of its coefficient tuple.
* `TauCeti.Sym.isProperMap_coeffEquiv_comp_ofFn`: consequently the coefficient map
  `(Fin n → K) → (Fin n → K)` is proper.
* `TauCeti.Sym.coeffHomeomorph`: the **elementary symmetric chart** `Sym K n ≃ₜ (Fin n → K)`.
* `TauCeti.Sym.eventually_exists_ofFn_eq_coeffEquiv_symm`: its inverse read on ordered tuples,
  that nearby coefficient tuples come from ordered tuples close coordinate by coordinate; this is
  continuity of roots with multiplicity, stated for polynomials in
  `TauCeti/Analysis/Polynomial/ContinuityOfRoots/Basic.lean`.
* `TauCeti.Sym.isOpenEmbedding_coeffEquiv_comp_map`: the chart induced by an open coordinate
  embedding, whose symmetric power is an open subspace of affine space.
* `TauCeti.Sym.isOpenEmbedding_coeffEquiv_comp_ofFn_map`: the chart on a product mapped into
  pairwise disjoint open coordinate ranges, one point in each.
* `TauCeti.Sym.analyticOnNhd_coeffEquiv_map_eval_coeffEquiv_symm`: applying a univariate
  polynomial to every point induces an analytic map in coefficient coordinates, including at
  tuples where points collide.

Lane F4.1 of the analytic Heegaard Floer roadmap opens with "`Sym^g(Σ)` geometry: smooth complex
structure (elementary symmetric functions)", after Ozsváth--Szabó
([arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1): a holomorphic coordinate on the
surface identifies a neighbourhood in `Sym^g(Σ)` with an open subset of `Sym^g(ℂ)`, and the chart
below is what makes that a chart on a topological manifold; the charted structure is assembled
from it in `TauCeti/Geometry/Manifold/SymmetricPower.lean`. Away from the diagonal the continuity
proved here is upgraded to analyticity in
`TauCeti/Analysis/Polynomial/SimpleRoots/Basic.lean`, and its assembly across the blocks of an
elementary-symmetric chart, including colliding points over `ℂ`, is in
`TauCeti/Analysis/Polynomial/RootSum/Family.lean`. The complex atlas is
`TauCeti.isManifold_symChartedSpace`; the tangent-space criterion for products of locally
parametrized immersed curves is `TauCeti.isMaximalTotallyReal_range_fderiv_symChartAt_ofFn`.
For transition maps at colliding
tuples, this file also handles the case induced by a univariate polynomial; the general
holomorphic case over `ℂ` is
`TauCeti.Sym.analyticAt_coeffEquiv_map_coeffEquiv_symm_of_analyticAt` in
`TauCeti/Analysis/Polynomial/RootSum.lean`.
-/

public section

-- `Polynomial` is opened outside `namespace TauCeti` so that it names Mathlib's namespace rather
-- than `TauCeti.Polynomial`, which the import above populates.
open Filter Polynomial Topology

namespace TauCeti

namespace Polynomial

/-! ### Analyticity of the coefficients -/

section Analyticity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The image of the monic polynomial with lower coefficients `c` under a linear map depends
analytically on `c`: it is affine in `c`. -/
theorem analyticAt_linearMap_monicOfCoeff {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ} (Λ : 𝕜[X] →ₗ[𝕜] F) (c₀ : Fin n → 𝕜) :
    AnalyticAt 𝕜 (fun c => Λ (monicOfCoeff c)) c₀ := by
  first
  | have h : (fun c : Fin n → 𝕜 => Λ (monicOfCoeff c)) =
        fun c => Λ (X ^ n) + ∑ i : Fin n, c i • Λ (monomial (i : ℕ) 1) := by
      funext c
      have hp : monicOfCoeff c = X ^ n + ∑ i : Fin n, c i • monomial (i : ℕ) (1 : 𝕜) :=
        Polynomial.funext fun z => by
          simp [eval_monicOfCoeff, eval_finsetSum, smul_monomial]
      simp [hp, map_sum, map_smul]
    rw [h]
    exact analyticAt_const.add (Finset.univ.analyticAt_fun_sum fun i _ =>
      ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => 𝕜) i).analyticAt c₀).smul
        analyticAt_const)

/-- The coefficients of `∏ i ∈ s, (X - C (v i))` depend analytically on the tuple `v` of roots.

This is the elementary half of the chart, and the analytic counterpart of
`TauCeti.Polynomial.continuous_coeff_prod_X_sub_C`: each coefficient is, up to sign, an elementary
symmetric function of the roots, so the analyticity of the ring operations is all that is used. -/
theorem analyticAt_coeff_prod_X_sub_C {ι : Type*} [Fintype ι] (s : Finset ι) (k : ℕ)
    (v₀ : ι → 𝕜) : AnalyticAt 𝕜 (fun v : ι → 𝕜 => (∏ i ∈ s, (X - C (v i))).coeff k) v₀ := by
  first
  | classical
    have hproj : ∀ i : ι, AnalyticAt 𝕜 (fun v : ι → 𝕜 => v i) v₀ := fun i =>
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => 𝕜) i).analyticAt _
    induction s using Finset.induction_on generalizing k with
    | empty =>
      simp only [Finset.prod_empty]
      exact analyticAt_const
    | @insert a s ha ih =>
      cases k with
      | zero =>
        have hpt : (fun v : ι → 𝕜 => (∏ i ∈ insert a s, (X - C (v i))).coeff 0) =
            fun v => -v a * (∏ i ∈ s, (X - C (v i))).coeff 0 := by
          funext v
          rw [Finset.prod_insert ha, mul_coeff_zero]
          simp
        rw [hpt]
        exact (hproj a).neg.mul (ih 0)
      | succ k =>
        have hpt : (fun v : ι → 𝕜 => (∏ i ∈ insert a s, (X - C (v i))).coeff (k + 1)) =
            fun v => (∏ i ∈ s, (X - C (v i))).coeff k
              - v a * (∏ i ∈ s, (X - C (v i))).coeff (k + 1) := by
          funext v
          rw [Finset.prod_insert ha, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
        rw [hpt]
        exact (ih k).sub ((hproj a).mul (ih (k + 1)))

end Analyticity

end Polynomial

namespace Sym

/-! ### Analyticity of the coefficients -/

section Analyticity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsAlgClosed 𝕜] {n : ℕ}

/-- The elementary symmetric chart is analytic in an ordered presentation of the tuple: by Vieta's
formulas its coordinates are, up to sign, the elementary symmetric polynomials of the ordered
tuple. -/
theorem analyticAt_coeffEquiv_ofFn (v₀ : Fin n → 𝕜) :
    AnalyticAt 𝕜 (fun v : Fin n → 𝕜 => coeffEquiv 𝕜 n (ofFn v)) v₀ := by
  first
  | refine AnalyticAt.pi fun i => ?_
    simp only [coeffEquiv_ofFn_apply]
    exact Polynomial.analyticAt_coeff_prod_X_sub_C _ _ _

/-- **Applying a polynomial to a tuple is analytic in elementary symmetric coefficients.**
The coordinate representation is analytic everywhere, including at coefficient tuples whose
corresponding points collide. -/
theorem analyticOnNhd_coeffEquiv_map_eval_coeffEquiv_symm (q : 𝕜[X]) :
    AnalyticOnNhd 𝕜 (fun c => coeffEquiv 𝕜 n
      (Sym.map (fun z => eval z q) ((coeffEquiv 𝕜 n).symm c))) Set.univ := by
  first
  | obtain ⟨Q, hQ⟩ := exists_coeffEquiv_map_eval_coeffEquiv_symm_eq_eval
      (K := 𝕜) (n := n) q
    refine fun c _ => AnalyticAt.congr (f := fun c i => MvPolynomial.eval c (Q i))
      (AnalyticAt.pi fun i => ?_) ?_
    · have h := AnalyticOnNhd.eval_continuousLinearMap
        (ContinuousLinearMap.id 𝕜 (Fin n → 𝕜)) (Q i) c (Set.mem_univ c)
      simp only [ContinuousLinearMap.id_apply] at h
      exact h
    · filter_upwards with c using (hQ c).symm

end Analyticity

section Chart

variable {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ}

/-- The coefficient map `(Fin n → K) → (Fin n → K)`, the elementary symmetric chart read on ordered
tuples, is continuous. -/
@[continuity, fun_prop]
theorem continuous_coeffEquiv_comp_ofFn :
    Continuous fun f : Fin n → K => coeffEquiv K n (ofFn f) := by
  first
  | refine continuous_pi fun i => ?_
    simp only [coeffEquiv_ofFn_apply]
    exact Polynomial.continuous_coeff_prod_X_sub_C Finset.univ i

/-- **Cauchy's bound** on the symmetric power: the points of an unordered tuple are bounded by one
more than the sup-norm of its elementary symmetric chart, because each of them is a root of the
monic polynomial those coordinates present. -/
theorem norm_le_norm_coeffEquiv_ofFn_add_one (f : Fin n → K) :
    ‖f‖ ≤ ‖coeffEquiv K n (ofFn f)‖ + 1 := by
  first
  | have hnonneg : (0 : ℝ) ≤ ‖coeffEquiv K n (ofFn f)‖ + 1 := by positivity
    refine (pi_norm_le_iff_of_nonneg hnonneg).2 fun j => ?_
    have hmonic : (toMonic (ofFn f) : K[X]).Monic := monic_toMonic _
    have hroot : (toMonic (ofFn f) : K[X]).IsRoot (f j) :=
      mem_iff_isRoot.1 (_root_.Sym.mem_coe.2 (mem_ofFn.2 ⟨j, rfl⟩))
    have hcauchy := hroot.norm_lt_cauchyBound hmonic.ne_zero
    have hbound : cauchyBound (toMonic (ofFn f) : K[X]) ≤ ‖coeffEquiv K n (ofFn f)‖₊ + 1 := by
      have hsup : ((Finset.range n).sup fun i => ‖(toMonic (ofFn f) : K[X]).coeff i‖₊)
          ≤ ‖coeffEquiv K n (ofFn f)‖₊ := by
        refine Finset.sup_le fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hcoord := nnnorm_le_pi_nnnorm (coeffEquiv K n (ofFn f)) ⟨i, hi⟩
        rwa [coeffEquiv_apply_eq_coeff] at hcoord
      rw [cauchyBound, hmonic.leadingCoeff, nnnorm_one, div_one, natDegree_toMonic]
      exact add_le_add hsup le_rfl
    have : ‖f j‖₊ < ‖coeffEquiv K n (ofFn f)‖₊ + 1 := hcauchy.trans_le hbound
    simpa using (NNReal.coe_lt_coe.2 this).le

variable [ProperSpace K]

/-- The coefficient map is proper: bounded coefficients force bounded roots, by Cauchy's bound. -/
theorem isProperMap_coeffEquiv_comp_ofFn :
    IsProperMap fun f : Fin n → K => coeffEquiv K n (ofFn f) := by
  first
  | rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨continuous_coeffEquiv_comp_ofFn, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun f => ?_)
      (tendsto_atTop_add_const_right _ (-1) tendsto_norm_cobounded_atTop)
    have := norm_le_norm_coeffEquiv_ofFn_add_one f
    linarith

/-- The elementary symmetric chart is a closed map. -/
theorem isClosedMap_coeffEquiv : IsClosedMap (coeffEquiv K n) := by
  first
  | intro C hC
    have himage : coeffEquiv K n '' C =
        (fun f : Fin n → K => coeffEquiv K n (ofFn f)) '' (ofFn ⁻¹' C) := by
      rw [← Set.image_image (coeffEquiv K n) ofFn (ofFn ⁻¹' C),
        Set.image_preimage_eq _ ofFn_surjective]
    rw [himage]
    exact isProperMap_coeffEquiv_comp_ofFn.isClosedMap _ (hC.preimage continuous_ofFn)

variable (K n)

/-- The **elementary symmetric chart** on the `n`-th symmetric power of a proper algebraically
closed normed field is a homeomorphism onto affine `n`-space: an unordered `n`-tuple is determined,
continuously and with continuous inverse, by the lower coefficients of its monic polynomial.

Continuity of the inverse is the classical continuity of the roots of a monic polynomial in its
coefficients; it comes from `TauCeti.Sym.isProperMap_coeffEquiv_comp_ofFn`, and hence from Cauchy's
bound. -/
noncomputable def coeffHomeomorph : Sym K n ≃ₜ (Fin n → K) :=
  (coeffEquiv K n).toHomeomorphOfContinuousClosed
    (continuous_iff_comp_ofFn.2 continuous_coeffEquiv_comp_ofFn) isClosedMap_coeffEquiv

/-- The chart homeomorphism is the chart equivalence. -/
@[simp]
theorem coeffHomeomorph_apply (s : Sym K n) : coeffHomeomorph K n s = coeffEquiv K n s := by
  first
  | simp [coeffHomeomorph]

/-- The inverse chart homeomorphism is the inverse chart equivalence. -/
@[simp]
theorem coeffHomeomorph_symm_apply (f : Fin n → K) :
    ((coeffHomeomorph K n).symm f : Sym K n) = (coeffEquiv K n).symm f := by
  first
  | simp [coeffHomeomorph]

variable {K n}

/-- **Continuity of roots on ordered tuples.** Every coefficient tuple close enough to that of the
ordered tuple `a` is the coefficient tuple of an ordered tuple `b` with each `b i` close to `a i`.

This is the continuity of `(coeffHomeomorph K n).symm`, read through the open quotient map
`TauCeti.Sym.ofFn`: it matches the roots with multiplicity, not merely each root to a nearby one. -/
theorem eventually_exists_ofFn_eq_coeffEquiv_symm (a : Fin n → K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 (coeffEquiv K n (ofFn a)),
      ∃ b : Fin n → K, ofFn b = (coeffEquiv K n).symm c ∧ ∀ i, ‖a i - b i‖ < ε := by
  first
  | have hnhds : ofFn '' Metric.ball a ε ∈
        𝓝 ((coeffHomeomorph K n).symm (coeffHomeomorph K n (ofFn a))) := by
      rw [Homeomorph.symm_apply_apply]
      exact isOpenMap_ofFn.image_mem_nhds (Metric.ball_mem_nhds a hε)
    rw [← coeffHomeomorph_apply]
    filter_upwards [(coeffHomeomorph K n).symm.continuous.continuousAt.preimage_mem_nhds hnhds]
      with c ⟨b, hb, hbc⟩
    refine ⟨b, by simpa using hbc, fun i => ?_⟩
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (dist_pi_lt_iff hε).1 hb i

/-- **The elementary symmetric chart on a coordinate patch.** An open coordinate embedding into
`K` induces an open embedding of its `n`-th symmetric power into affine `n`-space, charted by the
elementary symmetric functions of its points.

This is the local model of the symmetric power of a Riemann surface at a tuple all of whose points
lie in one coordinate patch; a general tuple is split into such groups by
`TauCeti.Sym.isOpenEmbedding_sumSubtype`. -/
theorem isOpenEmbedding_coeffEquiv_comp_map {X : Type*} [TopologicalSpace X] {f : X → K}
    (hf : IsOpenEmbedding f) :
    IsOpenEmbedding fun s : Sym X n => coeffEquiv K n (Sym.map f s) := by
  first
  | have hemb := (coeffHomeomorph K n).isOpenEmbedding.comp
      (isOpenEmbedding_map (n := n) hf)
    simpa [Function.comp_def] using hemb

/-- **The elementary symmetric chart away from the diagonal.** For open coordinate embeddings with
pairwise disjoint ranges, one point in each, the elementary symmetric functions chart the tuple of
points: their product is an open subspace of affine `n`-space.

For `Sym^g` of a Riemann surface this is the chart in which the totally real torus of a Heegaard
diagram, a product of `g` curves lying in disjoint pieces, is read. -/
theorem isOpenEmbedding_coeffEquiv_comp_ofFn_map {X : Fin n → Type*}
    [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i → K)
    (hf : ∀ i, IsOpenEmbedding (f i))
    (h : Pairwise (Function.onFun Disjoint fun i => Set.range (f i))) :
    IsOpenEmbedding fun x : ∀ i, X i => coeffEquiv K n (ofFn fun i => f i (x i)) := by
  first
  | have hemb := (coeffHomeomorph K n).isOpenEmbedding.comp (isOpenEmbedding_ofFn_map f hf h)
    simpa [Function.comp_def] using hemb

end Chart

end Sym

end TauCeti
end -- closes the original EOF section from source line 80
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Polynomial/SymmetricPower.lean -/

/- BEGIN SOURCE: TauCeti/Topology/MetricSpace/SeparatedBalls.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Small closed balls around finitely many points are separated

Around finitely many points of a metric space, closed balls of a small enough common radius lie in
prescribed neighbourhoods of their centres and are pairwise far apart: the radius is less than
half the distance between any two distinct centres, so the balls are disjoint and no point of one
ball lies on the boundary sphere of another. This is the geometric input for splitting a sum over
points near the centres as a sum over the balls, as in the contour-integral computation of sums
over the roots of a polynomial.

## Main declarations

* `TauCeti.exists_pos_closedBall_subset_and_lt_dist`: a common radius that is small enough for
  every centre at once.
* `TauCeti.eq_of_dist_lt_of_dist_lt`: two such centres within the radius of a common point
  coincide.
-/

public section

open Filter Metric Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X]

/-- Around finitely many points, closed balls of a small enough common radius lie in prescribed
neighbourhoods of their centres and are pairwise far apart: twice the radius is less than the
distance between any two distinct centres. -/
theorem exists_pos_closedBall_subset_and_lt_dist {T : Finset X} {U : X → Set X}
    (hU : ∀ w ∈ T, U w ∈ 𝓝 w) :
    ∃ r > 0, (∀ w ∈ T, closedBall w r ⊆ U w) ∧ ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w' := by
  first
  | have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ T, closedBall w r ⊆ U w :=
      (eventually_all_finset T).2 fun w hw => eventually_closedBall_subset (hU w hw)
    have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w' := by
      refine (eventually_all_finset T).2 fun w _ => (eventually_all_finset T).2 fun w' _ => ?_
      by_cases hww : w = w'
      · exact Eventually.of_forall fun _ h => absurd hww h
      · exact (eventually_lt_nhds (half_pos (dist_pos.2 hww))).mono fun r hr _ => by linarith
    obtain ⟨r, ⟨h1r, h2r⟩, hr⟩ :=
      (((h1.and h2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
        (f := 𝓝[>] (0 : ℝ))
    exact ⟨r, hr, h1r, h2r⟩

/-- Two points that are either equal or more than `2 * r` apart are equal if both lie within `r`
of a common point. -/
theorem eq_of_dist_lt_of_dist_lt {Y : Type*} [PseudoMetricSpace Y] {w w' y : Y} {r : ℝ}
    (hsep : w ≠ w' → 2 * r < dist w w') (h : dist y w < r) (h' : dist y w' < r) : w = w' := by
  first
  | by_contra hne
    linarith [hsep hne, dist_triangle_left w w' y]

end TauCeti

end
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Topology/MetricSpace/SeparatedBalls.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Polynomial/ContinuityOfRoots/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Continuity of the roots of a polynomial, with multiplicities

Mathlib's `Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt` shows that each root of a monic
polynomial `f` has a root of every nearby monic polynomial `g` close to it. That does not control
multiplicities: a double root of `f` could be approximated by a single root of `g`, the second
root of `g` going elsewhere. This file proves the multiplicity-sensitive statement over a proper
algebraically closed normed field, `ℂ` being the case of interest: the roots of `g`, counted with
multiplicity, can be **matched bijectively** with those of `f` so that matched roots are close.

The input is `TauCeti.Sym.eventually_exists_ofFn_eq_coeffEquiv_symm`, the continuity of the inverse
of the elementary symmetric chart `TauCeti.Sym.coeffHomeomorph`, which comes from Cauchy's bound
`Polynomial.cauchyBound` through properness of the coefficient map. Nothing here chooses a
continuous labelling of the roots; the matching is made separately for each nearby polynomial.

## Main results

* `Polynomial.Monic.exists_prod_X_sub_C_norm_sub_lt`: **continuity of roots.** For monic `f` and
  `ε > 0` there is `δ > 0` such that every monic `g` of the same degree whose coefficients are
  `δ`-close to those of `f` below their degree admits enumerations `a`, `b` of their roots, with
  multiplicity, satisfying `‖a i - b i‖ < ε`.
* `Polynomial.Monic.exists_prod_X_sub_C_norm_sub_lt_iff`: for split monic `f` and `g` over a
  seminormed domain, when the `ε`-discs around the distinct roots of `f` are disjoint, a matching
  exists exactly when every disc contains as many roots of `g` as the multiplicity of its centre,
  and no root of `g` lies outside the discs.
* `Polynomial.Monic.exists_countP_roots_mem_ball_eq_rootMultiplicity`: the resulting disc form of
  continuity of roots.
* `Polynomial.Monic.exists_rel_roots_norm_sub_lt`: the multiset form of continuity of roots, the
  root multisets of `f` and `g` being related by `Multiset.Rel` for `‖z - w‖ < ε`.
* `Polynomial.rel_roots_iff_countP_roots_mem_ball`: when the `ε`-discs around the distinct roots of
  `f` are disjoint, the multiset form and the disc form are equivalent.
* `Polynomial.eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt`: the matching for a family of
  polynomials of fixed degree with continuous coefficients, normalized by its nonvanishing leading
  coefficient.
* `Polynomial.eventually_rel_roots_norm_sub_lt`: the multiset form of the same matching.
* `Polynomial.eventually_exists_bijOn_roots_toFinset`: if moreover no nearby member of the family
  has more distinct roots than the central one, the distinct roots of nearby members correspond
  bijectively to those of the central one, with matched roots close and of equal multiplicity.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, §5.1 (continuity of the roots of a polynomial with respect to its coefficients).
-/

public section

open Filter Metric Topology TauCeti

namespace Polynomial

section Chart

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- A monic polynomial of degree `n` is the product of the linear factors of the ordered tuple
presenting its roots in the elementary symmetric chart. -/
private theorem prod_X_sub_C_eq_of_ofFn_eq {n : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) {a : Fin n → K}
    (ha : Sym.ofFn a = (Sym.coeffEquiv K n).symm fun i => p.coeff i) :
    ∏ i, (X - C (a i)) = p := by
  first
  | rw [← Sym.toMonic_ofFn, ha, Sym.toMonic_coeffEquiv_symm,
      TauCeti.Polynomial.monicOfCoeff_coeff hp hdeg]

/-- A polynomial of degree `d` is its leading coefficient times the product of the linear factors of
the ordered tuple presenting, in the elementary symmetric chart, its normalized lower
coefficients. -/
private theorem C_mul_prod_X_sub_C_eq_of_ofFn_eq {d : ℕ} {p : K[X]} (hp : p.degree = d)
    {a : Fin d → K}
    (ha : Sym.ofFn a = (Sym.coeffEquiv K d).symm fun i => (p.coeff d)⁻¹ * p.coeff i) :
    C p.leadingCoeff * ∏ i, (X - C (a i)) = p := by
  first
  | have hnat : p.natDegree = d := natDegree_eq_of_degree_eq_some hp
    have hlead : p.coeff d = p.leadingCoeff := by rw [leadingCoeff, hnat]
    have hlc : p.leadingCoeff ≠ 0 := hlead ▸ coeff_ne_zero_of_eq_degree hp
    have hmonic : (C p.leadingCoeff⁻¹ * p).Monic :=
      monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
    have hdeg' : (C p.leadingCoeff⁻¹ * p).natDegree = d := by
      rw [natDegree_C_mul (inv_ne_zero hlc), hnat]
    rw [prod_X_sub_C_eq_of_ofFn_eq hmonic hdeg' (by simpa only [coeff_C_mul, hlead] using ha),
      ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]

end Chart

section Matching

variable {K : Type*} [SeminormedCommRing K] [IsDomain K]

open scoped Classical in
/-- **The multiset and disc forms of a matching agree.** Suppose the `ε`-discs around the distinct
roots of `f` are pairwise disjoint. Then the root multisets of `f` and `g` are related by
`Multiset.Rel` for the relation `‖z - w‖ < ε` exactly when each disc around a root `z` of `f`
contains `rootMultiplicity z f` roots of `g`, counted with multiplicity, and every root of `g` lies
in one of these discs. -/
theorem rel_roots_iff_countP_roots_mem_ball {f g : K[X]} {ε : ℝ}
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε ≤ ‖z - w‖) :
    f.roots.Rel (fun z w => ‖z - w‖ < ε) g.roots ↔
      (∀ z ∈ f.roots, g.roots.countP (· ∈ ball z ε) = f.rootMultiplicity z) ∧
        ∀ w ∈ g.roots, ∃ z ∈ f.roots, ‖w - z‖ < ε := by
  first
    -- a point of `K` is within `ε` of at most one root of `f`
  | have huniq : ∀ w ∈ g.roots, ∀ z ∈ f.roots, ∀ z' ∈ f.roots, ‖z - w‖ < ε → ‖z' - w‖ < ε →
        z = z' := by
      intro w _ z hz z' hz' h h'
      by_contra hne
      have := hsep z hz z' hz' hne
      have := norm_sub_le_norm_sub_add_norm_sub z w z'
      have := norm_sub_rev z' w
      linarith
    rw [Multiset.rel_iff_forall_countP_eq_count huniq]
    simp only [mem_ball, dist_eq_norm, norm_sub_rev _ (_ : K), count_roots]

open scoped Classical in
/-- **Matching roots versus counting them in discs.** Let `f` and `g` be split monic polynomials,
and suppose the `ε`-discs around the distinct roots of `f` are pairwise disjoint. Then the roots of
`f` and `g`, with multiplicity, can be enumerated so that matched roots are at distance less than
`ε` exactly when each disc around a root `z` of `f` contains `rootMultiplicity z f` roots of `g`,
counted with multiplicity, and every root of `g` lies in one of these discs. -/
theorem Monic.exists_prod_X_sub_C_norm_sub_lt_iff {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hfs : f.Splits) (hgs : g.Splits) {ε : ℝ}
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε ≤ ‖z - w‖) :
    (∃ a b : Fin f.natDegree → K,
        f = ∏ i, (X - C (a i)) ∧ g = ∏ i, (X - C (b i)) ∧ ∀ i, ‖a i - b i‖ < ε) ↔
      (∀ z ∈ f.roots, g.roots.countP (· ∈ ball z ε) = f.rootMultiplicity z) ∧
        ∀ w ∈ g.roots, ∃ z ∈ f.roots, ‖w - z‖ < ε := by
  first
  | exact (hf.rel_roots_iff_exists_prod_X_sub_C hg hfs hgs).symm.trans
      (rel_roots_iff_countP_roots_mem_ball hsep)

/-- **Distinct roots under a matching of roots.** Let `a` and `b` enumerate the roots of `f` and
`g` with multiplicity, with `‖a i - b i‖ < ρ`, where the distinct roots of `f` are more than `2 * ρ`
apart. If `g` has at most as many distinct roots as `f`, then `a i ↦ b i` is a well-defined
bijection between the distinct roots, and it preserves multiplicities. -/
private theorem exists_bijOn_roots_toFinset_of_norm_sub_lt [DecidableEq K] {f g : K[X]} {d : ℕ}
    {a b : Fin d → K} {ρ : ℝ} (hf : f.roots = Finset.univ.val.map a)
    (hg : g.roots = Finset.univ.val.map b) (hab : ∀ i, ‖a i - b i‖ < ρ)
    (hsep : ∀ z ∈ f.roots.toFinset, ∀ w ∈ f.roots.toFinset, z ≠ w → 2 * ρ < dist z w)
    (hcard : g.roots.toFinset.card ≤ f.roots.toFinset.card) :
    ∃ e : K → K, Set.BijOn e f.roots.toFinset g.roots.toFinset ∧
      ∀ z ∈ f.roots, ‖e z - z‖ < ρ ∧ g.rootMultiplicity (e z) = f.rootMultiplicity z := by
  first
  | have hmem : ∀ i, a i ∈ f.roots.toFinset := fun i => by simp [hf]
    -- matched roots of `g` agree only if their partners agree, by disjointness of the discs
    have hba : Function.FactorsThrough a b := by
      intro i j h
      apply eq_of_dist_lt_of_dist_lt (hsep (a i) (hmem i) (a j) (hmem j))
      · rw [dist_eq_norm, norm_sub_rev]
        exact hab i
      · rw [dist_eq_norm, h, norm_sub_rev]
        exact hab j
    -- conversely, `a = ψ ∘ b` and counting values shows that `ψ` is injective on the values of `b`
    have hab' : Function.FactorsThrough b a := by
      have hψ : ∀ k, Function.extend b a id (b k) = a k := fun k => hba.extend_apply id k
      have hinj : Set.InjOn (Function.extend b a id) (Finset.univ.image b) := by
        refine Finset.card_image_iff.1 (le_antisymm Finset.card_image_le ?_)
        rw [Finset.image_image, hba.extend_comp]
        simpa only [hf, hg, Multiset.toFinset_map, Finset.val_toFinset] using hcard
      intro i j h
      exact hinj (by simp) (by simp) (by rw [hψ, hψ, h])
    have he : ∀ i, Function.extend a b id (a i) = b i := hab'.extend_apply id
    have hcount : ∀ i, g.rootMultiplicity (b i) = f.rootMultiplicity (a i) := fun i => by
      rw [← count_roots, ← count_roots, hf, hg, Multiset.count_map, Multiset.count_map]
      exact congrArg Multiset.card (Multiset.filter_congr fun j _ =>
        ⟨fun h => (hba h.symm).symm, fun h => (hab' h.symm).symm⟩)
    simp only [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn, Set.subset_def, Finset.mem_coe,
      Multiset.mem_toFinset, hf, hg, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      Set.mem_image, forall_exists_index, forall_apply_eq_imp_iff]
    refine ⟨Function.extend a b id, ⟨fun i => ⟨i, (he i).symm⟩, fun i j h => ?_,
      fun i => ⟨a i, ⟨i, rfl⟩, he i⟩⟩, fun i => ⟨?_, ?_⟩⟩
    · rw [he, he] at h
      exact hba h
    · rw [he, norm_sub_rev]
      exact hab i
    · rw [he]
      exact hcount i

end Matching

section Continuity

variable {K : Type*} [NormedField K] [IsAlgClosed K] [ProperSpace K]

/-- **Continuity of roots, with multiplicities.** For a monic polynomial `f` and `ε > 0`, every
monic polynomial `g` of the same degree with lower coefficients close enough to those of `f` has
its roots matched bijectively with those of `f`, counted with multiplicity: there are enumerations
`a` and `b` of their roots with `‖a i - b i‖ < ε` for every `i`. This includes degree zero. -/
theorem Monic.exists_prod_X_sub_C_norm_sub_lt {f : K[X]} (hf : f.Monic) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], g.Monic → g.natDegree = f.natDegree →
      (∀ i < f.natDegree, ‖g.coeff i - f.coeff i‖ < δ) →
      ∃ a b : Fin f.natDegree → K,
        f = ∏ i, (X - C (a i)) ∧ g = ∏ i, (X - C (b i)) ∧ ∀ i, ‖a i - b i‖ < ε := by
  first
  | obtain ⟨a, ha⟩ := Sym.ofFn_surjective ((Sym.coeffEquiv K f.natDegree).symm fun i => f.coeff i)
    have hc : Sym.coeffEquiv K _ (Sym.ofFn a) = fun i : Fin f.natDegree => f.coeff i := by
      rw [ha, Equiv.apply_symm_apply]
    have hev := Sym.eventually_exists_ofFn_eq_coeffEquiv_symm a hε
    rw [hc] at hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun g hg hdeg hcoeff => ?_⟩
    obtain ⟨b, hb, hab⟩ := hball (y := fun i : Fin f.natDegree => g.coeff i) <|
      (dist_pi_lt_iff hδ).2 fun i => by simpa [dist_eq_norm] using hcoeff i i.is_lt
    exact ⟨a, b, (prod_X_sub_C_eq_of_ofFn_eq hf rfl ha).symm,
      (prod_X_sub_C_eq_of_ofFn_eq hg hdeg hb).symm, hab⟩

open scoped Classical in
/-- **Continuity of roots in discs.** If the `ε`-discs around the distinct roots of a monic
polynomial `f` are pairwise disjoint, then every monic polynomial `g` of the same degree with
lower coefficients close enough to those of `f` has, counted with multiplicity, exactly
`rootMultiplicity z f` roots in the disc around each root `z` of `f`, and no roots outside these
discs. -/
theorem Monic.exists_countP_roots_mem_ball_eq_rootMultiplicity {f : K[X]} (hf : f.Monic) {ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ε ≤ ‖z - w‖) :
    ∃ δ > 0, ∀ g : K[X], g.Monic → g.natDegree = f.natDegree →
      (∀ i < f.natDegree, ‖g.coeff i - f.coeff i‖ < δ) →
      (∀ z ∈ f.roots, g.roots.countP (· ∈ ball z ε) = f.rootMultiplicity z) ∧
        ∀ w ∈ g.roots, ∃ z ∈ f.roots, ‖w - z‖ < ε := by
  first
  | obtain ⟨δ, hδ, h⟩ := hf.exists_prod_X_sub_C_norm_sub_lt hε
    exact ⟨δ, hδ, fun g hg hdeg hcoeff =>
      (hf.exists_prod_X_sub_C_norm_sub_lt_iff hg (IsAlgClosed.splits f) (IsAlgClosed.splits g)
        hsep).1 (h g hg hdeg hcoeff)⟩

/-- **Continuity of roots as multisets.** For a monic polynomial `f` and `ε > 0`, every monic
polynomial `g` of the same degree with lower coefficients close enough to those of `f` has its root
multiset related to that of `f` by `Multiset.Rel` for the relation `‖z - w‖ < ε`: the roots, with
multiplicity, pair off one-to-one with paired roots at distance less than `ε`. -/
theorem Monic.exists_rel_roots_norm_sub_lt {f : K[X]} (hf : f.Monic) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], g.Monic → g.natDegree = f.natDegree →
      (∀ i < f.natDegree, ‖g.coeff i - f.coeff i‖ < δ) →
      f.roots.Rel (fun z w => ‖z - w‖ < ε) g.roots := by
  first
  | obtain ⟨δ, hδ, h⟩ := hf.exists_prod_X_sub_C_norm_sub_lt hε
    exact ⟨δ, hδ, fun g hg hdeg hcoeff =>
      (hf.rel_roots_iff_exists_prod_X_sub_C hg (IsAlgClosed.splits f) (IsAlgClosed.splits g)).2
        (h g hg hdeg hcoeff)⟩

/-- **Continuity of roots in a family.** Let `F x` be polynomials of degree `d`, near `x₀`, whose
coefficients of index at most `d` are continuous at `x₀`. Then for `x` near `x₀` the roots of
`F x` are matched bijectively, with multiplicity, with those of `F x₀`: there are enumerations `a`
and `b` of the roots of `F x₀` and `F x` with `‖a i - b i‖ < ε` for every `i`. -/
theorem eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt {B : Type*} [TopologicalSpace B]
    {F : B → K[X]} {x₀ : B} {d : ℕ} (hF : ∀ i ≤ d, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).degree = d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ a b : Fin d → K,
      F x₀ = C (F x₀).leadingCoeff * ∏ i, (X - C (a i)) ∧
        F x = C (F x).leadingCoeff * ∏ i, (X - C (b i)) ∧ ∀ i, ‖a i - b i‖ < ε := by
  first
  | have hdeg₀ : (F x₀).degree = d := hdeg.self_of_nhds
    have hlc : (F x₀).coeff d ≠ 0 := coeff_ne_zero_of_eq_degree hdeg₀
    -- the normalized lower coefficients depend continuously on `x` at `x₀`
    set v : B → Fin d → K := fun x i => ((F x).coeff d)⁻¹ * (F x).coeff i
    have hv : ContinuousAt v x₀ :=
      continuousAt_pi.2 fun i => ((hF d le_rfl).inv₀ hlc).mul (hF i i.is_lt.le)
    obtain ⟨a, ha⟩ := Sym.ofFn_surjective ((Sym.coeffEquiv K d).symm (v x₀))
    have hc : Sym.coeffEquiv K d (Sym.ofFn a) = v x₀ := by rw [ha, Equiv.apply_symm_apply]
    have hev := Sym.eventually_exists_ofFn_eq_coeffEquiv_symm a hε
    rw [hc] at hev
    filter_upwards [hv.eventually hev, hdeg] with x ⟨b, hb, hab⟩ hx
    exact ⟨a, b, (C_mul_prod_X_sub_C_eq_of_ofFn_eq hdeg₀ ha).symm,
      (C_mul_prod_X_sub_C_eq_of_ofFn_eq hx hb).symm, hab⟩

/-- **Continuity of roots in a family, as multisets.** Let `F x` be polynomials of degree `d`, near
`x₀`, whose coefficients of index at most `d` are continuous at `x₀`. Then for `x` near `x₀` the
root multisets of `F x₀` and `F x` are related by `Multiset.Rel` for the relation
`‖z - w‖ < ε`. -/
theorem eventually_rel_roots_norm_sub_lt {B : Type*} [TopologicalSpace B]
    {F : B → K[X]} {x₀ : B} {d : ℕ} (hF : ∀ i ≤ d, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).degree = d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, (F x₀).roots.Rel (fun z w => ‖z - w‖ < ε) (F x).roots := by
  first
  | filter_upwards [eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt hF hdeg hε, hdeg]
      with x ⟨a, b, hfa, hgb, hab⟩ hx
    exact Multiset.rel_iff_exists_fin.2 ⟨d, a, b,
      roots_eq_map_of_eq_C_mul_prod_X_sub_C (ne_zero_of_coe_le_degree hdeg.self_of_nhds.ge) hfa,
      roots_eq_map_of_eq_C_mul_prod_X_sub_C (ne_zero_of_coe_le_degree hx.ge) hgb, hab⟩

open scoped Classical in
/-- **Distinct roots in a family.** Let `F x` be polynomials of degree `d`, near `x₀`, whose
coefficients of index at most `d` are continuous at `x₀`, and suppose that near `x₀` the polynomial
`F x` has at most as many distinct roots as `F x₀`. Then for `x` near `x₀` there is a bijection `e`
from the distinct roots of `F x₀` onto those of `F x` that moves each root by less than `ε` and
preserves its multiplicity. -/
theorem eventually_exists_bijOn_roots_toFinset {B : Type*} [TopologicalSpace B]
    {F : B → K[X]} {x₀ : B} {d : ℕ} (hF : ∀ i ≤ d, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).degree = d)
    (hcard : ∀ᶠ x in 𝓝 x₀, (F x).roots.toFinset.card ≤ (F x₀).roots.toFinset.card) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ e : K → K,
      Set.BijOn e (F x₀).roots.toFinset (F x).roots.toFinset ∧
        ∀ z ∈ (F x₀).roots,
          ‖e z - z‖ < ε ∧ (F x).rootMultiplicity (e z) = (F x₀).rootMultiplicity z := by
  first
    -- shrink `ε` so that the discs around the distinct roots of `F x₀` are pairwise disjoint
  | obtain ⟨r, hr, -, hsep⟩ := exists_pos_closedBall_subset_and_lt_dist
      (T := (F x₀).roots.toFinset) (U := fun _ => Set.univ) fun _ _ => univ_mem
    filter_upwards [eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt hF hdeg (lt_min hε hr), hdeg,
      hcard] with x ⟨a, b, hfa, hgb, hab⟩ hx hxcard
    obtain ⟨e, he, hed⟩ := exists_bijOn_roots_toFinset_of_norm_sub_lt
      (roots_eq_map_of_eq_C_mul_prod_X_sub_C (ne_zero_of_coe_le_degree hdeg.self_of_nhds.ge) hfa)
      (roots_eq_map_of_eq_C_mul_prod_X_sub_C (ne_zero_of_coe_le_degree hx.ge) hgb) hab
      (fun z hz w hw hzw => by linarith [hsep z hz w hw hzw, min_le_right ε r]) hxcard
    exact ⟨e, he, fun z hz => ⟨(hed z hz).1.trans_le (min_le_left ε r), (hed z hz).2⟩⟩

end Continuity

end Polynomial
end -- closes the original EOF section from source line 58
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Polynomial/ContinuityOfRoots/Basic.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Polynomial/GCD.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Continuous monic gcds of polynomial families

The monic gcd of two polynomial families has continuous coefficients wherever the degrees of
both inputs and of their gcd are locally constant. At a strict gcd index it is the subresultant
polynomial divided by its nonzero principal coefficient. At a terminal index it is the monic
normalization of the input of smaller degree. The terminal cases include nonzero constants and
one input dividing the other.

Consequently, every common root at a parameter is approximated by common roots at nearby
parameters. This supplies the common-root persistence needed to make individual root matchings
agree for several polynomials; fixed input degrees alone do not ensure persistence.

The number of distinct roots in an algebraically closed characteristic-zero extension is locally
constant whenever the polynomial degree and the degree of its gcd with its derivative are locally
constant. This counting result needs no topology on the coefficient or extension fields.

## References

S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
Chapters 4 and 5 (subresultant gcd recovery and continuity of roots).
-/

public section

open Polynomial Filter Topology

namespace TauCeti

variable {B R : Type*} [TopologicalSpace B]

section Subresultant

variable [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {F G : B → R[X]} {x₀ : B} {m n : ℕ}

/-- A fixed-bound subresultant coefficient minor depends continuously on the input coefficients.
Only coefficients up to the respective formal bounds need be continuous. -/
@[fun_prop]
theorem continuousAt_subresultantCoeff
    (hF : ∀ i ≤ m, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hG : ∀ i ≤ n, ContinuousAt (fun x => (G x).coeff i) x₀) (j k : ℕ) :
    ContinuousAt (fun x => subresultantCoeff (F x) (G x) m n j k) x₀ := by
  first
  | simp only [subresultantCoeff_def]
    apply continuous_id.matrix_det.continuousAt.comp
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro l
    induction l using Fin.addCases with
    | left l =>
        simp only [Matrix.of_apply, Fin.addCases_left]
        split_ifs <;> first | exact hG _ (by omega) | exact continuousAt_const
    | right l =>
        simp only [Matrix.of_apply, Fin.addCases_right]
        split_ifs <;> first | exact hF _ (by omega) | exact continuousAt_const

/-- Every coefficient of a fixed-bound subresultant polynomial is continuous in the input
coefficients, including outside the strict-index range where the polynomial is zero. -/
@[fun_prop]
theorem continuousAt_coeff_subresultant
    (hF : ∀ i ≤ m, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hG : ∀ i ≤ n, ContinuousAt (fun x => (G x).coeff i) x₀) (j k : ℕ) :
    ContinuousAt (fun x => (subresultant (F x) (G x) m n j).coeff k) x₀ := by
  first
  | simp only [coeff_subresultant]
    split_ifs
    · exact continuousAt_subresultantCoeff hF hG j k
    · exact continuousAt_const

/-- The resultant of `monicOfCoeff a` and its derivative, taken with the formal degrees `n` and
`n - 1`, is a continuous function of the coefficient tuple `a`. It is the subresultant coefficient
of index `0 0`, a determinant of the Sylvester matrix. -/
theorem Polynomial.continuous_resultant_derivative_monicOfCoeff :
    Continuous fun a : Fin n → R ↦
      resultant (Polynomial.monicOfCoeff a) (derivative (Polynomial.monicOfCoeff a)) n (n - 1) :=
  continuous_iff_continuousAt.2 fun a ↦ by
    simpa only [subresultantCoeff_self, psc_zero] using continuousAt_subresultantCoeff
      (fun i _ ↦ (Polynomial.continuous_coeff_monicOfCoeff i).continuousAt)
      (fun i _ ↦ by
        simp only [coeff_derivative]
        exact ((Polynomial.continuous_coeff_monicOfCoeff (i + 1)).mul
          continuous_const).continuousAt)
      (x₀ := a) (m := n) (n := n - 1) 0 0

end Subresultant

section Field

variable [Field R] [DecidableEq R] [TopologicalSpace R] [IsTopologicalDivisionRing R]
  {F G : B → R[X]} {x₀ : B} {m n j : ℕ}

/-- Monic normalization has continuous coefficients on a family of fixed finite degree. -/
@[fun_prop]
theorem continuousAt_coeff_normalize
    (hF : ∀ i ≤ m, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).degree = m) (k : ℕ) :
    ContinuousAt (fun x => (normalize (F x)).coeff k) x₀ := by
  first
  | have hcoeff : ContinuousAt (fun x => (F x).coeff k) x₀ := by
      by_cases hk : k ≤ m
      · exact hF k hk
      · have hzero : ContinuousAt (fun _ : B => (0 : R)) x₀ := continuousAt_const
        apply hzero.congr
        filter_upwards [hdeg] with x hx
        exact (coeff_eq_zero_of_natDegree_lt (by
          rw [natDegree_eq_of_degree_eq_some hx]
          omega)).symm
    apply (((hF m le_rfl).inv₀ (coeff_ne_zero_of_eq_degree hdeg.self_of_nhds)).mul hcoeff).congr
    filter_upwards [hdeg] with x hx
    have hp : F x ≠ 0 := by
      intro h
      simp [h] at hx
    simp only [Pi.mul_apply, Pi.inv_apply, normalize_apply, coe_normUnit_of_ne_zero hp,
      coeff_mul_C]
    rw [leadingCoeff, natDegree_eq_of_degree_eq_some hx, mul_comm]

/-- The monic gcd has continuous coefficients when both input degrees and the gcd degree are
locally constant. The gcd may have the full degree of either input; neither input need be monic
or squarefree. Finite input degrees exclude zero polynomials. -/
@[fun_prop]
theorem continuousAt_coeff_normalize_gcd
    (hF : ∀ i ≤ m, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hG : ∀ i ≤ n, ContinuousAt (fun x => (G x).coeff i) x₀)
    (hdegF : ∀ᶠ x in 𝓝 x₀, (F x).degree = m)
    (hdegG : ∀ᶠ x in 𝓝 x₀, (G x).degree = n)
    (hgcd : ∀ᶠ x in 𝓝 x₀, (EuclideanDomain.gcd (F x) (G x)).natDegree = j) (k : ℕ) :
    ContinuousAt (fun x => (normalize (EuclideanDomain.gcd (F x) (G x))).coeff k) x₀ := by
  first
  | have hf₀ : F x₀ ≠ 0 := by
      intro h
      simpa [h] using hdegF.self_of_nhds
    have hg₀ : G x₀ ≠ 0 := by
      intro h
      simpa [h] using hdegG.self_of_nhds
    have hmn : j ≤ min m n := by
      have h₁ := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left (F x₀) (G x₀)) hf₀
      have h₂ := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right (F x₀) (G x₀)) hg₀
      rw [hgcd.self_of_nhds, natDegree_eq_of_degree_eq_some hdegF.self_of_nhds] at h₁
      rw [hgcd.self_of_nhds, natDegree_eq_of_degree_eq_some hdegG.self_of_nhds] at h₂
      exact le_min h₁ h₂
    -- At a strict index the nonzero principal coefficient normalizes the subresultant.
    by_cases hj : j < min m n
    · have hc : psc (F x₀) (G x₀) m n j ≠ 0 := by
        rw [← hgcd.self_of_nhds]
        exact psc_natDegree_gcd_ne_zero hf₀
          (natDegree_eq_of_degree_eq_some hdegF.self_of_nhds)
          (natDegree_eq_of_degree_eq_some hdegG.self_of_nhds).le
      have hcont : ContinuousAt (fun x => psc (F x) (G x) m n j) x₀ := by
        simpa only [subresultantCoeff_self] using continuousAt_subresultantCoeff hF hG j j
      apply ((hcont.inv₀ hc).mul (continuousAt_coeff_subresultant hF hG j k)).congr
      filter_upwards [hdegF, hdegG, hgcd] with x hf hg hx
      have hm := natDegree_eq_of_degree_eq_some hf
      have hn := natDegree_eq_of_degree_eq_some hg
      have hs := subresultant_natDegree_gcd hm.le hn.le (by rwa [hx])
      rw [hx] at hs
      have hc' : psc (F x) (G x) m n j ≠ 0 := by
        rw [← hx]
        apply psc_natDegree_gcd_ne_zero _ hm hn.le
        intro h
        simp [h] at hf
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [hs, coeff_C_mul, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]
    -- At the terminal index the gcd is associated to an input of that degree.
    · have heq : j = m ∨ j = n := by omega
      rcases heq with rfl | rfl
      · apply (continuousAt_coeff_normalize hF hdegF k).congr
        filter_upwards [hdegF, hgcd] with x hf hx
        have ha := associated_of_dvd_of_natDegree_le
          (EuclideanDomain.gcd_dvd_left (F x) (G x))
          (degree_ne_bot.mp (by rw [hf]; exact WithBot.coe_ne_bot))
          (by rw [natDegree_eq_of_degree_eq_some hf, hx])
        rw [normalize_eq_normalize_iff_associated.mpr ha]
      · apply (continuousAt_coeff_normalize hG hdegG k).congr
        filter_upwards [hdegG, hgcd] with x hg hx
        have ha := associated_of_dvd_of_natDegree_le
          (EuclideanDomain.gcd_dvd_right (F x) (G x))
          (degree_ne_bot.mp (by rw [hg]; exact WithBot.coe_ne_bot))
          (by rw [natDegree_eq_of_degree_eq_some hg, hx])
        rw [normalize_eq_normalize_iff_associated.mpr ha]

end Field

section CommonRoots

variable [NormedField R] [DecidableEq R] [IsAlgClosed R] [ProperSpace R]
  {F G : B → R[X]} {x₀ : B} {m n j : ℕ}

/-- Common roots persist under continuous variation with locally constant input and gcd degrees:
every central common root has a common root arbitrarily close in every sufficiently nearby
fiber. This does not assume constancy of the number of distinct roots of either input. -/
theorem eventually_exists_common_root_norm_sub_lt
    (hF : ∀ i ≤ m, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hG : ∀ i ≤ n, ContinuousAt (fun x => (G x).coeff i) x₀)
    (hdegF : ∀ᶠ x in 𝓝 x₀, (F x).degree = m)
    (hdegG : ∀ᶠ x in 𝓝 x₀, (G x).degree = n)
    (hgcd : ∀ᶠ x in 𝓝 x₀, (EuclideanDomain.gcd (F x) (G x)).natDegree = j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ z, (F x₀).IsRoot z → (G x₀).IsRoot z →
      ∃ w, (F x).IsRoot w ∧ (G x).IsRoot w ∧ ‖w - z‖ < ε := by
  first
  | let H := fun x => normalize (EuclideanDomain.gcd (F x) (G x))
    have hne : ∀ᶠ x in 𝓝 x₀, EuclideanDomain.gcd (F x) (G x) ≠ 0 := by
      filter_upwards [hdegF] with x hx
      intro h
      have := (EuclideanDomain.gcd_eq_zero_iff.mp h).1
      simp [this] at hx
    have hmonic : ∀ᶠ x in 𝓝 x₀, (H x).Monic := hne.mono fun x hx => monic_normalize hx
    have hHdeg : ∀ᶠ x in 𝓝 x₀, (H x).degree = j := by
      filter_upwards [hne, hgcd] with x hx hj
      rw [degree_normalize, degree_eq_natDegree hx, hj]
    have hH : ∀ i ≤ j, ContinuousAt (fun x => (H x).coeff i) x₀ := fun i _ =>
      continuousAt_coeff_normalize_gcd hF hG hdegF hdegG hgcd i
    filter_upwards [eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt hH hHdeg hε,
      hmonic, hne] with x ⟨a, b, ha, hb, hab⟩ hm hx z hzF hzG
    have hroot : (H x₀).IsRoot z := by
      rw [← mem_roots (monic_normalize hne.self_of_nhds).ne_zero, roots_normalize,
        mem_roots hne.self_of_nhds, isRoot_gcd_iff_isRoot_left_right]
      exact ⟨hzF, hzG⟩
    have ha' : H x₀ = ∏ i, (X - C (a i)) := by
      simpa only [hmonic.self_of_nhds.leadingCoeff, C_1, one_mul] using ha
    have hb' : H x = ∏ i, (X - C (b i)) := by
      simpa only [hm.leadingCoeff, C_1, one_mul] using hb
    obtain ⟨i, hi⟩ : ∃ i, z = a i := by
      simpa only [IsRoot.def, ha', eval_prod, eval_sub, eval_X, eval_C,
        Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero] using hroot
    have hw : (H x).IsRoot (b i) := by
      simp only [IsRoot.def, hb', eval_prod, eval_sub, eval_X, eval_C,
        Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
      exact ⟨i, rfl⟩
    have hcommon : (F x).IsRoot (b i) ∧ (G x).IsRoot (b i) := by
      rw [← isRoot_gcd_iff_isRoot_left_right, ← mem_roots hx, ← roots_normalize,
        mem_roots hm.ne_zero]
      exact hw
    exact ⟨b i, hcommon.1, hcommon.2, by rw [hi, norm_sub_rev]; exact hab i⟩

end CommonRoots

end TauCeti

namespace Polynomial

/-- **Distinct roots from derivative gcd data.** Let `f x` be polynomials over a field `k`,
with roots counted in an algebraically closed characteristic-zero extension `K`. If their degree
is fixed near `x₀` and the degree of their gcd with their derivative is locally constant, then
the number of distinct roots in `K` is locally constant. -/
theorem eventually_card_aroots_toFinset_eq_of_natDegree_gcd_derivative {B k K : Type*}
    [TopologicalSpace B] [Field k] [DecidableEq k] [Field K] [DecidableEq K]
    [Algebra k K] [IsAlgClosed K] [CharZero K] {x₀ : B} {f : B → k[X]} {n : ℕ}
    (hdeg : ∀ᶠ x in 𝓝 x₀, (f x).degree = n)
    (hgcd : ∀ᶠ x in 𝓝 x₀, (EuclideanDomain.gcd (f x) (f x).derivative).natDegree =
      (EuclideanDomain.gcd (f x₀) (f x₀).derivative).natDegree) :
    ∀ᶠ x in 𝓝 x₀, ((f x).aroots K).toFinset.card = ((f x₀).aroots K).toFinset.card := by
  first
  | have hne {x : B} (hx : (f x).degree = n) : f x ≠ 0 := by
      rintro h
      simp [h] at hx
    have hx₀ := hdeg.self_of_nhds
    filter_upwards [hdeg, hgcd] with x hx hxg
    rw [← natDegree_sub_natDegree_gcd_derivative_eq_card_aroots_toFinset (K := K) (hne hx),
      ← natDegree_sub_natDegree_gcd_derivative_eq_card_aroots_toFinset (K := K) (hne hx₀), hxg,
      natDegree_eq_of_degree_eq_some hx, natDegree_eq_of_degree_eq_some hx₀]

end Polynomial
end -- closes the original EOF section from source line 37
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Polynomial/GCD.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Polynomial/CommonRoots.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Common root matching for finite families of polynomials

Let `F k x`, for `k` in a finite index type, be polynomials over a proper algebraically closed
normed field whose coefficients depend continuously on a parameter `x`, each of fixed degree.
For a single member, `Polynomial.eventually_exists_bijOn_roots_toFinset` matches the distinct roots
of `F k x` with those of `F k x₀`, preserving multiplicities, as long as the number of distinct
roots does not increase near `x₀`. Separate matchings need not be compatible: two members sharing
a root at `x₀` could have nearby roots that drift apart.

This file shows that if, in addition, the degree of the gcd of every pair of members is locally
constant, then one bijection between the union of the distinct roots of the members at `x₀` and
at `x` works for all members simultaneously. It moves each root by less than a prescribed `ε` and
preserves its multiplicity in every member; in particular it preserves membership in every root
set. Consequently the total number of distinct roots of the family is locally constant.

Only pairwise gcd data are needed. The persistence of a common root of two members comes from
`TauCeti.eventually_exists_common_root_norm_sub_lt`; the individual matchings then force every
nearby common root to be the partner of the central root in both members.

## Main results

* `Polynomial.eventually_exists_bijOn_biUnion_roots_toFinset`: the family matching lemma.
* `Polynomial.eventually_card_biUnion_roots_toFinset_eq`: local constancy of the number of
  distinct roots of the family.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, §5.1 (continuity of roots and delineability).
-/

public section

open Filter Metric Topology TauCeti

namespace Polynomial

variable {K : Type*} [NormedField K] [IsAlgClosed K] [ProperSpace K] {B : Type*}
  [TopologicalSpace B] {ι : Type*} [Fintype ι] {F : ι → B → K[X]} {x₀ : B} {d : ι → ℕ}

open scoped Classical in
/-- **Family matching lemma.** Let `F k x` be polynomials of degree `d k` near `x₀`, for `k` in a
finite index type, whose coefficients of index at most `d k` are continuous at `x₀`. Suppose that
near `x₀` no member has more distinct roots than at `x₀`, and that the degree of the gcd of every
pair of distinct members is the same as at `x₀`. Then for `x` near `x₀` there is a single
bijection `e` from the distinct roots of all the `F k x₀` onto those of all the `F k x` that moves
each root by less than `ε` and preserves its multiplicity in every member. -/
theorem eventually_exists_bijOn_biUnion_roots_toFinset
    (hF : ∀ k, ∀ i ≤ d k, ContinuousAt (fun x => (F k x).coeff i) x₀)
    (hdeg : ∀ k, ∀ᶠ x in 𝓝 x₀, (F k x).degree = d k)
    (hcard : ∀ k, ∀ᶠ x in 𝓝 x₀, (F k x).roots.toFinset.card ≤ (F k x₀).roots.toFinset.card)
    (hgcd : Pairwise fun k l => ∀ᶠ x in 𝓝 x₀, (EuclideanDomain.gcd (F k x) (F l x)).natDegree =
      (EuclideanDomain.gcd (F k x₀) (F l x₀)).natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ e : K → K,
      Set.BijOn e (Finset.univ.biUnion fun k => (F k x₀).roots.toFinset)
        (Finset.univ.biUnion fun k => (F k x).roots.toFinset) ∧
      ∀ z ∈ Finset.univ.biUnion (fun k => (F k x₀).roots.toFinset), ‖e z - z‖ < ε ∧
        ∀ k, (F k x).rootMultiplicity (e z) = (F k x₀).rootMultiplicity z := by
  first
    -- Outline: separate the distinct roots of the family at `x₀` by discs of radius `ρ ≤ ε`, take
    -- the individual matchings `e k` and the persistence of pairwise common roots at radius `ρ`,
    -- show that a root of `F k x` in the disc around `z` must be `e k z`, deduce that the `e k`
    -- agree on common roots, and glue them into a single map `E`.
  | set T := Finset.univ.biUnion fun k => (F k x₀).roots.toFinset
    have hT (k : ι) : (F k x₀).roots.toFinset ⊆ T :=
      Finset.subset_biUnion_of_mem (fun k => (F k x₀).roots.toFinset) (Finset.mem_univ k)
    -- shrink `ε` so that the discs around the distinct roots of the family are pairwise disjoint
    obtain ⟨r, hr, -, hsep⟩ := exists_pos_closedBall_subset_and_lt_dist
      (T := T) (U := fun _ => Set.univ) fun _ _ => univ_mem
    set ρ := min ε r
    have hρ : 0 < ρ := lt_min hε hr
    have hsep' : ∀ z ∈ T, ∀ w ∈ T, z ≠ w → 2 * ρ < dist z w := fun z hz w hw hzw => by
      linarith [hsep z hz w hw hzw, min_le_right ε r]
    have hmatch : ∀ᶠ x in 𝓝 x₀, ∀ k, ∃ e : K → K,
        Set.BijOn e (F k x₀).roots.toFinset (F k x).roots.toFinset ∧
          ∀ z ∈ (F k x₀).roots,
            ‖e z - z‖ < ρ ∧ (F k x).rootMultiplicity (e z) = (F k x₀).rootMultiplicity z :=
      eventually_all.2 fun k => eventually_exists_bijOn_roots_toFinset (hF k) (hdeg k) (hcard k) hρ
    have hcommon : ∀ᶠ x in 𝓝 x₀, ∀ k l, k ≠ l → ∀ z, (F k x₀).IsRoot z → (F l x₀).IsRoot z →
        ∃ w, (F k x).IsRoot w ∧ (F l x).IsRoot w ∧ ‖w - z‖ < ρ := by
      refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
      by_cases hkl : k = l
      · exact Eventually.of_forall fun _ h => absurd hkl h
      · exact (eventually_exists_common_root_norm_sub_lt (hF k) (hF l) (hdeg k) (hdeg l)
          (hgcd hkl) hρ).mono fun _ h _ => h
    filter_upwards [hmatch, hcommon, eventually_all.2 hdeg] with x hm hc hx
    choose e he hed using hm
    have hne (k : ι) (y : B) (hy : (F k y).degree = d k) : F k y ≠ 0 := by
      rintro h
      simp [h] at hy
    -- a root of `F k x` near a point of `T` is the partner of that point under `e k`
    have huniq (k : ι) {z w : K} (hz : z ∈ T) (hw : w ∈ (F k x).roots) (hwz : ‖w - z‖ < ρ) :
        z ∈ (F k x₀).roots ∧ e k z = w := by
      obtain ⟨z', hz', rfl⟩ := (he k).surjOn (Finset.mem_coe.2 (Multiset.mem_toFinset.2 hw))
      have hz'k : z' ∈ (F k x₀).roots := Multiset.mem_toFinset.1 hz'
      obtain rfl : z = z' := eq_of_dist_lt_of_dist_lt (hsep' z hz z' (hT k hz'))
        (by rwa [dist_eq_norm]) (by rw [dist_eq_norm]; exact (hed k z' hz'k).1)
      exact ⟨hz'k, rfl⟩
    -- the matchings of two members agree at a common root
    have hagree (k l : ι) {z : K} (hk : z ∈ (F k x₀).roots) (hl : z ∈ (F l x₀).roots) :
        e k z = e l z := by
      by_cases hkl : k = l
      · rw [hkl]
      have hz : z ∈ T := hT k (Multiset.mem_toFinset.2 hk)
      obtain ⟨w, hwk, hwl, hwz⟩ := hc k l hkl z ((mem_roots (hne k x₀ (hdeg k).self_of_nhds)).1 hk)
        ((mem_roots (hne l x₀ (hdeg l).self_of_nhds)).1 hl)
      rw [(huniq k hz ((mem_roots (hne k x (hx k))).2 hwk) hwz).2,
        (huniq l hz ((mem_roots (hne l x (hx l))).2 hwl) hwz).2]
    have hmemT {z : K} (hz : z ∈ T) : ∃ k, z ∈ (F k x₀).roots := by
      simpa [T] using hz
    let E : K → K := fun z => if h : ∃ k, z ∈ (F k x₀).roots then e h.choose z else z
    have hE {k : ι} {z : K} (hz : z ∈ (F k x₀).roots) : E z = e k z := by
      have h : ∃ k, z ∈ (F k x₀).roots := ⟨k, hz⟩
      simp only [E, h, ↓reduceDIte]
      exact hagree _ _ h.choose_spec hz
    have hEclose {z : K} (hz : z ∈ T) : ‖E z - z‖ < ρ := by
      obtain ⟨k, hk⟩ := hmemT hz
      rw [hE hk]
      exact (hed k z hk).1
    refine ⟨E, ⟨fun z hz => ?_, fun z hz z' hz' hzz' => ?_, fun w hw => ?_⟩, fun z hz =>
      ⟨(hEclose hz).trans_le (min_le_left ε r), fun k => ?_⟩⟩
    · obtain ⟨k, hk⟩ := hmemT hz
      rw [hE hk]
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _,
        Finset.mem_coe.1 ((he k).mapsTo (Multiset.mem_toFinset.2 hk))⟩)
    · exact eq_of_dist_lt_of_dist_lt (hsep' z hz z' hz') (y := E z)
        (by rw [dist_eq_norm]; exact hEclose hz) (by rw [dist_eq_norm, hzz']; exact hEclose hz')
    · obtain ⟨k, -, hwk⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hw)
      obtain ⟨z, hz, rfl⟩ := (he k).surjOn hwk
      have hzk : z ∈ (F k x₀).roots := Multiset.mem_toFinset.1 hz
      exact ⟨z, Finset.mem_coe.2 (hT k hz), hE hzk⟩
    · by_cases hk : z ∈ (F k x₀).roots
      · rw [hE hk]
        exact (hed k z hk).2
      · rw [rootMultiplicity_eq_zero fun h => hk ((mem_roots (hne k x₀ (hdeg k).self_of_nhds)).2 h)]
        refine rootMultiplicity_eq_zero fun h => hk ?_
        exact (huniq k hz ((mem_roots (hne k x (hx k))).2 h) (hEclose hz)).1

open scoped Classical in
/-- **Local constancy of the number of distinct roots of a family.** Under the hypotheses of the
family matching lemma, the members of the family have, together, as many distinct roots near
`x₀` as at `x₀`. -/
theorem eventually_card_biUnion_roots_toFinset_eq
    (hF : ∀ k, ∀ i ≤ d k, ContinuousAt (fun x => (F k x).coeff i) x₀)
    (hdeg : ∀ k, ∀ᶠ x in 𝓝 x₀, (F k x).degree = d k)
    (hcard : ∀ k, ∀ᶠ x in 𝓝 x₀, (F k x).roots.toFinset.card ≤ (F k x₀).roots.toFinset.card)
    (hgcd : Pairwise fun k l => ∀ᶠ x in 𝓝 x₀, (EuclideanDomain.gcd (F k x) (F l x)).natDegree =
      (EuclideanDomain.gcd (F k x₀) (F l x₀)).natDegree) :
    ∀ᶠ x in 𝓝 x₀, (Finset.univ.biUnion fun k => (F k x).roots.toFinset).card =
      (Finset.univ.biUnion fun k => (F k x₀).roots.toFinset).card := by
  first
  | filter_upwards [eventually_exists_bijOn_biUnion_roots_toFinset hF hdeg hcard hgcd one_pos]
      with x ⟨e, he, _⟩
    exact (Finset.card_nbij e he.mapsTo he.injOn he.surjOn).symm

end Polynomial
end -- closes the original EOF section from source line 44
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Polynomial/CommonRoots.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Polynomial/RealRoots/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Real roots of a family of real polynomials

Let `F x` be real polynomials of fixed degree whose coefficients depend continuously on a
parameter `x`. Nearby members of the family can lose real roots, or gain them, when two real roots
collide and leave the real line as a pair of complex conjugates, or when such a pair lands on the
real line. Both events lower the number of distinct complex roots at the collision. This file
shows that if the number of distinct **complex** roots of `F x` does not exceed that of `F x₀` for
`x` near `x₀`, then the distinct real roots of `F x` correspond bijectively to those of `F x₀`,
each moved by an arbitrarily small amount and with its multiplicity unchanged. In particular the
number of distinct real roots is then locally constant.

The proof applies `Polynomial.eventually_exists_bijOn_roots_toFinset` to the complex roots and uses
complex conjugation. The disc around a real root of `F x₀` contains a single distinct root of
`F x`, and the conjugate of that root is a root in the same disc, so it is real. The discs around
the non-real roots of `F x₀` are chosen to miss the real line, so they contain no real roots.

## Main results

* `Polynomial.eventually_exists_bijOn_roots_toFinset_of_card_aroots_le`: the distinct real roots
  of `F x` and `F x₀` correspond bijectively, nearby and with the same multiplicities.
* `Polynomial.eventually_card_roots_toFinset_eq_of_card_aroots_le`: the number of distinct real
  roots is locally constant.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, §5.1 (continuity of the roots of a polynomial with respect to its coefficients).
-/

public section

open Filter Metric Topology TauCeti ComplexConjugate

namespace Polynomial

/-- **Real roots under a matching of complex roots.** Let `e` be a bijection from the distinct
complex roots of a real polynomial `f` onto those of a real polynomial `g`, moving each root by less
than `ρ` and preserving multiplicities. If the roots of `f` are more than `2 * ρ` apart and every
point within `ρ` of a non-real root of `f` is non-real, then `e` restricts to such a bijection
between the distinct real roots. -/
private theorem exists_bijOn_roots_toFinset_of_bijOn_aroots {f g : ℝ[X]} {ρ : ℝ} {e : ℂ → ℂ}
    (hsep : ∀ z ∈ (f.aroots ℂ).toFinset, ∀ w ∈ (f.aroots ℂ).toFinset, z ≠ w → 2 * ρ < dist z w)
    (him : ∀ z ∈ (f.aroots ℂ).toFinset, z.im ≠ 0 → ∀ w, dist w z < ρ → w.im ≠ 0)
    (he : Set.BijOn e (f.aroots ℂ).toFinset (g.aroots ℂ).toFinset)
    (hed : ∀ z ∈ f.aroots ℂ, ‖e z - z‖ < ρ ∧
      (g.map (algebraMap ℝ ℂ)).rootMultiplicity (e z) =
        (f.map (algebraMap ℝ ℂ)).rootMultiplicity z) :
    ∃ e' : ℝ → ℝ, Set.BijOn e' f.roots.toFinset g.roots.toFinset ∧
      ∀ t ∈ f.roots, |e' t - t| < ρ ∧ g.rootMultiplicity (e' t) = f.rootMultiplicity t := by
  first
  | have hmem : ∀ {p : ℝ[X]} {t : ℝ}, t ∈ p.roots ↔ (t : ℂ) ∈ (p.aroots ℂ).toFinset := by
      intro p t
      rw [Multiset.mem_toFinset, mem_aroots, mem_roots', IsRoot.def, ← Complex.coe_algebraMap,
        aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap, Complex.ofReal_eq_zero]
    have hed' : ∀ t ∈ f.roots, ‖e t - t‖ < ρ := fun t ht =>
      (hed t (Multiset.mem_toFinset.1 (hmem.1 ht))).1
    -- the partner of a real root is real: its conjugate is a root of `g` in the same disc
    have hreal : ∀ t ∈ f.roots, ((e t).re : ℂ) = e t := by
      intro t ht
      rw [← Complex.conj_eq_iff_re]
      have hconj : conj (e t) ∈ (g.aroots ℂ).toFinset := by
        have := he.mapsTo (hmem.1 ht)
        simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots] at this ⊢
        exact ⟨this.1, by rw [aeval_conj, this.2, map_zero]⟩
      obtain ⟨z, hz, hez⟩ := he.surjOn hconj
      have hzt : dist z t < 2 * ρ := by
        have hc : conj (e t) - t = conj (e t - t) := by rw [map_sub, Complex.conj_ofReal]
        rw [dist_eq_norm]
        calc ‖z - t‖ = ‖(z - e z) + (conj (e t) - t)‖ := by rw [← hez, sub_add_sub_cancel]
          _ ≤ ‖e z - z‖ + ‖e t - t‖ := (norm_add_le _ _).trans_eq
            (by rw [norm_sub_rev z, hc, Complex.norm_conj])
          _ < 2 * ρ := by linarith [(hed z (Multiset.mem_toFinset.1 hz)).1, hed' t ht]
      have hzt' : z = t := by
        by_contra hne
        exact (hsep z hz t (hmem.1 ht) hne).not_gt hzt
      rw [← hez, hzt']
    -- the partner of a non-real root is not real, since its disc misses the real line
    have hnonreal : ∀ z ∈ (f.aroots ℂ).toFinset, z.im ≠ 0 → (e z).im ≠ 0 := fun z hz hzim =>
      him z hz hzim _ ((dist_eq_norm _ _).trans_lt (hed z (Multiset.mem_toFinset.1 hz)).1)
    refine ⟨fun t => (e t).re, ⟨fun t ht => ?_, fun t ht t' ht' htt' => ?_, fun s hs => ?_⟩,
      fun t ht => ⟨?_, ?_⟩⟩
    · simp only [Finset.mem_coe, Multiset.mem_toFinset] at ht ⊢
      exact hmem.2 (by rw [hreal t ht]; exact he.mapsTo (hmem.1 ht))
    · simp only [Finset.mem_coe, Multiset.mem_toFinset] at ht ht'
      have : e t = e t' := by rw [← hreal t ht, ← hreal t' ht']; exact congrArg _ htt'
      exact Complex.ofReal_injective (he.injOn (hmem.1 ht) (hmem.1 ht') this)
    · simp only [Finset.mem_coe, Multiset.mem_toFinset] at hs
      obtain ⟨z, hz, hez⟩ := he.surjOn (hmem.1 hs)
      have hzre : (z.re : ℂ) = z := Complex.conj_eq_iff_re.1 <| Complex.conj_eq_iff_im.2 <| by
        by_contra h
        exact hnonreal z hz h (by rw [hez, Complex.ofReal_im])
      refine ⟨z.re, Finset.mem_coe.2 (Multiset.mem_toFinset.2 (hmem.2 (hzre ▸ hz))), ?_⟩
      simp only [hzre, hez, Complex.ofReal_re]
    · have := hed' t ht
      rwa [← hreal t ht, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    · rw [eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective,
        eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective t, Complex.coe_algebraMap, hreal t ht]
      exact (hed t (Multiset.mem_toFinset.1 (hmem.1 ht))).2

/-- **Real roots in a family.** Let `F x` be real polynomials of degree `d`, near `x₀`, whose
coefficients of index at most `d` are continuous at `x₀`, and suppose that near `x₀` the polynomial
`F x` has at most as many distinct complex roots as `F x₀`. Then for `x` near `x₀` there is a
bijection `e` from the distinct real roots of `F x₀` onto those of `F x` that moves each root by
less than `ε` and preserves its multiplicity. -/
theorem eventually_exists_bijOn_roots_toFinset_of_card_aroots_le {B : Type*}
    [TopologicalSpace B] {F : B → ℝ[X]} {x₀ : B} {d : ℕ}
    (hF : ∀ i ≤ d, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).degree = d)
    (hcard : ∀ᶠ x in 𝓝 x₀, ((F x).aroots ℂ).toFinset.card ≤ ((F x₀).aroots ℂ).toFinset.card)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ e : ℝ → ℝ,
      Set.BijOn e (F x₀).roots.toFinset (F x).roots.toFinset ∧
        ∀ t ∈ (F x₀).roots,
          |e t - t| < ε ∧ (F x).rootMultiplicity (e t) = (F x₀).rootMultiplicity t := by
  first
    -- choose the radius so that the discs around the distinct complex roots of `F x₀` are pairwise
    -- disjoint and the discs around the non-real ones miss the real line
  | obtain ⟨r, hr, hU, hsep⟩ := exists_pos_closedBall_subset_and_lt_dist
      (T := ((F x₀).aroots ℂ).toFinset) (U := fun z => if z.im = 0 then Set.univ else {w | w.im ≠ 0})
      fun z _ => by
        split_ifs with hz
        · exact univ_mem
        · exact (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz
    have hρ : min ε r ≤ r := min_le_right ε r
    have hG : ∀ i ≤ d, ContinuousAt (fun x => ((F x).map (algebraMap ℝ ℂ)).coeff i) x₀ :=
      fun i hi => by
        simpa only [coeff_map, Complex.coe_algebraMap, Function.comp_def] using
          Complex.continuous_ofReal.continuousAt.comp (hF i hi)
    have hGdeg : ∀ᶠ x in 𝓝 x₀, ((F x).map (algebraMap ℝ ℂ)).degree = d :=
      hdeg.mono fun x hx => by rw [degree_map, hx]
    filter_upwards [eventually_exists_bijOn_roots_toFinset hG hGdeg hcard (lt_min hε hr)]
      with x ⟨e, he, hed⟩
    simp only [← aroots_def] at he hed
    obtain ⟨e', he', hed'⟩ := exists_bijOn_roots_toFinset_of_bijOn_aroots
      (fun z hz w hw hzw => by linarith [hsep z hz w hw hzw])
      (fun z hz hzim w hw => by
        simpa only [hzim, ↓reduceIte, Set.mem_ofPred_eq] using
          hU z hz (mem_closedBall.2 (hw.le.trans hρ)))
      he hed
    exact ⟨e', he', fun t ht => ⟨(hed' t ht).1.trans_le (min_le_left ε r), (hed' t ht).2⟩⟩

/-- **Local constancy of the number of real roots.** Let `F x` be real polynomials of degree `d`,
near `x₀`, whose coefficients of index at most `d` are continuous at `x₀`, and suppose that near
`x₀` the polynomial `F x` has at most as many distinct complex roots as `F x₀`. Then for `x` near
`x₀` the polynomials `F x` and `F x₀` have the same number of distinct real roots. -/
theorem eventually_card_roots_toFinset_eq_of_card_aroots_le {B : Type*} [TopologicalSpace B]
    {F : B → ℝ[X]} {x₀ : B} {d : ℕ} (hF : ∀ i ≤ d, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).degree = d)
    (hcard : ∀ᶠ x in 𝓝 x₀, ((F x).aroots ℂ).toFinset.card ≤ ((F x₀).aroots ℂ).toFinset.card) :
    ∀ᶠ x in 𝓝 x₀, (F x).roots.toFinset.card = (F x₀).roots.toFinset.card := by
  first
  | filter_upwards [eventually_exists_bijOn_roots_toFinset_of_card_aroots_le hF hdeg hcard
      one_pos] with x ⟨e, he, _⟩
    exact (Finset.card_nbij e he.mapsTo he.injOn he.surjOn).symm

end Polynomial
end -- closes the original EOF section from source line 44
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Polynomial/RealRoots/Basic.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Polynomial/RealRoots/Ordered.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Ordered real roots in continuous polynomial families

For a real polynomial family of fixed degree with continuous coefficients, a locally
nonincreasing number of distinct complex roots forces its increasing enumeration of real roots
to vary continuously. The multiplicity at each position is locally constant. On a preconnected
base, both the number of real roots and their ordered multiplicities are constant, so a single
finite ordered list gives continuous root functions on the whole base.

The local statements require a strictly increasing complete enumeration only near the parameter,
without assuming its continuity. The connected existence theorem constructs it using Mathlib's
`Finset.orderEmbOfFin`, and excludes zero fibers by its fixed-degree hypothesis. Constant
polynomials and empty root lists are included.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, §5.1 (continuity of roots with respect to coefficients).
-/

public section

open Filter Metric Topology

namespace Polynomial

variable {B : Type*} [TopologicalSpace B] {F : B → ℝ[X]} {d n : ℕ}

/-- An increasing complete enumeration of the distinct real roots moves arbitrarily little
near `x₀` and preserves multiplicities, when the coefficients are continuous, the degree is
locally fixed, and the number of distinct complex roots is locally nonincreasing. The enumeration
is required to be increasing and complete only near `x₀`; no continuity is assumed. -/
theorem eventually_ordered_roots_close_of_card_aroots_le {x₀ : B}
    (hF : ∀ i ≤ d, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).degree = d)
    (hcard : ∀ᶠ x in 𝓝 x₀,
      ((F x).aroots ℂ).toFinset.card ≤ ((F x₀).aroots ℂ).toFinset.card)
    {r : B → Fin n → ℝ} (hr : ∀ᶠ x in 𝓝 x₀, StrictMono (r x))
    (hroots : ∀ᶠ x in 𝓝 x₀, Set.range (r x) = (F x).roots.toFinset)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ i,
      |r x i - r x₀ i| < ε ∧ (F x).rootMultiplicity (r x i) =
        (F x₀).rootMultiplicity (r x₀ i) := by
  first
  | classical
    have hr₀ := hr.self_of_nhds
    have hroots₀ := hroots.self_of_nhds
    obtain ⟨δ, hδ, _, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
      (T := (F x₀).roots.toFinset) (U := fun _ => Set.univ) (fun _ _ => univ_mem)
    have hmem {x : B} (hx : Set.range (r x) = (F x).roots.toFinset) (i : Fin n) :
        r x i ∈ (F x).roots.toFinset := by
      rw [← Finset.mem_coe, ← hx]
      exact Set.mem_range_self i
    filter_upwards [eventually_exists_bijOn_roots_toFinset_of_card_aroots_le
      hF hdeg hcard (lt_min hε hδ), hr, hroots] with x ⟨e, he, hed⟩ hrx hrootsx
    have hclose (i : Fin n) := hed (r x₀ i) (Multiset.mem_toFinset.1 (hmem hroots₀ i))
    have hmono : StrictMono (fun i => e (r x₀ i)) := by
      intro i j hij
      have hij' := hr₀ hij
      have hd := hsep _ (hmem hroots₀ i) _ (hmem hroots₀ j) (ne_of_lt hij')
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hij'.le)] at hd
      have hi := (abs_lt.1 (hclose i).1).2
      have hj := (abs_lt.1 (hclose j).1).1
      have := min_le_right ε δ
      linarith
    have heq : (fun i => e (r x₀ i)) = r x := by
      apply (hmono.range_inj_of_wellFoundedLT hrx).1
      rw [← Function.comp_def, Set.range_comp, hroots₀, he.image_eq, hrootsx]
    intro i
    rw [← congrFun heq i]
    exact ⟨(hclose i).1.trans_le (min_le_left ε δ), (hclose i).2⟩

/-- Every position in an increasing complete enumeration of real roots is continuous at a
parameter where the coefficients are continuous, the degree is locally fixed, and the number
of distinct complex roots is locally nonincreasing. The enumeration is required to be
increasing and complete only near that parameter. -/
theorem continuousAt_ordered_root_of_card_aroots_le {x₀ : B}
    (hF : ∀ i ≤ d, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).degree = d)
    (hcard : ∀ᶠ x in 𝓝 x₀,
      ((F x).aroots ℂ).toFinset.card ≤ ((F x₀).aroots ℂ).toFinset.card)
    {r : B → Fin n → ℝ} (hr : ∀ᶠ x in 𝓝 x₀, StrictMono (r x))
    (hroots : ∀ᶠ x in 𝓝 x₀, Set.range (r x) = (F x).roots.toFinset) (i : Fin n) :
    ContinuousAt (fun x => r x i) x₀ := by
  first
  | refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    filter_upwards [eventually_ordered_roots_close_of_card_aroots_le
      hF hdeg hcard hr hroots hε] with x hx
    simpa only [Real.dist_eq] using (hx i).1

/-- Multiplicity at each position in an increasing complete enumeration of real roots is
locally constant, provided the coefficient and root-count hypotheses hold at every parameter. -/
theorem isLocallyConstant_rootMultiplicity_ordered_root_of_card_aroots_le
    (hF : ∀ i ≤ d, Continuous (fun x => (F x).coeff i))
    (hdeg : ∀ x, (F x).degree = d)
    (hcard : ∀ x₀, ∀ᶠ x in 𝓝 x₀,
      ((F x).aroots ℂ).toFinset.card ≤ ((F x₀).aroots ℂ).toFinset.card)
    {r : B → Fin n → ℝ} (hr : ∀ x, StrictMono (r x))
    (hroots : ∀ x, Set.range (r x) = (F x).roots.toFinset) (i : Fin n) :
    IsLocallyConstant (fun x => (F x).rootMultiplicity (r x i)) := by
  first
  | refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ => ?_
    filter_upwards [eventually_ordered_roots_close_of_card_aroots_le
      (fun i hi => (hF i hi).continuousAt) (Eventually.of_forall hdeg) (hcard x₀)
      (Eventually.of_forall hr) (Eventually.of_forall hroots) one_pos] with x hx
    exact (hx i).2

/-- The number of distinct real roots is constant on a preconnected base if the degree is
fixed, the coefficients are continuous, and the number of distinct complex roots is locally
nonincreasing. -/
theorem card_roots_toFinset_eq_of_preconnectedSpace [PreconnectedSpace B]
    (hF : ∀ i ≤ d, Continuous (fun x => (F x).coeff i))
    (hdeg : ∀ x, (F x).degree = d)
    (hcard : ∀ x₀, ∀ᶠ x in 𝓝 x₀,
      ((F x).aroots ℂ).toFinset.card ≤ ((F x₀).aroots ℂ).toFinset.card) (x y : B) :
    (F x).roots.toFinset.card = (F y).roots.toFinset.card := by
  first
  | have hlocal : IsLocallyConstant (fun x => (F x).roots.toFinset.card) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ =>
        eventually_card_roots_toFinset_eq_of_card_aroots_le
          (fun i hi => (hF i hi).continuousAt) (Eventually.of_forall hdeg) (hcard x₀)
    exact hlocal.apply_eq_of_preconnectedSpace x y

/-- On a nonempty preconnected base, a fixed-degree continuous polynomial family with locally
nonincreasing number of distinct complex roots has a global finite increasing enumeration of
all its real zeros by continuous functions. The multiplicity at each position is constant.
No fixed real root count or continuous root enumeration is assumed. -/
theorem exists_continuous_ordered_roots_of_preconnectedSpace [PreconnectedSpace B] [Nonempty B]
    (hF : ∀ i ≤ d, Continuous (fun x => (F x).coeff i))
    (hdeg : ∀ x, (F x).degree = d)
    (hcard : ∀ x₀, ∀ᶠ x in 𝓝 x₀,
      ((F x).aroots ℂ).toFinset.card ≤ ((F x₀).aroots ℂ).toFinset.card) :
    ∃ n : ℕ, ∃ r : B → Fin n → ℝ,
      (∀ i, Continuous (fun x => r x i)) ∧ (∀ x, StrictMono (r x)) ∧
      (∀ x t, (F x).IsRoot t ↔ ∃ i, r x i = t) ∧
      (∀ i x y, (F x).rootMultiplicity (r x i) = (F y).rootMultiplicity (r y i)) := by
  first
  | classical
    let x₀ : B := Classical.arbitrary B
    let n := (F x₀).roots.toFinset.card
    have hcount (x : B) : (F x).roots.toFinset.card = n :=
      card_roots_toFinset_eq_of_preconnectedSpace hF hdeg hcard x x₀
    let r (x : B) : Fin n → ℝ := (F x).roots.toFinset.orderEmbOfFin (hcount x)
    have hr (x : B) : StrictMono (r x) := (Finset.orderEmbOfFin _ _).strictMono
    have hroots (x : B) : Set.range (r x) = (F x).roots.toFinset :=
      Finset.range_orderEmbOfFin _ _
    refine ⟨n, r, fun i => continuous_iff_continuousAt.2 (fun x => ?_), hr, ?_, ?_⟩
    · exact continuousAt_ordered_root_of_card_aroots_le
        (fun i hi => (hF i hi).continuousAt) (Eventually.of_forall hdeg) (hcard x)
        (Eventually.of_forall hr) (Eventually.of_forall hroots) i
    · intro x t
      have hne : F x ≠ 0 := degree_ne_bot.1 (by rw [hdeg x]; exact WithBot.coe_ne_bot)
      rw [← mem_roots hne, ← Multiset.mem_toFinset, ← Finset.mem_coe, ← hroots x]
      rfl
    · intro i x y
      exact (isLocallyConstant_rootMultiplicity_ordered_root_of_card_aroots_le
        hF hdeg hcard hr hroots i).apply_eq_of_preconnectedSpace x y

end Polynomial

end
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Polynomial/RealRoots/Ordered.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Taylor.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Taylor coefficients at a root and in subleading degree

The Taylor expansion `taylor r p = p(X + r)` of a polynomial `p` at `r` starts in degree
`p.rootMultiplicity r`, and its trailing coefficient is the value at `r` of `p` divided by the
largest power of `X - r` dividing it. This is the coefficient that survives when `X - r` is
divided out of `p` as often as possible before evaluating at `r`; for `p ≠ 0` it is nonzero
(`Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero`), so it is the lowest nonzero
coefficient of the Taylor expansion.

Since the Taylor coefficients of `p` at `r` are the values at `r` of the Hasse derivatives of `p`,
divisibility of `p` by `(X - r) ^ n` is the vanishing of its Hasse derivatives of order less than
`n` at `r`. A Hasse derivative of order `k` therefore lowers such a divisibility by at most `k`.

At the other end of the expansion, the leading coefficient is unchanged and the subleading
coefficient moves by `p.natDegree * r * p.leadingCoeff`. This is the input for the Tschirnhaus
shift, which removes the subleading coefficient whenever `p.natDegree` is invertible.

## Main results

* `Polynomial.natTrailingDegree_taylor`: the Taylor expansion at `r` starts in degree
  `p.rootMultiplicity r`.
* `Polynomial.coeff_taylor_rootMultiplicity`, `Polynomial.trailingCoeff_taylor`: its trailing
  coefficient is `(p /ₘ (X - C r) ^ p.rootMultiplicity r).eval r`.
* `Polynomial.eval_hasseDeriv_rootMultiplicity_ne_zero`: for `p ≠ 0`, the Hasse derivative of
  order `p.rootMultiplicity r` does not vanish at `r`.
* `Polynomial.pow_sub_dvd_hasseDeriv_of_pow_dvd`: if `(X - r) ^ n` divides `p`, then
  `(X - r) ^ (n - k)` divides the Hasse derivative of `p` of order `k`.
* `Polynomial.eval_hasseDeriv_X_sub_C_pow`: the Hasse derivatives of `(X - r) ^ m` at `r`.
* `Polynomial.nextCoeff_taylor`: the subleading coefficient of the Taylor expansion of `p` at `r`
  is `p.nextCoeff + p.natDegree * r * p.leadingCoeff`.
-/

public section

namespace Polynomial

/-- The subleading coefficient of the Taylor expansion `p(X + r)` is that of `p` plus
`p.natDegree * r * p.leadingCoeff`. -/
theorem nextCoeff_taylor {R : Type*} [CommSemiring R] (p : R[X]) (r : R) :
    (taylor r p).nextCoeff = p.nextCoeff + p.natDegree * r * p.leadingCoeff := by
  first
  | rcases Nat.eq_zero_or_pos p.natDegree with h | h
    · simp [nextCoeff, natDegree_taylor, h]
    -- The Hasse derivative of order `p.natDegree - 1` is linear; evaluate it at `r`.
    rw [nextCoeff_of_natDegree_pos (by rwa [natDegree_taylor]), nextCoeff_of_natDegree_pos h,
      natDegree_taylor, taylor_coeff,
      eq_X_add_C_of_natDegree_le_one ((natDegree_hasseDeriv_le _ _).trans (by omega))]
    obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    simp [hasseDeriv_coeff, leadingCoeff, hd, add_comm 1 d]
    ring

variable {R : Type*} [CommRing R]

/-- The Taylor expansion of `p` at `r` starts in degree `p.rootMultiplicity r`. -/
theorem natTrailingDegree_taylor (p : R[X]) (r : R) :
    (taylor r p).natTrailingDegree = p.rootMultiplicity r := by
  first
  | rw [rootMultiplicity_eq_natTrailingDegree, taylor_apply]

/-- The coefficient of `X ^ p.rootMultiplicity r` in the Taylor expansion of `p` at `r` is the
value at `r` of `p` divided by the largest power of `X - r` dividing it. -/
theorem coeff_taylor_rootMultiplicity (p : R[X]) (r : R) :
    (taylor r p).coeff (p.rootMultiplicity r) =
      (p /ₘ (X - C r) ^ p.rootMultiplicity r).eval r := by
  first
  | set m := p.rootMultiplicity r
    conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq p r]
    simpa [taylor_mul, taylor_pow, taylor_coeff_zero] using
      coeff_X_pow_mul (taylor r (p /ₘ (X - C r) ^ m)) m 0

/-- The trailing coefficient of the Taylor expansion of `p` at `r` is the value at `r` of `p`
divided by the largest power of `X - r` dividing it. For `p ≠ 0` this is the lowest nonzero
coefficient. -/
theorem trailingCoeff_taylor (p : R[X]) (r : R) :
    (taylor r p).trailingCoeff = (p /ₘ (X - C r) ^ p.rootMultiplicity r).eval r := by
  first
  | rw [trailingCoeff, natTrailingDegree_taylor, coeff_taylor_rootMultiplicity]

/-- For `p ≠ 0`, the Hasse derivative of `p` of order `p.rootMultiplicity r` does not vanish
at `r`. -/
theorem eval_hasseDeriv_rootMultiplicity_ne_zero {p : R[X]} (hp : p ≠ 0) (r : R) :
    (hasseDeriv (p.rootMultiplicity r) p).eval r ≠ 0 := by
  first
  | rw [← taylor_coeff, ← natTrailingDegree_taylor]
    exact coeff_natTrailingDegree_ne_zero.2 ((taylor_eq_zero _ _).not.2 hp)

/-- If `(X - r) ^ n` divides `p`, then `(X - r) ^ (n - k)` divides the Hasse derivative of `p` of
order `k`. This is the analogue of `Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd` for
Hasse derivatives; it does not follow from it when `k !` is not invertible in `R`. -/
theorem pow_sub_dvd_hasseDeriv_of_pow_dvd {p : R[X]} {r : R} {n : ℕ} (k : ℕ)
    (h : (X - C r) ^ n ∣ p) : (X - C r) ^ (n - k) ∣ hasseDeriv k p := by
  first
  | rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff] at h ⊢
    intro j hj
    have := h (j + k) (by omega)
    rw [taylor_coeff] at this ⊢
    rw [← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply, nsmul_eq_mul, eval_mul, this,
      mul_zero]

/-- The Hasse derivative of order `i` of `(X - r) ^ m` is `1` at `r` if `i = m`, and `0`
otherwise: the Taylor expansion of `(X - r) ^ m` at `r` is `X ^ m`. -/
@[simp]
theorem eval_hasseDeriv_X_sub_C_pow (r : R) (i m : ℕ) :
    (hasseDeriv i ((X - C r) ^ m)).eval r = if i = m then 1 else 0 := by
  first
  | rw [← taylor_coeff]
    simp [taylor_pow, coeff_X_pow]

end Polynomial
end -- closes the original EOF section from source line 44
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Taylor.lean -/

/- BEGIN SOURCE: TauCeti/Topology/Algebra/Polynomial/RootMultiplicity.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Multiplicities along continuous polynomial sections

For a coefficientwise continuous family of locally bounded degree, multiplicity at a continuous
point is locally bounded above by its central value, provided the central polynomial is nonzero.
Hasse derivatives give this statement in arbitrary characteristic. Over an integral domain,
if each factor is nonzero at the base point and the multiplicity in a finite product is locally
constant, every factor multiplicity is locally constant: none can increase, and their sum cannot
decrease.

This transfers the multiplicities of root sections of a product to its individual factors,
including factors sharing roots and roots of multiplicity greater than one.

## References

S. McCallum, *An improved projection operation for cylindrical algebraic decomposition*,
Springer (1998), Section 2 (delineability of a polynomial basis).
-/

public section

open Filter Topology

namespace Polynomial

variable {B R : Type*} [TopologicalSpace B] [TopologicalSpace R]
  {r : B → R} {x₀ : B} {d : ℕ}

/-- Evaluation of a Hasse derivative along a point continuous at `x₀` is continuous at `x₀`
for a family whose coefficients of indices from `m` through `d` are continuous at `x₀` and
whose degrees are bounded by `d` near `x₀`. Coefficients below `m` do not affect the derivative. -/
theorem continuousAt_hasseDeriv_eval [Semiring R] [IsTopologicalSemiring R] {F : B → R[X]}
    (m : ℕ) (hF : ∀ i, m ≤ i → i ≤ d → ContinuousAt (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) (hr : ContinuousAt r x₀) :
    ContinuousAt (fun x ↦ (hasseDeriv m (F x)).eval (r x)) x₀ := by
  first
  | have hcoeff (i : ℕ) : ContinuousAt (fun x ↦ (hasseDeriv m (F x)).coeff i) x₀ := by
      by_cases hi : i + m ≤ d
      · simp only [hasseDeriv_coeff]
        exact continuousAt_const.mul (hF _ (Nat.le_add_left m i) hi)
      · refine (continuousAt_const (y := (0 : R))).congr_of_eventuallyEq ?_
        filter_upwards [hdeg] with x hx
        simp [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (hx.trans_lt (Nat.lt_of_not_ge hi))]
    exact continuousAt_eval (fun i _ ↦ hcoeff i)
      (hdeg.mono fun x hx ↦
        (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hx)) hr

variable [CommRing R] [IsTopologicalSemiring R] {F : B → R[X]}

/-- Multiplicity at a continuous point cannot increase nearby when the central polynomial
is nonzero. Zero nearby polynomials are allowed, with their usual multiplicity zero. -/
theorem eventually_rootMultiplicity_le [T1Space R]
    (hF : ∀ i ≤ d, ContinuousAt (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) (hr : ContinuousAt r x₀)
    (hne : F x₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, (F x).rootMultiplicity (r x) ≤ (F x₀).rootMultiplicity (r x₀) := by
  first
  | filter_upwards [(continuousAt_hasseDeriv_eval _ (fun i _ hi ↦ hF i hi) hdeg hr).eventually_ne
      (eval_hasseDeriv_rootMultiplicity_ne_zero hne (r x₀))] with x hx
    rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
    exact natTrailingDegree_le_of_ne_zero (by rwa [taylor_coeff])

/-- Along a continuous point, locally constant multiplicity in a nonzero finite product
forces locally constant multiplicity in every factor. No coprimality is required. -/
theorem eventually_rootMultiplicity_eq_of_prod [IsDomain R] [T1Space R]
    {ι : Type*} {F : ι → B → R[X]} {d : ι → ℕ} (s : Finset ι)
    (hF : ∀ k ∈ s, ∀ i ≤ d k, ContinuousAt (fun x ↦ (F k x).coeff i) x₀)
    (hdeg : ∀ k ∈ s, ∀ᶠ x in 𝓝 x₀, (F k x).natDegree ≤ d k) (hr : ContinuousAt r x₀)
    (hne : ∀ k ∈ s, F k x₀ ≠ 0)
    (hmult : ∀ᶠ x in 𝓝 x₀,
      (∏ k ∈ s, F k x).rootMultiplicity (r x) =
        (∏ k ∈ s, F k x₀).rootMultiplicity (r x₀)) :
    ∀ᶠ x in 𝓝 x₀, ∀ k ∈ s, (F k x).rootMultiplicity (r x) =
      (F k x₀).rootMultiplicity (r x₀) := by
  first
  | classical
    have hsum (x : B) (hx : ∀ k ∈ s, F k x ≠ 0) :
        (∏ k ∈ s, F k x).rootMultiplicity (r x) =
          ∑ k ∈ s, (F k x).rootMultiplicity (r x) := by
      rw [← count_roots, roots_prod _ _ (Finset.prod_ne_zero_iff.2 hx), Multiset.count_bind]
      simp only [count_roots, Finset.sum_map_val]
    have hle := (eventually_all_finset s).2 fun k hk ↦
      eventually_rootMultiplicity_le (hF k hk) (hdeg k hk) hr (hne k hk)
    have hnonzero : ∀ᶠ x in 𝓝 x₀, ∀ k ∈ s, F k x ≠ 0 :=
      (eventually_all_finset s).2 fun k hk ↦ by
        have hc := (hF k hk _ (hdeg k hk).self_of_nhds).eventually_ne
          (by simpa only [coeff_natDegree] using (leadingCoeff_ne_zero.2 (hne k hk)))
        exact hc.mono fun x hx hzero ↦ hx (by simp [hzero])
    filter_upwards [hle, hnonzero, hmult] with x hx hxne hxm
    rw [hsum x hxne, hsum x₀ hne] at hxm
    exact (Finset.sum_eq_sum_iff_of_le hx).1 hxm

end Polynomial

namespace TauCeti.Polynomial

variable {B R ι : Type*} [TopologicalSpace B] [PreconnectedSpace B]
  [TopologicalSpace R] [CommRing R] [IsTopologicalSemiring R] [IsDomain R] [T1Space R]
  {F : ι → B → _root_.Polynomial R} {r : B → R} {d : ι → ℕ}

/-- Constant multiplicity along a continuous point in a nonzero finite product forces
constant multiplicity in each factor on a preconnected base. Only degree bounds are needed;
the factors need not be coprime. -/
theorem rootMultiplicity_eq_of_prod (s : Finset ι)
    (hF : ∀ k ∈ s, ∀ i ≤ d k, Continuous fun x ↦ (F k x).coeff i)
    (hdeg : ∀ k ∈ s, ∀ x, (F k x).natDegree ≤ d k) (hr : Continuous r)
    (hne : ∀ k ∈ s, ∀ x, F k x ≠ 0)
    (hmult : ∀ x y, (∏ k ∈ s, F k x).rootMultiplicity (r x) =
      (∏ k ∈ s, F k y).rootMultiplicity (r y))
    (k : ι) (hk : k ∈ s) (x y : B) :
    (F k x).rootMultiplicity (r x) = (F k y).rootMultiplicity (r y) := by
  first
  | have hl : IsLocallyConstant fun x ↦ (F k x).rootMultiplicity (r x) := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x₀ ↦ ?_
      exact (_root_.Polynomial.eventually_rootMultiplicity_eq_of_prod s
        (fun k hk i hi ↦ (hF k hk i hi).continuousAt)
        (fun k hk ↦ .of_forall (hdeg k hk)) hr.continuousAt
        (fun k hk ↦ hne k hk x₀) (.of_forall fun x ↦ hmult x x₀)).mono
          fun _ hx ↦ hx k hk
    exact hl.apply_eq_of_preconnectedSpace x y

end TauCeti.Polynomial
end -- closes the original EOF section from source line 34
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Topology/Algebra/Polynomial/RootMultiplicity.lean -/

/- BEGIN SOURCE: TauCeti/Analysis/Polynomial/RealRoots/Common.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Common ordered real roots of a finite family of real polynomials

Let `F k x`, for `k` in a finite index type, be real polynomials of fixed degrees whose
coefficients depend continuously on a parameter `x`. Suppose that the number of distinct complex
roots of each member is locally nonincreasing and that the degree of the gcd of every pair of
distinct members is locally constant. The family matching lemma
`Polynomial.eventually_exists_bijOn_biUnion_roots_toFinset` then shows that the product of the
members has a locally constant number of distinct complex roots, so the results of
`TauCeti/Analysis/Polynomial/RealRoots/Ordered.lean` apply to the product.

On a nonempty preconnected base this gives a single finite list of continuous, strictly increasing
functions enumerating, at every parameter, the real roots of all the members together, such that
the multiplicity of each listed root in each member is the same at every parameter. In particular
membership of a listed root in the root set of each member does not depend on the parameter. This
is the common ordered list of real roots over which a delineable family is stacked.

The hypothesis on distinct complex roots follows from gcd data: the number of distinct complex
roots of a nonzero real polynomial is its degree minus the degree of its gcd with its derivative.
So both results also hold when each member has locally constant degree of its gcd with its
derivative. By the subresultant gcd criterion, this is what fixed vanishing of principal
subresultant coefficients provides.

The underlying topological gluing argument is provided separately for any local continuous,
strictly increasing enumerations of an intrinsic set of real roots. It does not require the
coefficient hypotheses used to construct such enumerations.

## Main results

* `TauCeti.exists_roots_of_locally`: glue local ordered real-root enumerations over a nonempty
  preconnected base.
* `Polynomial.eventually_card_aroots_prod_eq`: the product of the members has locally constant
  number of distinct complex roots.
* `Polynomial.exists_continuous_ordered_common_roots_of_preconnectedSpace`: the common ordered list
  of real roots with constant multiplicities in every member.
* `Polynomial.eventually_exists_bijOn_biUnion_aroots_toFinset_of_natDegree_gcd_derivative`: the
  family matching lemma with locally constant degrees of the gcds of the members with their
  derivatives in place of the hypothesis on distinct complex roots.
* `Polynomial.exists_continuous_ordered_common_roots_of_natDegree_gcd_derivative`: the common
  ordered list of real roots under the same gcd hypotheses.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, §5.1 (continuity of roots and delineability).
-/

public section

open Filter Function Metric Polynomial Set Topology TauCeti

namespace TauCeti

variable {X ι : Type*} [TopologicalSpace X] {P : ι → X → ℝ[X]}

/-- Local continuous strictly increasing enumerations `θ a` of an intrinsic set `Z y ⊆ ℝ` on
open neighborhoods `U a` glue over a nonempty preconnected base. The local counts are globally
constant, the glued root functions are continuous, strictly increasing and enumerate `Z`, and
they agree with every local enumeration. If every local enumeration has constant root
multiplicities in a family `P`, so do the glued roots. -/
theorem exists_roots_of_locally [PreconnectedSpace X] [Nonempty X] {Z : X → Set ℝ}
    {U : X → Set X} (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) {c : X → ℕ}
    {θ : ∀ a, Fin (c a) → U a → ℝ} {μ : ∀ a, ι → Fin (c a) → ℕ}
    (hθc : ∀ a i, Continuous (θ a i)) (hθmono : ∀ a (y : U a), StrictMono fun i ↦ θ a i y)
    (hθrange : ∀ a (y : U a), range (fun i ↦ θ a i y) = Z y)
    (hθmult : ∀ a k i (y : U a), (P k y).rootMultiplicity (θ a i y) = μ a k i) :
    ∃ (n : ℕ) (hc : ∀ x, c x = n) (r : Fin n → X → ℝ) (m : ι → Fin n → ℕ),
      (∀ i, Continuous (r i)) ∧ (∀ x, StrictMono fun i ↦ r i x) ∧
      (∀ x, range (fun i ↦ r i x) = Z x) ∧
      (∀ k i x, (P k x).rootMultiplicity (r i x) = m k i) ∧
      ∀ a (y : U a) i, r i y = θ a (Fin.cast (hc a).symm i) y := by
  first
  | classical
    let a₀ : X := Classical.arbitrary X
    have hcard (a : X) (y : U a) : Nat.card (Z y) = c a := by
      rw [← hθrange a y, Nat.card_range_of_injective (hθmono a y).injective]
      simp
    -- The number of roots is locally constant, hence globally constant.
    have hclocal : IsLocallyConstant fun x ↦ Nat.card (Z x) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun a ↦ ?_
      filter_upwards [(hU a).mem_nhds (hxU a)] with y hy
      exact (hcard a ⟨y, hy⟩).trans (hcard a ⟨a, hxU a⟩).symm
    let n := Nat.card (Z a₀)
    have hc (a : X) : c a = n :=
      (hcard a ⟨a, hxU a⟩).symm.trans (hclocal.apply_eq_of_preconnectedSpace a a₀)
    let r (i : Fin n) (x : X) := θ x (Fin.cast (hc x).symm i) ⟨x, hxU x⟩
    have hrmono (x : X) : StrictMono fun i ↦ r i x :=
      (hθmono x ⟨x, hxU x⟩).comp (Fin.cast_strictMono (hc x).symm)
    have hrrange (x : X) : range (fun i ↦ r i x) = Z x := by
      exact ((Fin.castOrderIso (hc x).symm).surjective.range_comp _).trans
        (hθrange x ⟨x, hxU x⟩)
    -- Increasing complete lists agree on overlaps. This identifies the pointwise
    -- choice with each local continuous root function, including its multiplicity.
    have hrU (a : X) (y : U a) (i : Fin n) : r i y = θ a (Fin.cast (hc a).symm i) y := by
      have hmono := (hθmono a y).comp (Fin.cast_strictMono (hc a).symm)
      apply congrFun (((hrmono y).range_inj_of_wellFoundedLT hmono).1 ?_) i
      exact (hrrange y).trans (((Fin.castOrderIso (hc a).symm).surjective.range_comp _).trans
        (hθrange a y)).symm
    have hrc (i : Fin n) : Continuous (r i) := by
      refine continuous_iff_continuousAt.2 fun a ↦ ?_
      have hcont : ContinuousOn (r i) (U a) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (hθc a _).congr fun y ↦ (hrU a y i).symm
      exact (hU a).continuousOn_iff.mp hcont (hxU a)
    let m (k : ι) (i : Fin n) := (P k a₀).rootMultiplicity (r i a₀)
    have hm (k : ι) (i : Fin n) (x : X) : (P k x).rootMultiplicity (r i x) = m k i := by
      have hmult : IsLocallyConstant fun y ↦ (P k y).rootMultiplicity (r i y) := by
        refine (IsLocallyConstant.iff_eventually_eq _).2 fun a ↦ ?_
        filter_upwards [(hU a).mem_nhds (hxU a)] with y hy
        rw [hrU a ⟨y, hy⟩ i, hrU a ⟨a, hxU a⟩ i, hθmult, hθmult]
      exact hmult.apply_eq_of_preconnectedSpace x a₀
    exact ⟨n, hc, r, m, hrc, hrmono, hrrange, hm, hrU⟩

end TauCeti

namespace Polynomial

variable {B : Type*} [TopologicalSpace B] {ι : Type*} [Fintype ι] {F : ι → B → ℝ[X]}
  {d : ι → ℕ}

/-- **Family matching lemma for real polynomials.** Let `F k x` be real polynomials of degree
`d k` near `x₀`, for `k` in a finite index type, whose coefficients of index at most `d k` are
continuous at `x₀`. Suppose that near `x₀` no member has more distinct complex roots than at `x₀`,
and that the degree of the gcd of every pair of distinct members is the same as at `x₀`. Then for
`x` near `x₀` there is a single bijection `e` from the distinct complex roots of all the `F k x₀`
onto those of all the `F k x` that moves each root by less than `ε` and preserves its multiplicity
in every member. -/
theorem eventually_exists_bijOn_biUnion_aroots_toFinset {x₀ : B}
    (hF : ∀ k, ∀ i ≤ d k, ContinuousAt (fun x => (F k x).coeff i) x₀)
    (hdeg : ∀ k, ∀ᶠ x in 𝓝 x₀, (F k x).degree = d k)
    (hcard : ∀ k, ∀ᶠ x in 𝓝 x₀,
      ((F k x).aroots ℂ).toFinset.card ≤ ((F k x₀).aroots ℂ).toFinset.card)
    (hgcd : Pairwise fun k l => ∀ᶠ x in 𝓝 x₀, (EuclideanDomain.gcd (F k x) (F l x)).natDegree =
      (EuclideanDomain.gcd (F k x₀) (F l x₀)).natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ e : ℂ → ℂ,
      Set.BijOn e (Finset.univ.biUnion fun k => ((F k x₀).aroots ℂ).toFinset)
        (Finset.univ.biUnion fun k => ((F k x).aroots ℂ).toFinset) ∧
      ∀ z ∈ Finset.univ.biUnion (fun k => ((F k x₀).aroots ℂ).toFinset), ‖e z - z‖ < ε ∧
        ∀ k, ((F k x).map (algebraMap ℝ ℂ)).rootMultiplicity (e z) =
          ((F k x₀).map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  first
  | simp only [aroots_def] at hcard ⊢
    refine eventually_exists_bijOn_biUnion_roots_toFinset (fun k i hi => ?_)
      (fun k => (hdeg k).mono fun x hx => by rw [degree_map, hx]) hcard
      (fun k l hkl => (hgcd hkl).mono fun x hx => by rw [gcd_map, gcd_map, natDegree_map,
        natDegree_map, hx]) hε
    simpa only [coeff_map, Complex.coe_algebraMap, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.comp (hF k i hi)

/-- **Distinct complex roots of the product of a family.** Under the hypotheses of the family
matching lemma for real polynomials, the product of the members has, near `x₀`, as many distinct
complex roots as at `x₀`. -/
theorem eventually_card_aroots_prod_eq {x₀ : B}
    (hF : ∀ k, ∀ i ≤ d k, ContinuousAt (fun x => (F k x).coeff i) x₀)
    (hdeg : ∀ k, ∀ᶠ x in 𝓝 x₀, (F k x).degree = d k)
    (hcard : ∀ k, ∀ᶠ x in 𝓝 x₀,
      ((F k x).aroots ℂ).toFinset.card ≤ ((F k x₀).aroots ℂ).toFinset.card)
    (hgcd : Pairwise fun k l => ∀ᶠ x in 𝓝 x₀, (EuclideanDomain.gcd (F k x) (F l x)).natDegree =
      (EuclideanDomain.gcd (F k x₀) (F l x₀)).natDegree) :
    ∀ᶠ x in 𝓝 x₀,
      ((∏ k, F k x).aroots ℂ).toFinset.card = ((∏ k, F k x₀).aroots ℂ).toFinset.card := by
  first
  | have hne {x : B} (hx : ∀ k, (F k x).degree = d k) (k : ι) (_ : k ∈ Finset.univ) :
        (F k x).map (algebraMap ℝ ℂ) ≠ 0 := by
      rw [Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective]
      rintro h
      simpa [h] using hx k
    filter_upwards [eventually_exists_bijOn_biUnion_aroots_toFinset hF hdeg hcard hgcd one_pos,
      eventually_all.2 hdeg] with x ⟨e, he, _⟩ hx
    rw [aroots_prod_toFinset _ _ (hne hx),
      aroots_prod_toFinset _ _ (hne fun k => (hdeg k).self_of_nhds)]
    exact (Finset.card_nbij e he.mapsTo he.injOn he.surjOn).symm

/-- **Family matching lemma for real polynomials, gcd form.** Let `F k x` be real polynomials of
degree `d k` near `x₀`, for `k` in a finite index type, whose coefficients of index at most `d k`
are continuous at `x₀`. Suppose that near `x₀` the degree of the gcd of each member with its
derivative, and the degree of the gcd of every pair of distinct members, are the same as at
`x₀`. Then for `x` near `x₀` there is a single bijection `e` from the distinct complex roots of
all the `F k x₀` onto those of all the `F k x` that moves each root by less than `ε` and preserves
its multiplicity in every member. -/
theorem eventually_exists_bijOn_biUnion_aroots_toFinset_of_natDegree_gcd_derivative {x₀ : B}
    (hF : ∀ k, ∀ i ≤ d k, ContinuousAt (fun x => (F k x).coeff i) x₀)
    (hdeg : ∀ k, ∀ᶠ x in 𝓝 x₀, (F k x).degree = d k)
    (hder : ∀ k, ∀ᶠ x in 𝓝 x₀,
      (EuclideanDomain.gcd (F k x) (F k x).derivative).natDegree =
        (EuclideanDomain.gcd (F k x₀) (F k x₀).derivative).natDegree)
    (hgcd : Pairwise fun k l => ∀ᶠ x in 𝓝 x₀, (EuclideanDomain.gcd (F k x) (F l x)).natDegree =
      (EuclideanDomain.gcd (F k x₀) (F l x₀)).natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ e : ℂ → ℂ,
      Set.BijOn e (Finset.univ.biUnion fun k => ((F k x₀).aroots ℂ).toFinset)
        (Finset.univ.biUnion fun k => ((F k x).aroots ℂ).toFinset) ∧
      ∀ z ∈ Finset.univ.biUnion (fun k => ((F k x₀).aroots ℂ).toFinset), ‖e z - z‖ < ε ∧
        ∀ k, ((F k x).map (algebraMap ℝ ℂ)).rootMultiplicity (e z) =
          ((F k x₀).map (algebraMap ℝ ℂ)).rootMultiplicity z :=
  eventually_exists_bijOn_biUnion_aroots_toFinset hF hdeg
    (fun k => (eventually_card_aroots_toFinset_eq_of_natDegree_gcd_derivative (K := ℂ) (hdeg k)
      (hder k)).mono fun _ hx => hx.le) hgcd hε

omit [Fintype ι] in
/-- **Common ordered real roots.** Let `F k x` be real polynomials of degree `d k`, for `k` in a
finite index type, whose coefficients depend continuously on a parameter in a nonempty
preconnected space. Suppose that the number of distinct complex roots of each member is locally
nonincreasing, and the degree of the gcd of every pair of distinct members is locally constant.
Then there are finitely many continuous functions `r x 0 < ⋯ < r x (n - 1)` whose values at each
`x` are exactly the real roots of the members `F k x` together, and the multiplicity of `r x i` as
a root of each member `F k x` does not depend on `x`. -/
theorem exists_continuous_ordered_common_roots_of_preconnectedSpace [Finite ι]
    [PreconnectedSpace B] [Nonempty B] (hF : ∀ k, ∀ i ≤ d k, Continuous (fun x => (F k x).coeff i))
    (hdeg : ∀ k x, (F k x).degree = d k)
    (hcard : ∀ k x₀, ∀ᶠ x in 𝓝 x₀,
      ((F k x).aroots ℂ).toFinset.card ≤ ((F k x₀).aroots ℂ).toFinset.card)
    (hgcd : Pairwise fun k l => ∀ x₀, ∀ᶠ x in 𝓝 x₀,
      (EuclideanDomain.gcd (F k x) (F l x)).natDegree =
        (EuclideanDomain.gcd (F k x₀) (F l x₀)).natDegree) :
    ∃ n : ℕ, ∃ r : B → Fin n → ℝ,
      (∀ i, Continuous (fun x => r x i)) ∧ (∀ x, StrictMono (r x)) ∧
      (∀ x t, (∃ k, (F k x).IsRoot t) ↔ ∃ i, r x i = t) ∧
      (∀ k i x y, (F k x).rootMultiplicity (r x i) = (F k y).rootMultiplicity (r y i)) := by
  first
  | cases nonempty_fintype ι
    have hne (k : ι) (x : B) : F k x ≠ 0 := by
      rintro h
      simpa [h] using hdeg k x
    -- every coefficient of every member, not only those up to its degree, is continuous
    have hF' (k : ι) (i : ℕ) : Continuous fun x => (F k x).coeff i := by
      by_cases hi : i ≤ d k
      · exact hF k i hi
      · refine continuous_const.congr fun x => (coeff_eq_zero_of_degree_lt ?_).symm
        rw [hdeg k x]
        exact_mod_cast Nat.lt_of_not_le hi
    -- the results on ordered real roots apply to the product of the members
    obtain ⟨n, r, hrc, hrm, hroots, hmult⟩ :=
      exists_continuous_ordered_roots_of_preconnectedSpace (F := fun x => ∏ k, F k x)
        (d := ∑ k, d k)
        (fun i _ => continuous_iff_continuousAt.2 fun x =>
          continuousAt_coeff_prod _ (fun k _ i _ => (hF' k i).continuousAt))
        (fun x => by rw [degree_prod, Nat.cast_sum]; exact Finset.sum_congr rfl fun k _ => hdeg k x)
        (fun x₀ => (eventually_card_aroots_prod_eq (fun k i hi => (hF k i hi).continuousAt)
          (fun k => Eventually.of_forall (hdeg k)) (fun k => hcard k x₀)
          fun k l hkl => hgcd hkl x₀).mono fun x hx => hx.le)
    have hroot (x : B) (t : ℝ) : (∃ k, (F k x).IsRoot t) ↔ ∃ i, r x i = t := by
      rw [← hroots x t, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
      simp only [Finset.mem_univ, true_and, IsRoot.def]
    exact ⟨n, r, hrc, hrm, hroot, fun k i =>
      TauCeti.Polynomial.rootMultiplicity_eq_of_prod Finset.univ
        (fun k _ j hj => hF k j hj)
        (fun k _ x => (natDegree_eq_of_degree_eq_some (hdeg k x)).le)
        (hrc i) (fun k _ => hne k) (hmult i) k (Finset.mem_univ k)⟩

omit [Fintype ι] in
/-- **Common ordered real roots, gcd form.** Let `F k x` be real polynomials of degree `d k`, for
`k` in a finite index type, whose coefficients depend continuously on a parameter in a nonempty
preconnected space. Suppose that the degree of the gcd of each member with its derivative, and
the degree of the gcd of every pair of distinct members, are locally constant. Then there are
finitely many continuous functions `r x 0 < ⋯ < r x (n - 1)` whose values at each `x` are exactly
the real roots of the members `F k x` together, and the multiplicity of `r x i` as a root of each
member `F k x` does not depend on `x`. -/
theorem exists_continuous_ordered_common_roots_of_natDegree_gcd_derivative
    [Finite ι] [PreconnectedSpace B] [Nonempty B]
    (hF : ∀ k, ∀ i ≤ d k, Continuous (fun x => (F k x).coeff i))
    (hdeg : ∀ k x, (F k x).degree = d k)
    (hder : ∀ k x₀, ∀ᶠ x in 𝓝 x₀,
      (EuclideanDomain.gcd (F k x) (F k x).derivative).natDegree =
        (EuclideanDomain.gcd (F k x₀) (F k x₀).derivative).natDegree)
    (hgcd : Pairwise fun k l => ∀ x₀, ∀ᶠ x in 𝓝 x₀,
      (EuclideanDomain.gcd (F k x) (F l x)).natDegree =
        (EuclideanDomain.gcd (F k x₀) (F l x₀)).natDegree) :
    ∃ n : ℕ, ∃ r : B → Fin n → ℝ,
      (∀ i, Continuous (fun x => r x i)) ∧ (∀ x, StrictMono (r x)) ∧
      (∀ x t, (∃ k, (F k x).IsRoot t) ↔ ∃ i, r x i = t) ∧
      (∀ k i x y, (F k x).rootMultiplicity (r x i) = (F k y).rootMultiplicity (r y i)) :=
  exists_continuous_ordered_common_roots_of_preconnectedSpace hF hdeg
    (fun k x₀ => (eventually_card_aroots_toFinset_eq_of_natDegree_gcd_derivative (K := ℂ)
      (Eventually.of_forall (hdeg k)) (hder k x₀)).mono fun _ hx => hx.le) hgcd

end Polynomial
end -- closes the original EOF section from source line 61
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Analysis/Polynomial/RealRoots/Common.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Stack/Sign.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Sign-invariance on the cells of a stack

Let `θ₀ < θ₁ < … < θₖ₋₁` be continuous functions on a preconnected base `X`, and let `f` be a
continuous function on the cylinder `X × ℝ`. If every zero of `f` lies on one of the sections,
then `f` has no zero on any sector, so it is sign-invariant on each sector, because the sectors
are preconnected. If moreover the zeros of `f` are exactly the points of the sections indexed by
some `I`, then `f` vanishes on the sections indexed by `I` and has no zero on the others, so it is
sign-invariant on each section as well.

For a family `P : X → ℝ[X]` of polynomials whose evaluation is jointly continuous, this is the
step of delineability that turns root data into sign data. Suppose either every `P x` is zero, or
none is and the roots of each `P x` are exactly the values `θ i x` for `i ∈ I`. Then
`(x, t) ↦ (P x).eval t` is sign-invariant on every section and every sector of the stack. Only
the location of the roots matters here; their multiplicities do not.

## Main declarations

* `TauCeti.signInvariant_sectionSet`, `TauCeti.signInvariant_sectorSet`: sign-invariance on the
  sections and sectors of a continuous function whose zeros lie on sections.
* `TauCeti.signInvariant_eval_sectionSet`, `TauCeti.signInvariant_eval_sectorSet`: the same for
  the evaluation of a polynomial family whose roots are given by the stack.
* `TauCeti.exists_forall_eq_zero_or_exists_forall_mem_sectorSet`: if whether `0` is a value of
  the stack does not depend on the base point, then either a section vanishes identically or `0`
  lies in one fixed sector.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1.
-/

public section

open Function Polynomial Set

namespace TauCeti

variable {X α R : Type*} {k : ℕ} [TopologicalSpace X] [PreconnectedSpace X]
  [Zero R] [LinearOrder R] [TopologicalSpace R] [OrderTopology R]

/-- Over a preconnected base, a function on the cylinder is sign-invariant on the section of a
continuous function `θ i` of a stack whose sections are disjoint, provided its zeros are exactly
the points of the sections indexed by some set `I`. It vanishes on the section if `i ∈ I`, and is
nowhere zero on it otherwise. -/
theorem signInvariant_sectionSet [TopologicalSpace α] {θ : Fin k → X → α} {f : X × α → R}
    {I : Set (Fin k)} {i : Fin k} (hf : ContinuousOn f (sectionSet θ i))
    (hc : Continuous (θ i)) (hθ : ∀ x, Injective fun i ↦ θ i x)
    (hzero : ∀ z, f z = 0 ↔ ∃ i ∈ I, z ∈ sectionSet θ i) :
    SignInvariant f (sectionSet θ i) := by
  first
  | by_cases hi : i ∈ I
    · exact (signInvariant_const 0).congr fun z hz ↦ ((hzero z).2 ⟨i, hi, hz⟩).symm
    · refine (isPreconnected_sectionSet hc).signInvariant hf fun z hz h ↦ hi ?_
      -- A zero on section `i` lies on a section indexed by `I`, which must be section `i` itself.
      obtain ⟨i', hi', hz'⟩ := (hzero z).1 h
      rwa [← hθ z.1 ((mem_sectionSet.1 hz').trans (mem_sectionSet.1 hz).symm)]

/-- Over a preconnected base, a function on the cylinder whose zeros all lie on sections is
sign-invariant on each sector of a stack of continuous, pointwise strictly ordered real
functions. -/
theorem signInvariant_sectorSet {θ : Fin k → X → ℝ} {f : X × ℝ → R} {j : Fin (k + 1)}
    (hf : ContinuousOn f (sectorSet θ j)) (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (hzero : ∀ z, f z = 0 → ∃ i, z ∈ sectionSet θ i) :
    SignInvariant f (sectorSet θ j) :=
  (isPreconnected_sectorSet hc hθ j).signInvariant hf fun z hz h ↦
    let ⟨i, hi⟩ := hzero z h
    disjoint_left.1 (disjoint_sectionSet_sectorSet θ i j) hi hz

/-- Let `P` be a family of polynomials over a preconnected base, with jointly continuous
evaluation, which is either zero everywhere or nowhere zero. If the roots of each nonzero `P x`
are exactly the values `θ i x` for `i ∈ I`, where the `θ i x` are pointwise distinct, then the
evaluation of `P` is sign-invariant on the section of each continuous `θ i`. -/
theorem signInvariant_eval_sectionSet {K : Type*} [Semiring K] [LinearOrder K]
    [TopologicalSpace K] [OrderTopology K] {θ : Fin k → X → K} {P : X → K[X]}
    {I : Set (Fin k)} {i : Fin k} (hP : Continuous fun z : X × K ↦ (P z.1).eval z.2)
    (hc : Continuous (θ i)) (hθ : ∀ x, Injective fun i ↦ θ i x)
    (hnull : (∀ x, P x = 0) ∨ ∀ x, P x ≠ 0)
    (hroots : ∀ x, P x ≠ 0 → ∀ t, (P x).eval t = 0 ↔ ∃ i ∈ I, θ i x = t) :
    SignInvariant (fun z : X × K ↦ (P z.1).eval z.2) (sectionSet θ i) := by
  first
  | rcases hnull with h | h
    · exact (signInvariant_const 0).congr fun z _ ↦ by simp [h]
    · exact signInvariant_sectionSet hP.continuousOn hc hθ fun z ↦ by
        simpa only [mem_sectionSet] using hroots z.1 (h z.1) z.2

/-- Let `P` be a family of real polynomials over a preconnected base, with jointly continuous
evaluation, which is either zero everywhere or nowhere zero. If every root of each nonzero `P x`
is one of the values `θ i x` of a stack of continuous, pointwise strictly ordered functions, then
the evaluation of `P` is sign-invariant on each sector of the stack. -/
theorem signInvariant_eval_sectorSet {θ : Fin k → X → ℝ} {P : X → ℝ[X]} {j : Fin (k + 1)}
    (hP : Continuous fun z : X × ℝ ↦ (P z.1).eval z.2) (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (hnull : (∀ x, P x = 0) ∨ ∀ x, P x ≠ 0)
    (hroots : ∀ x, P x ≠ 0 → ∀ t, (P x).eval t = 0 → ∃ i, θ i x = t) :
    SignInvariant (fun z : X × ℝ ↦ (P z.1).eval z.2) (sectorSet θ j) := by
  first
  | rcases hnull with h | h
    · exact (signInvariant_const 0).congr fun z _ ↦ by simp [h]
    · exact signInvariant_sectorSet hP.continuousOn hc hθ fun z hz ↦ by
        simpa only [mem_sectionSet] using hroots z.1 (h z.1) z.2 hz

/-- Let `θ` be a stack of continuous, pointwise strictly ordered real functions over a
preconnected base, such that whether `0` is one of the values `θ i x` does not depend on the base
point `x`. Then either one of the `θ i` vanishes identically, or `0` lies in one fixed sector over
every base point. -/
theorem exists_forall_eq_zero_or_exists_forall_mem_sectorSet {θ : Fin k → X → ℝ}
    (hθc : ∀ i, Continuous (θ i)) (hθ : ∀ x, StrictMono fun i ↦ θ i x)
    (h : ∀ x y, (∃ i, θ i x = 0) → ∃ i, θ i y = 0) (x₀ : X) :
    (∃ i, ∀ x, θ i x = 0) ∨ ∃ j, ∀ x, (x, (0 : ℝ)) ∈ sectorSet θ j := by
  first
  | by_cases hz : ∃ i, θ i x₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hz
      -- The zero set of `θ i₀` is closed, and so is its complement: the union of the zero sets
      -- of the other functions of the stack.
      have hcompl : {x | θ i₀ x = 0}ᶜ = ⋃ i ∈ ({i₀}ᶜ : Set (Fin k)), {x | θ i x = 0} := by
        ext y
        simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_singleton_iff, exists_prop]
        refine ⟨fun hy ↦ ?_, fun ⟨i, hii, hi⟩ hy ↦ hii ((hθ y).injective (hi.trans hy.symm))⟩
        obtain ⟨i, hi⟩ := h x₀ y ⟨i₀, hi₀⟩
        exact ⟨i, fun hii ↦ hy (hii ▸ hi), hi⟩
      have hclopen : IsClopen {x | θ i₀ x = 0} := by
        refine ⟨isClosed_eq (hθc i₀) continuous_const, ?_⟩
        rw [← isClosed_compl_iff, hcompl]
        exact (Set.toFinite _).isClosed_biUnion fun i _ ↦ isClosed_eq (hθc i) continuous_const
      exact Or.inl ⟨i₀, fun x ↦ (hclopen.eq_univ ⟨x₀, hi₀⟩).ge (mem_univ x)⟩
    · push Not at hz
      have hne (x : X) (i : Fin k) : θ i x ≠ 0 := fun hx ↦ by
        obtain ⟨i', hi'⟩ := h x x₀ ⟨i, hx⟩
        exact hz i' hi'
      -- No function of the stack changes sign.
      have hsign (i : Fin k) (x : X) : SignType.sign (θ i x) = SignType.sign (θ i x₀) :=
        signInvariant_def.1 (isPreconnected_univ.signInvariant (hθc i).continuousOn
          fun z _ ↦ hne z i) x (mem_univ x) x₀ (mem_univ x₀)
      obtain ⟨j, hj⟩ : ∃ j, (x₀, (0 : ℝ)) ∈ sectorSet θ j := by
        have hmem := (iUnion_sectionSet_union_iUnion_sectorSet (fun x ↦ (hθ x).monotone)).symm ▸
          mem_univ (x₀, (0 : ℝ))
        rcases hmem with hs | hs
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
          exact absurd (mem_sectionSet.1 hi) (hz i)
        · exact mem_iUnion.1 hs
      rw [mem_sectorSet] at hj
      refine Or.inr ⟨j, fun x ↦ mem_sectorSet.2 ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
      · rw [← sign_eq_neg_one_iff, hsign, sign_eq_neg_one_iff]
        exact hj.1 i hi
      · rw [← sign_eq_one_iff, hsign, sign_eq_one_iff]
        exact hj.2 i hi

end TauCeti
end -- closes the original EOF section from source line 45
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Stack/Sign.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Eval/Sign.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-! # Polynomial evaluation signs under ordered embeddings

Mapping coefficients and the evaluation point through a strictly monotone ring homomorphism
preserves the sign of the value. This applies to embeddings into ordered real closures.
Over an ordered commutative ring, rescaling the roots by a nonzero factor `a` and multiplying by
`a ^ natDegree` preserves the sign at the correspondingly rescaled point.
-/

public section

namespace Polynomial

/-- Mapping a polynomial and its evaluation point through a strictly monotone ring homomorphism
preserves its sign. -/
theorem sign_eval_map {R S : Type*} [Semiring R] [LinearOrder R]
    [Semiring S] [Preorder S] [DecidableLT S] (p : R[X]) (f : R →+* S)
    (hf : StrictMono f) (x : R) :
    SignType.sign ((p.map f).eval (f x)) = SignType.sign (p.eval x) := by
  first
  | rw [eval_map_apply]
    exact hf.sign_comp _

/-- **Rescaling preserves signs.** Evaluating `C (a ^ q.natDegree) * q.scaleRoots a` at `f a * z`
multiplies the value of `q` at `z` by the positive square `(f a * f a) ^ q.natDegree`. -/
theorem sign_eval₂_C_pow_mul_scaleRoots {R S : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [CommSemiring S] (f : S →+* R) (q : S[X]) {a : S} (ha : f a ≠ 0)
    (z : R) :
    SignType.sign ((C (a ^ q.natDegree) * q.scaleRoots a).eval₂ f (f a * z)) =
      SignType.sign (q.eval₂ f z) := by
  first
  | simp [eval₂_pow, scaleRoots_eval₂_mul, ← mul_assoc, ← mul_pow, sign_mul, mul_self_pos, ha]

end Polynomial
end -- closes the original EOF section from source line 21
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Eval/Sign.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Rolle.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Polynomial Rolle and mean value

`TauCeti.PolynomialRolle R` states that equal polynomial values at distinct endpoints give
an interior root of the formal derivative. From this explicit hypothesis,
`PolynomialRolle.exists_eval_sub_eq_derivative_eval_mul` derives polynomial mean value; over an
ordered field, `PolynomialRolle.monotoneOn`, `antitoneOn`, `strictMonoOn`, and `strictAntiOn`
derive the corresponding order properties from derivative signs.

Roots of the derivative separate the roots of the polynomial. A field with polynomial Rolle has
characteristic zero (`PolynomialRolle.charZero`), a polynomial is injective on every
order-connected set free of derivative roots (`PolynomialRolle.injOn_eval`), and the number of
roots of `p`, distinct or counted with multiplicity, is at most one more than the corresponding
number for `p.derivative` (`PolynomialRolle.card_roots_toFinset_le_derivative`,
`PolynomialRolle.card_roots_le_derivative`). These are the algebraic counterparts of the
real-analytic root counts in `Mathlib.Analysis.Calculus.LocalExtr.Polynomial`, whose proofs
(by Benjamin Davidson and Yury Kudryashov) they follow with polynomial Rolle in place of Rolle's
theorem for differentiable functions.

`TauCeti.FieldTheory.RealClosure.AbstractRolle` supplies this hypothesis from `IsRealClosed`
as `TauCeti.RealClosure.polynomialRolle_of_isRealClosed`, and exports direct `Polynomial`
versions of the mean value and monotonicity results for real closed ordered fields. Over a
real closed field, the root counts are applied as, for instance,
`polynomialRolle_of_isRealClosed.card_roots_le_derivative`. The `IsRealClosed ℝ` instance
specializes those statements to the real numbers.
-/

public section

open Polynomial Set

namespace TauCeti

/-- Polynomial Rolle: whenever a polynomial takes equal values at `a < b`, its formal
derivative has a root in `Ioo a b`. -/
def PolynomialRolle (R : Type*) [Field R] [LinearOrder R] : Prop :=
  ∀ (p : R[X]) (a b : R), a < b → p.eval a = p.eval b →
    ∃ c ∈ Ioo a b, p.derivative.eval c = 0

variable {R : Type*} [Field R] [LinearOrder R]

/-- Construct the polynomial Rolle property from its quantified statement. -/
theorem PolynomialRolle.of_forall
    (h : ∀ (p : R[X]) (a b : R), a < b → p.eval a = p.eval b →
      ∃ c ∈ Ioo a b, p.derivative.eval c = 0) : PolynomialRolle R := h

/-- Equal polynomial values at distinct endpoints give an interior derivative root. -/
theorem PolynomialRolle.exists_derivative_root (h : PolynomialRolle R) (p : R[X]) {a b : R}
    (hab : a < b) (heq : p.eval a = p.eval b) :
    ∃ c ∈ Ioo a b, p.derivative.eval c = 0 := h p a b hab heq

/-- Polynomial Rolle implies the mean value equality
`p.eval b - p.eval a = p.derivative.eval c * (b - a)` at some point `c ∈ Ioo a b`. -/
theorem PolynomialRolle.exists_eval_sub_eq_derivative_eval_mul
    (h : PolynomialRolle R) (p : R[X]) {a b : R} (hab : a < b) :
    ∃ c ∈ Ioo a b, p.eval b - p.eval a = p.derivative.eval c * (b - a) := by
  first
  | have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    set m := (p.eval b - p.eval a) / (b - a)
    have hm : m * (b - a) = p.eval b - p.eval a := div_mul_cancel₀ _ hba
    obtain ⟨c, hc, hd⟩ := h.exists_derivative_root (p - C m * X) hab (by
      simp only [eval_sub, eval_mul, eval_C, eval_X]
      linear_combination hm)
    have hd' : p.derivative.eval c = m := by simpa [sub_eq_zero] using hd
    exact ⟨c, hc, by rw [hd', hm]⟩

/-- The mean value point for a subinterval lies in the surrounding open interval. -/
private theorem PolynomialRolle.exists_sub_eq (h : PolynomialRolle R) (p : R[X]) {a b u v : R}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) :
    ∃ c ∈ Ioo a b, p.eval v - p.eval u = p.derivative.eval c * (v - u) := by
  first
  | obtain ⟨c, hc, he⟩ := h.exists_eval_sub_eq_derivative_eval_mul p huv
    exact ⟨c, ⟨hu.1.trans_lt hc.1, hc.2.trans_le hv.2⟩, he⟩

/-! ### Root separation by derivative roots -/

/-- A field with polynomial Rolle has characteristic zero: if `(n : R) = 0` for some `n ≥ 1`,
then `X ^ n - X` vanishes at `0` and `1` while its derivative is the constant `-1`. -/
theorem PolynomialRolle.charZero (h : PolynomialRolle R) : CharZero R := by
  first
  | refine charZero_of_inj_zero fun n hn ↦ ?_
    by_contra hn0
    have key (a b : R) (hab : a < b) (ha : a ^ n - a = 0) (hb : b ^ n - b = 0) : False := by
      obtain ⟨c, -, hc⟩ := h.exists_derivative_root (X ^ n - X) hab (by simp [ha, hb])
      simp [derivative_X_pow, hn] at hc
    have h1 : (1 : R) ^ n - 1 = 0 := by simp
    have h0 : (0 : R) ^ n - 0 = 0 := by simp [hn0]
    rcases lt_or_gt_of_ne (zero_ne_one' R) with hlt | hlt
    · exact key 0 1 hlt h0 h1
    · exact key 1 0 hlt h1 h0

/-- Roots of the derivative separate the values of a polynomial: on an order-connected set
containing no root of the derivative, the polynomial is injective. In particular such a set
contains at most one root of the polynomial. -/
theorem PolynomialRolle.injOn_eval (h : PolynomialRolle R) (p : R[X]) {s : Set R}
    (hs : s.OrdConnected) (hd : ∀ x ∈ s, p.derivative.eval x ≠ 0) : InjOn p.eval s := by
  first
  | have key {x y : R} (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) : p.eval x ≠ p.eval y := fun he ↦ by
      obtain ⟨c, hc, hc0⟩ := h.exists_derivative_root p hxy he
      exact hd c (hs.out hx hy (Ioo_subset_Icc_self hc)) hc0
    intro x hx y hy he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key hx hy hlt he
    · exact key hy hx hlt he.symm

/-- Between two consecutive distinct roots of a polynomial lies a root of its derivative that is
not a root of the polynomial, so the number of distinct roots of `p` is at most one more than the
number of distinct roots of `p.derivative` that are not roots of `p`. -/
theorem PolynomialRolle.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ
    (h : PolynomialRolle R) (p : R[X]) :
    p.roots.toFinset.card ≤ (p.derivative.roots.toFinset \ p.roots.toFinset).card + 1 := by
  first
  | have := h.charZero
    rcases eq_or_ne p.derivative 0 with hp' | hp'
    · rw [eq_C_of_derivative_eq_zero hp']
      simp
    have hp : p ≠ 0 := ne_of_apply_ne derivative (by rwa [derivative_zero])
    refine Finset.card_le_sdiff_of_interleaved fun x hx y hy hxy hxy' ↦ ?_
    rw [Multiset.mem_toFinset, mem_roots hp] at hx hy
    obtain ⟨z, hz, hz0⟩ := h.exists_derivative_root p hxy (hx.trans hy.symm)
    exact ⟨z, by rwa [Multiset.mem_toFinset, mem_roots hp', IsRoot], hz⟩

/-- The number of distinct roots of a polynomial is at most one more than the number of distinct
roots of its derivative. -/
theorem PolynomialRolle.card_roots_toFinset_le_derivative (h : PolynomialRolle R) (p : R[X]) :
    p.roots.toFinset.card ≤ p.derivative.roots.toFinset.card + 1 :=
  (h.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ p).trans <| by
    grw [Finset.sdiff_subset]

/-- The number of roots of a polynomial counted with multiplicity is at most one more than the
number of roots of its derivative counted with multiplicity. -/
theorem PolynomialRolle.card_roots_le_derivative (h : PolynomialRolle R) (p : R[X]) :
    Multiset.card p.roots ≤ Multiset.card p.derivative.roots + 1 := by
  first
  | have := h.charZero
    -- A root of multiplicity `m` of `p` is a root of multiplicity at least `m - 1` of `p'`; the
    -- remaining one per distinct root is paid for by the roots of `p'` that are not roots of `p`.
    calc
      Multiset.card p.roots = ∑ x ∈ p.roots.toFinset, p.roots.count x :=
        (Multiset.toFinset_sum_count_eq _).symm
      _ = ∑ x ∈ p.roots.toFinset, (p.roots.count x - 1 + 1) :=
        (Finset.sum_congr rfl fun _ hx ↦ tsub_add_cancel_of_le <|
          Nat.succ_le_iff.2 <| Multiset.count_pos.2 <| Multiset.mem_toFinset.1 hx).symm
      _ = (∑ x ∈ p.roots.toFinset, (p.rootMultiplicity x - 1)) + p.roots.toFinset.card := by
        simp only [Finset.sum_add_distrib, Finset.card_eq_sum_ones, count_roots]
      _ ≤ (∑ x ∈ p.roots.toFinset, p.derivative.rootMultiplicity x) +
            ((p.derivative.roots.toFinset \ p.roots.toFinset).card + 1) :=
        add_le_add
          (Finset.sum_le_sum fun _ _ ↦ rootMultiplicity_sub_one_le_derivative_rootMultiplicity _ _)
          (h.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ p)
      _ ≤ (∑ x ∈ p.roots.toFinset, p.derivative.roots.count x) +
            ((∑ x ∈ p.derivative.roots.toFinset \ p.roots.toFinset,
              p.derivative.roots.count x) + 1) := by
        simp only [← count_roots, Finset.card_eq_sum_ones]
        gcongr with x hx
        rw [Nat.succ_le_iff, Multiset.count_pos, ← Multiset.mem_toFinset]
        exact (Finset.mem_sdiff.1 hx).1
      _ = Multiset.card p.derivative.roots + 1 := by
        rw [← add_assoc, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union,
          ← Multiset.toFinset_sum_count_eq, ← Finset.sum_subset Finset.subset_union_right]
        intro x _ hx₂
        simpa only [Multiset.mem_toFinset, Multiset.count_eq_zero] using hx₂

/-- For a polynomial over a commutative ring `F` with an algebra map to `R`, the number of its
roots in `R` is at most one more than the number of roots in `R` of its derivative. -/
theorem PolynomialRolle.card_rootSet_le_derivative (h : PolynomialRolle R) {F : Type*}
    [CommRing F] [Algebra F R] (p : F[X]) :
    Fintype.card (p.rootSet R) ≤ Fintype.card (p.derivative.rootSet R) + 1 := by
  first
  | classical
    simpa only [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe, derivative_map] using
      h.card_roots_toFinset_le_derivative (p.map (algebraMap F R))

variable [IsStrictOrderedRing R]

/-- Polynomial Rolle implies monotonicity where the derivative is nonnegative. -/
theorem PolynomialRolle.monotoneOn (h : PolynomialRolle R) (p : R[X]) {a b : R}
    (hd : ∀ x ∈ Ioo a b, 0 ≤ p.derivative.eval x) : MonotoneOn p.eval (Icc a b) := by
  first
  | intro u hu v hv huv
    rcases huv.eq_or_lt with rfl | huv
    · exact le_rfl
    obtain ⟨c, hc, he⟩ := h.exists_sub_eq p hu hv huv
    rw [← sub_nonneg, he]
    exact mul_nonneg (hd c hc) (sub_pos.mpr huv).le

/-- Polynomial Rolle implies antitonicity where the derivative is nonpositive. -/
theorem PolynomialRolle.antitoneOn (h : PolynomialRolle R) (p : R[X]) {a b : R}
    (hd : ∀ x ∈ Ioo a b, p.derivative.eval x ≤ 0) : AntitoneOn p.eval (Icc a b) := by
  first
  | intro u hu v hv huv
    rcases huv.eq_or_lt with rfl | huv
    · exact le_rfl
    obtain ⟨c, hc, he⟩ := h.exists_sub_eq p hu hv huv
    rw [← sub_nonpos, he]
    exact mul_nonpos_of_nonpos_of_nonneg (hd c hc) (sub_pos.mpr huv).le

/-- Strict positivity of the derivative gives strict monotonicity. -/
theorem PolynomialRolle.strictMonoOn (h : PolynomialRolle R) (p : R[X]) {a b : R}
    (hd : ∀ x ∈ Ioo a b, 0 < p.derivative.eval x) : StrictMonoOn p.eval (Icc a b) := by
  first
  | intro u hu v hv huv
    obtain ⟨c, hc, he⟩ := h.exists_sub_eq p hu hv huv
    rw [← sub_pos, he]
    exact mul_pos (hd c hc) (sub_pos.mpr huv)

/-- Strict negativity of the derivative gives strict antitonicity. -/
theorem PolynomialRolle.strictAntiOn (h : PolynomialRolle R) (p : R[X]) {a b : R}
    (hd : ∀ x ∈ Ioo a b, p.derivative.eval x < 0) : StrictAntiOn p.eval (Icc a b) := by
  first
  | intro u hu v hv huv
    obtain ⟨c, hc, he⟩ := h.exists_sub_eq p hu hv huv
    rw [← sub_neg, he]
    exact mul_neg_of_neg_of_pos (hd c hc) (sub_pos.mpr huv)

end TauCeti
end -- closes the original EOF section from source line 39
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Rolle.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Thom/Basic.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Thom sign conditions from polynomial Rolle

Sign conditions on all formal derivatives are order-convex. Consequently a
nonzero polynomial has no root between two distinct points at which all its
derivatives have the same signs, and the signs of the positive-order derivatives
distinguish roots of a nonzero polynomial, including multiple roots. No
squarefreeness assumption is needed.
The finite Thom encoding records derivatives 1 through `natDegree`. The encoding of an
iterated derivative is a restriction of the encoding of `p`, and strictly monotone ring
embeddings preserve encodings. Negating or scaling `p` negates or scales its derivative signs,
and an affine substitution `X ↦ a X + b` multiplies the sign of the `k`th derivative by
`sign a ^ k` and moves the point to `a x + b`. The last
differing derivative sign and the next common sign determine the order of two points.
The only extra premise on the ordered field is polynomial Rolle, supplied by
`TauCeti.RealClosure.polynomialRolle_of_isRealClosed` over every real closed ordered field.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Propositions 2.27 and 2.28 (Thom's lemma and root encodings).
-/

public section

open TauCeti (PolynomialRolle)

open Polynomial SignType Set

namespace Polynomial

section Basic

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The sign of the `k`th formal derivative at `x`, including order zero. -/
noncomputable def derivativeSign (p : R[X]) (x : R) (k : ℕ) : SignType :=
  sign ((derivative^[k] p).eval x)

/-- Derivative signs are signs of evaluations of iterated formal derivatives. -/
theorem derivativeSign_def (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign p x k = sign ((derivative^[k] p).eval x) := (rfl)

@[grind =]
theorem derivativeSign_eq_one_iff (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign p x k = 1 ↔ 0 < (derivative^[k] p).eval x := by
  first
  | rw [derivativeSign_def, sign_eq_one_iff]

@[grind =]
theorem derivativeSign_eq_neg_one_iff (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign p x k = -1 ↔ (derivative^[k] p).eval x < 0 := by
  first
  | rw [derivativeSign_def, sign_eq_neg_one_iff]

@[simp, grind =]
theorem derivativeSign_eq_zero_iff (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign p x k = 0 ↔ (derivative^[k] p).eval x = 0 := by
  first
  | rw [derivativeSign_def, sign_eq_zero_iff]

theorem derivativeSign_ne_zero (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign p x k ≠ 0 ↔ (derivative^[k] p).eval x ≠ 0 :=
  not_congr (derivativeSign_eq_zero_iff p x k)

@[simp, grind =]
theorem derivativeSign_zero (x : R) (k : ℕ) : derivativeSign (0 : R[X]) x k = 0 := by
  first
  | simp [derivativeSign_def]

@[simp, grind =]
theorem derivativeSign_index_zero (p : R[X]) (x : R) :
    derivativeSign p x 0 = sign (p.eval x) := by
  first
  | simp [derivativeSign_def]

@[simp, grind =]
theorem derivativeSign_eq_zero (p : R[X]) (x : R) {k : ℕ} (hk : p.natDegree < k) :
    derivativeSign p x k = 0 := by
  first
  | simp [derivativeSign_def, iterate_derivative_eq_zero hk]

/-- Agreement of derivative signs from order `n` through a degree bound extends to every order
at least `n`, since higher derivatives vanish. -/
theorem _root_.TauCeti.derivativeSign_eq_of_forall_le {p : R[X]} {a b : R} {n d k : ℕ}
    (hd : p.natDegree ≤ d)
    (h : ∀ j, n ≤ j → j ≤ d → derivativeSign p a j = derivativeSign p b j)
    (hk : n ≤ k) : derivativeSign p a k = derivativeSign p b k := by
  first
  | by_cases hkd : k ≤ d
    · exact h k hk hkd
    · simp [derivativeSign_eq_zero p _ (lt_of_le_of_lt hd (Nat.lt_of_not_ge hkd))]

@[simp, grind =]
theorem derivativeSign_C (a x : R) (k : ℕ) :
    derivativeSign (C a) x k = if k = 0 then sign a else 0 := by
  first
  | cases k with
    | zero => simp [derivativeSign_def]
    | succ k => simp

/-- Taking one derivative advances the derivative-sign index by one. -/
@[simp, grind =]
theorem derivativeSign_derivative (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign p.derivative x k = derivativeSign p x (k + 1) := by
  first
  | simp only [derivativeSign_def, Function.iterate_succ_apply]

/-- Prepending `0` to the derivative signs of orders `1, …, d` at a root gives the derivative signs
of orders `0, …, d`. -/
theorem cons_zero_derivativeSign_succ_eq {p : R[X]}
    (d : ℕ) {x : R} (hx : p.eval x = 0) :
    (Fin.cons 0 (fun j : Fin d => derivativeSign p x (j.val + 1)) : Fin (d + 1) → SignType) =
      fun i => derivativeSign p x i.val := by
  first
  | ext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [hx]

/-- Shifting the polynomial shifts the derivative index. -/
@[simp, grind =]
theorem derivativeSign_iterate_derivative (p : R[X]) (x : R) (i j : ℕ) :
    derivativeSign (derivative^[i] p) x j = derivativeSign p x (j + i) := by
  first
  | simp only [derivativeSign_def, Function.iterate_add_apply]

/-- The usual finite Thom encoding retains derivatives 1 through the degree. -/
noncomputable def thomEncoding (p : R[X]) (x : R) : Fin p.natDegree → SignType :=
  fun i => derivativeSign p x (i.val + 1)

/-- Coordinate `i` records the sign of derivative `i + 1`. -/
@[simp, grind =]
theorem thomEncoding_apply (p : R[X]) (x : R) (i : Fin p.natDegree) :
    thomEncoding p x i = derivativeSign p x (i.val + 1) := (rfl)

/-- A finite Thom word consists of the signs of derivatives 1 through the degree. -/
theorem thomEncoding_def (p : R[X]) (x : R) :
    thomEncoding p x = fun i => sign ((derivative^[i.val + 1] p).eval x) := by
  first
  | funext i
    rw [thomEncoding_apply, derivativeSign_def]

private theorem derivativeSign_tail (p : R[X]) {a b : R} {n : ℕ}
    (h : ∀ i : Fin p.natDegree, n < i.val + 1 → thomEncoding p a i = thomEncoding p b i)
    (k : ℕ) (hk : n < k) : derivativeSign p a k = derivativeSign p b k := by
  first
  | refine TauCeti.derivativeSign_eq_of_forall_le (n := n + 1) le_rfl ?_ hk
    intro j hj hjd
    have hjpos : 1 ≤ j := by omega
    have he := h ⟨j - 1, by omega⟩
      (by simpa only [Fin.val_mk, Nat.sub_add_cancel hjpos] using Nat.lt_of_succ_le hj)
    simpa only [thomEncoding_apply, Nat.sub_add_cancel hjpos] using he

/-- Finite Thom encodings agree exactly when all positive-order derivative signs agree. -/
theorem thomEncoding_eq_iff (p : R[X]) (a b : R) :
    thomEncoding p a = thomEncoding p b ↔
      ∀ k, 0 < k → derivativeSign p a k = derivativeSign p b k := by
  first
  | constructor
    · intro h
      exact derivativeSign_tail p (fun i _ => congrFun h i)
    · intro h
      funext i
      simp only [thomEncoding_apply]
      exact h (i.val + 1) (Nat.succ_pos _)

/-- At and above the degree the derivative is constant, so its sign is
independent of the point. -/
theorem derivativeSign_const (p : R[X]) (a b : R) {k : ℕ} (hk : p.natDegree ≤ k) :
    derivativeSign p a k = derivativeSign p b k := by
  first
  | have hd : (derivative^[k] p).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative p k).trans (by omega))
    simp only [derivativeSign_def]
    rw [eq_C_of_natDegree_eq_zero hd]
    simp

/-- A differing finite Thom coordinate lies below the top derivative,
so a next coordinate exists. -/
theorem thomEncoding_succ_lt_natDegree (p : R[X]) {a b : R} {i : Fin p.natDegree}
    (hne : thomEncoding p a i ≠ thomEncoding p b i) : i.val + 1 < p.natDegree := by
  first
  | by_contra! hi
    simp only [thomEncoding_apply] at hne
    exact hne (derivativeSign_const p a b hi)

/-- **Restriction to a derivative.** Coordinate `i` of the Thom encoding of the `k`th derivative
is coordinate `i + k` of the Thom encoding of `p`. -/
theorem thomEncoding_iterate_derivative_apply (p : R[X]) (x : R) (k : ℕ)
    (i : Fin (derivative^[k] p).natDegree) :
    thomEncoding (derivative^[k] p) x i =
      thomEncoding p x ⟨i.val + k, by have := natDegree_iterate_derivative p k; omega⟩ := by
  first
  | simp only [thomEncoding_apply, derivativeSign_iterate_derivative, Nat.add_right_comm]

/-- Coordinate `i` of the Thom encoding of `p'` is coordinate `i + 1` of that of `p`. -/
theorem thomEncoding_derivative_apply (p : R[X]) (x : R) (i : Fin p.derivative.natDegree) :
    thomEncoding p.derivative x i =
      thomEncoding p x ⟨i.val + 1, by have := natDegree_derivative_le p; omega⟩ := by
  first
  | simp only [thomEncoding_apply, derivativeSign_derivative]

/-- Two points have the same Thom encoding for `p` exactly when the signs of the derivatives of
orders `1, …, k` agree and the Thom encodings for the `k`th derivative agree. -/
theorem thomEncoding_eq_iff_iterate_derivative (p : R[X]) (a b : R) (k : ℕ) :
    thomEncoding p a = thomEncoding p b ↔
      (∀ j, 0 < j → j ≤ k → derivativeSign p a j = derivativeSign p b j) ∧
        thomEncoding (derivative^[k] p) a = thomEncoding (derivative^[k] p) b := by
  first
  | simp only [thomEncoding_eq_iff, derivativeSign_iterate_derivative]
    constructor
    · exact fun h ↦ ⟨fun j hj _ ↦ h j hj, fun j hj ↦ h (j + k) (by omega)⟩
    · rintro ⟨hlow, hhigh⟩ j hj
      by_cases hjk : j ≤ k
      · exact hlow j hj hjk
      · simpa only [Nat.sub_add_cancel (by omega : k ≤ j)] using hhigh (j - k) (by omega)

/-- Two points have the same Thom encoding for `p` exactly when `p'` has the same sign at both
and they have the same Thom encoding for `p'`. -/
theorem thomEncoding_eq_iff_derivative (p : R[X]) (a b : R) :
    thomEncoding p a = thomEncoding p b ↔
      derivativeSign p a 1 = derivativeSign p b 1 ∧
        thomEncoding p.derivative a = thomEncoding p.derivative b := by
  first
  | rw [thomEncoding_eq_iff_iterate_derivative p a b 1, Function.iterate_one]
    refine and_congr_left' ⟨fun h ↦ h 1 one_pos le_rfl, fun h j hj hj1 ↦ ?_⟩
    rwa [le_antisymm hj1 hj]

section Map

variable {S : Type*} [Semiring S] [LinearOrder S]

omit [LinearOrder R] in
/-- Mapping an iterated derivative and taking its sign gives the derivative sign of the mapped
polynomial. -/
theorem _root_.TauCeti.sign_eval_map_iterate_derivative {p : R[X]} {f : R →+* S}
    (x : S) (k : ℕ) :
    sign (((derivative^[k] p).map f).eval x) = derivativeSign (p.map f) x k := by
  first
  | rw [derivativeSign_def, iterate_derivative_map]

/-- Strictly monotone ring embeddings preserve the signs of all derivatives. -/
@[simp]
theorem derivativeSign_map (p : R[X]) (f : R →+* S) (hf : StrictMono f) (x : R) (k : ℕ) :
    derivativeSign (p.map f) (f x) k = derivativeSign p x k := by
  first
  | rw [derivativeSign_def, derivativeSign_def, iterate_derivative_map]
    exact sign_eval_map _ f hf x

/-- Strictly monotone ring embeddings preserve Thom encodings. The two encodings are words of
the same length, since injective maps preserve the degree. -/
theorem thomEncoding_map (p : R[X]) (f : R →+* S) (hf : StrictMono f) (x : R) :
    thomEncoding (p.map f) (f x) =
      thomEncoding p x ∘ Fin.cast (natDegree_map_eq_of_injective hf.injective p) := by
  first
  | funext i
    simp [hf]

end Map

end Basic

section Neg

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Negating the polynomial negates every derivative sign. -/
@[simp, grind =]
theorem derivativeSign_neg (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign (-p) x k = -derivativeSign p x k := by
  first
  | rw [derivativeSign_def, derivativeSign_def, iterate_derivative_neg, eval_neg, Left.sign_neg]

/-- Negating the polynomial negates its Thom encoding. -/
theorem thomEncoding_neg (p : R[X]) (x : R) :
    thomEncoding (-p) x = -(thomEncoding p x ∘ Fin.cast (natDegree_neg p)) := by
  first
  | funext i
    simp

end Neg

section Scale

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Scaling the polynomial by `c` multiplies every derivative sign by `sign c`. -/
@[simp, grind =]
theorem derivativeSign_C_mul (c : R) (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign (C c * p) x k = sign c * derivativeSign p x k := by
  first
  | rw [derivativeSign_def, derivativeSign_def, iterate_derivative_C_mul, eval_C_mul, sign_mul]

/-- Scaling the polynomial by a nonzero `c` multiplies its Thom encoding by `sign c`. -/
theorem thomEncoding_C_mul {c : R} (hc : c ≠ 0) (p : R[X]) (x : R) :
    thomEncoding (C c * p) x =
      fun i ↦ sign c * thomEncoding p x (Fin.cast (natDegree_C_mul hc) i) := by
  first
  | funext i
    simp

end Scale

section Affine

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Affine change of variable.** The `k`th derivative sign of `p (a X + b)` at `x` is the `k`th
derivative sign of `p` at `a x + b`, multiplied by `sign a ^ k`. -/
@[simp, grind =]
theorem derivativeSign_comp_C_mul_X_add_C (p : R[X]) (a b x : R) (k : ℕ) :
    derivativeSign (p.comp (C a * X + C b)) x k = sign a ^ k * derivativeSign p (a * x + b) k := by
  first
  | rw [derivativeSign_def, derivativeSign_def, iterate_derivative_comp_C_mul_X_add_C, eval_mul,
      eval_C, eval_comp, sign_mul, sign_pow]
    simp

/-- **Affine change of variable.** Coordinate `i` of the Thom encoding of `p (a X + b)` at `x`,
for `a ≠ 0`, is coordinate `i` of the Thom encoding of `p` at `a x + b`, multiplied by
`sign a ^ (i + 1)`. -/
theorem thomEncoding_comp_C_mul_X_add_C {a : R} (ha : a ≠ 0) (b : R) (p : R[X]) (x : R) :
    thomEncoding (p.comp (C a * X + C b)) x = fun i ↦
      sign a ^ (i.val + 1) *
        thomEncoding p (a * x + b) (Fin.cast (natDegree_comp_C_mul_X_add_C ha b p) i) := by
  first
  | funext i
    simp

end Affine

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem sign_between_aux (hrolle : PolynomialRolle R) (n : ℕ) (p : R[X])
    (hn : derivative^[n] p = 0) {a b x : R} (hx : x ∈ Icc a b)
    (h : ∀ k, derivativeSign p a k = derivativeSign p b k) :
    sign (p.eval x) = sign (p.eval a) := by
  first
  | have hab := hx.1.trans hx.2
    induction n generalizing p x with
    | zero =>
      have hp : p = 0 := by simpa only [Function.iterate_zero_apply] using hn
      simp [hp]
    | succ n ih =>
      have hd : derivative^[n] p.derivative = 0 := by
        simpa only [Function.iterate_succ_apply] using hn
      have hs : ∀ k, derivativeSign p.derivative a k = derivativeSign p.derivative b k := by
        intro k
        simpa only [derivativeSign_derivative] using h (k + 1)
      have hd_sign (y : R) (hy : y ∈ Icc a b) :
          sign (p.derivative.eval y) = sign (p.derivative.eval a) := ih p.derivative hd hy hs
      have h0 : sign (p.eval a) = sign (p.eval b) := by
        simpa only [derivativeSign_index_zero] using h 0
      rcases le_total 0 (p.derivative.eval a) with hp | hp
      · have hm : MonotoneOn p.eval (Icc a b) :=
          hrolle.monotoneOn p (by
              intro y hy
              rw [← sign_nonneg_iff, hd_sign y ⟨hy.1.le, hy.2.le⟩]
              exact sign_nonneg_iff.mpr hp)
        exact le_antisymm ((sign.monotone (hm hx ⟨hab, le_rfl⟩ hx.2)).trans_eq h0.symm)
          (sign.monotone (hm ⟨le_rfl, hab⟩ hx hx.1))
      · have hm : AntitoneOn p.eval (Icc a b) :=
          hrolle.antitoneOn p (by
              intro y hy
              rw [← sign_nonpos_iff, hd_sign y ⟨hy.1.le, hy.2.le⟩]
              exact sign_nonpos_iff.mpr hp)
        exact le_antisymm (sign.monotone (hm ⟨le_rfl, hab⟩ hx hx.1))
          (h0.trans_le (sign.monotone (hm hx ⟨hab, le_rfl⟩ hx.2)))

/-- Equal derivative sign vectors at the endpoints force the sign of the polynomial
itself to be constant on the interval. -/
private theorem sign_between (p : R[X]) (hrolle : PolynomialRolle R) {a b x : R} (hx : x ∈ Icc a b)
    (h : ∀ k, derivativeSign p a k = derivativeSign p b k) :
    sign (p.eval x) = sign (p.eval a) :=
  sign_between_aux hrolle (p.natDegree + 1) p (iterate_derivative_eq_zero (by omega))
    hx h

/-- Agreement of all derivative signs from index `k` onward forces the sign at
index `k` to be constant between the endpoints. -/
theorem derivativeSign_eq_on_Icc (p : R[X]) (hrolle : PolynomialRolle R) {a b x : R}
    (hx : x ∈ Icc a b) {k : ℕ}
    (h : ∀ j, k ≤ j → derivativeSign p a j = derivativeSign p b j) :
    derivativeSign p x k = derivativeSign p a k := by
  first
  | apply sign_between (derivative^[k] p) hrolle hx
    intro j
    simp only [derivativeSign_iterate_derivative]
    exact h (j + k) (Nat.le_add_left _ _)

/-- A full derivative sign condition is order-convex. Empty conditions are
allowed; this statement does not assert that an arbitrary word is realizable. -/
theorem ordConnected_preimage_derivativeSign (p : R[X]) (hrolle : PolynomialRolle R)
    (σ : ℕ → SignType) :
    OrdConnected (derivativeSign p ⁻¹' {σ}) := by
  first
  | constructor
    intro a ha b hb x hx
    funext k
    exact (derivativeSign_eq_on_Icc p hrolle hx
      (fun j _ => congrFun (ha.trans hb.symm) j)).trans (congrFun ha k)

/-- A finite Thom sign condition is order-convex, including unrealized conditions. -/
theorem ordConnected_preimage_thomEncoding (p : R[X]) (hrolle : PolynomialRolle R)
    (τ : Fin p.natDegree → SignType) : OrdConnected (thomEncoding p ⁻¹' {τ}) := by
  first
  | constructor
    intro a ha b hb x hx
    apply Eq.trans ?_ ha
    apply (thomEncoding_eq_iff p x a).mpr
    intro k hk
    exact derivativeSign_eq_on_Icc p hrolle hx
      (fun j hj => (thomEncoding_eq_iff p a b).mp (ha.trans hb.symm) j (hk.trans_le hj))

/-- A nonzero polynomial whose derivatives of every order, including order zero, have the same
signs at two distinct points has no root between them. -/
theorem eval_ne_zero_of_derivativeSign_eq (p : R[X]) (hrolle : PolynomialRolle R) (hp : p ≠ 0)
    {a b x : R} (hab : a ≠ b) (h : ∀ k, derivativeSign p a k = derivativeSign p b k)
    (hx : x ∈ uIcc a b) : p.eval x ≠ 0 := by
  first
  | wlog hlt : a < b generalizing a b
    · exact this hab.symm (fun k ↦ (h k).symm) (uIcc_comm a b ▸ hx)
        (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
    rw [uIcc_of_le hlt.le] at hx
    have hsign {y : R} (hy : y ∈ Icc a b) : sign (p.eval y) = sign (p.eval a) := by
      simpa using derivativeSign_eq_on_Icc p hrolle hy (k := 0) fun j _ ↦ h j
    intro hx0
    apply hp
    refine p.eq_zero_of_infinite_isRoot ((Icc_infinite hlt).mono fun y hy ↦ ?_)
    have hy := (hsign hy).trans (hsign hx).symm
    rwa [hx0, sign_zero, sign_eq_zero_iff] at hy

/-- If all derivative signs of `p` agree at two distinct points, then every nonzero derivative
of `p` has a nonzero sign there. -/
theorem derivativeSign_ne_zero_of_derivativeSign_eq (p : R[X]) (hrolle : PolynomialRolle R)
    {a b : R} (hab : a ≠ b) (h : derivativeSign p a = derivativeSign p b) {k : ℕ}
    (hk : derivative^[k] p ≠ 0) : derivativeSign p a k ≠ 0 := by
  first
  | rw [derivativeSign_ne_zero]
    refine eval_ne_zero_of_derivativeSign_eq _ hrolle hk hab (fun j ↦ ?_) left_mem_uIcc
    simp only [derivativeSign_iterate_derivative, h]

/-- Roots with equal signs of every positive-order derivative are equal.
The polynomial need not be squarefree. -/
theorem eq_of_derivativeSign_eq (p : R[X]) (hrolle : PolynomialRolle R) (hp : p ≠ 0) {a b : R}
    (ha : p.eval a = 0) (hb : p.eval b = 0)
    (hs : ∀ k, 0 < k → derivativeSign p a k = derivativeSign p b k) : a = b := by
  first
  | have h (k : ℕ) : derivativeSign p a k = derivativeSign p b k := by
      cases k with
      | zero => simp [derivativeSign_def, ha, hb]
      | succ k => exact hs _ (Nat.succ_pos _)
    by_contra hab
    exact eval_ne_zero_of_derivativeSign_eq p hrolle hp hab h left_mem_uIcc ha

/-- A finite Thom encoding uniquely identifies a root of a nonzero polynomial. -/
theorem thomEncoding_injOn (p : R[X]) (hrolle : PolynomialRolle R) (hp : p ≠ 0) :
    Set.InjOn (thomEncoding p) {x | p.eval x = 0} := by
  first
  | intro a ha b hb h
    apply eq_of_derivativeSign_eq p hrolle hp ha hb
    exact (thomEncoding_eq_iff p a b).mp h

/-- Roots of a nonzero polynomial with the same derivative signs of orders `1, …, d`
(where `p.natDegree ≤ d`) are equal. -/
theorem eq_of_derivativeSign_succ_eq_of_natDegree_le {p : R[X]} {d : ℕ} (hd : p.natDegree ≤ d)
    (hrolle : PolynomialRolle R) (hp : p ≠ 0) {a b : R} (ha : p.eval a = 0) (hb : p.eval b = 0)
    (h : (fun j : Fin d => derivativeSign p a (j.val + 1)) =
      fun j => derivativeSign p b (j.val + 1)) : a = b := by
  first
  | refine eq_of_derivativeSign_eq p hrolle hp ha hb fun k hk =>
      TauCeti.derivativeSign_eq_of_forall_le hd (fun j hj hjd => ?_) hk
    simpa only [Nat.sub_add_cancel hj] using congrFun h ⟨j - 1, by omega⟩

private theorem sign_order_aux (p : R[X]) (hrolle : PolynomialRolle R) {a b : R} (hab : a < b)
    (hne : sign (p.eval a) ≠ sign (p.eval b))
    (htail : ∀ k, 0 < k → derivativeSign p a k = derivativeSign p b k) :
    (sign (p.derivative.eval a) = 1 ∧ sign (p.eval a) < sign (p.eval b)) ∨
    (sign (p.derivative.eval a) = -1 ∧ sign (p.eval b) < sign (p.eval a)) := by
  first
  | have hd (x : R) (hx : x ∈ Icc a b) :
        sign (p.derivative.eval x) = sign (p.derivative.eval a) := by
      simpa only [derivativeSign_def, Function.iterate_one] using
        derivativeSign_eq_on_Icc p hrolle hx (k := 1) (fun j hj => htail j hj)
    rcases lt_trichotomy (p.derivative.eval a) 0 with hn | hz | hp
    · have hm : StrictAntiOn p.eval (Icc a b) :=
        hrolle.strictAntiOn p (by
          intro x hx
          rw [← sign_eq_neg_one_iff, hd x ⟨hx.1.le, hx.2.le⟩]
          exact sign_neg hn)
      exact Or.inr ⟨sign_neg hn,
        lt_of_le_of_ne (sign.monotone (hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab).le) hne.symm⟩
    · have hp0 : p.derivative = 0 := by
        apply p.derivative.eq_zero_of_infinite_isRoot
        apply (Ioo_infinite hab).mono
        intro x hx
        apply sign_eq_zero_iff.mp
        simpa only [hz, sign_zero] using hd x ⟨hx.1.le, hx.2.le⟩
      have hc := eq_C_of_derivative_eq_zero hp0
      exact (hne (by rw [hc]; simp)).elim
    · have hm : StrictMonoOn p.eval (Icc a b) :=
        hrolle.strictMonoOn p (by
          intro x hx
          rw [← sign_eq_one_iff, hd x ⟨hx.1.le, hx.2.le⟩]
          exact sign_pos hp)
      exact Or.inl ⟨sign_pos hp,
        lt_of_le_of_ne (sign.monotone (hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab).le) hne⟩

/-- At the largest derivative index where signs differ, the next common sign
and the two differing signs determine the order of the points. -/
theorem lt_iff_derivativeSign (p : R[X]) (hrolle : PolynomialRolle R) {a b : R} {k : ℕ}
    (hne : derivativeSign p a k ≠ derivativeSign p b k)
    (htail : ∀ j, k < j → derivativeSign p a j = derivativeSign p b j) :
    (a < b ↔
      (derivativeSign p a (k + 1) = 1 ∧ derivativeSign p a k < derivativeSign p b k) ∨
      (derivativeSign p a (k + 1) = -1 ∧ derivativeSign p b k < derivativeSign p a k)) := by
  first
  | have forward {u v : R} (huv : u < v)
        (hne : derivativeSign p u k ≠ derivativeSign p v k)
        (ht : ∀ j, k < j → derivativeSign p u j = derivativeSign p v j) :
        (derivativeSign p u (k + 1) = 1 ∧ derivativeSign p u k < derivativeSign p v k) ∨
        (derivativeSign p u (k + 1) = -1 ∧ derivativeSign p v k < derivativeSign p u k) := by
      simp only [derivativeSign_def] at hne
      have h := sign_order_aux (derivative^[k] p) hrolle huv hne (by
        intro j hj
        rw [derivativeSign_iterate_derivative, derivativeSign_iterate_derivative]
        exact ht _ (by omega))
      simpa only [derivativeSign_def, Function.iterate_succ_apply'] using h
    constructor
    · exact fun hab => forward hab hne htail
    · intro h
      rcases lt_trichotomy a b with hab | hab | hba
      · exact hab
      · subst b; exact (hne rfl).elim
      · have hrev := forward hba hne.symm (fun j hj => (htail j hj).symm)
        have heq := htail (k + 1) (by omega)
        rcases h with ⟨hpos, hlt⟩ | ⟨hneg, hlt⟩ <;>
          rcases hrev with ⟨hpos', hlt'⟩ | ⟨hneg', hlt'⟩
        · exact (lt_asymm hlt hlt').elim
        · rw [← heq, hpos] at hneg'; cases hneg'
        · rw [← heq, hneg] at hpos'; cases hpos'
        · exact (lt_asymm hlt hlt').elim

/-- The comparison rule directly on finite Thom words. `thomEncoding_succ_lt_natDegree` supplies
existence of the next coordinate from the differing signs. Every coordinate
above the disagreement must agree. -/
theorem lt_iff_thomEncoding (p : R[X]) (hrolle : PolynomialRolle R) {a b : R}
    (i : Fin p.natDegree)
    (hne : thomEncoding p a i ≠ thomEncoding p b i)
    (htail : ∀ j : Fin p.natDegree, i < j → thomEncoding p a j = thomEncoding p b j) :
    (a < b ↔
      (thomEncoding p a ⟨i.val + 1, thomEncoding_succ_lt_natDegree p hne⟩ = 1 ∧
        thomEncoding p a i < thomEncoding p b i) ∨
      (thomEncoding p a ⟨i.val + 1, thomEncoding_succ_lt_natDegree p hne⟩ = -1 ∧
        thomEncoding p b i < thomEncoding p a i)) := by
  first
  | simp only [thomEncoding_apply] at hne ⊢
    apply lt_iff_derivativeSign p hrolle hne
    exact derivativeSign_tail p (fun j hj => htail j (Nat.lt_of_succ_lt_succ hj))

/-- The common sign immediately above the last disagreement cannot be zero. -/
theorem derivativeSign_succ_ne_zero (p : R[X]) (hrolle : PolynomialRolle R) {a b : R} {k : ℕ}
    (hne : derivativeSign p a k ≠ derivativeSign p b k)
    (htail : ∀ j, k < j → derivativeSign p a j = derivativeSign p b j) :
    derivativeSign p a (k + 1) ≠ 0 := by
  first
  | have hab : a ≠ b := fun h => hne (congrArg (fun x => derivativeSign p x k) h)
    rcases hab.lt_or_gt with hlt | hlt
    · rcases (lt_iff_derivativeSign p hrolle hne htail).mp hlt with h | h <;>
        simp only [h.1, ne_eq, reduceCtorEq, not_false_eq_true]
    · have ht := fun j hj => (htail j hj).symm
      rw [htail (k + 1) (by omega)]
      rcases (lt_iff_derivativeSign p hrolle hne.symm ht).mp hlt with h | h <;>
        simp only [h.1, ne_eq, reduceCtorEq, not_false_eq_true]

/-- The common finite Thom coordinate immediately above the last disagreement is nonzero. -/
theorem thomEncoding_succ_ne_zero (p : R[X]) (hrolle : PolynomialRolle R) {a b : R}
    (i : Fin p.natDegree)
    (hne : thomEncoding p a i ≠ thomEncoding p b i)
    (htail : ∀ j : Fin p.natDegree, i < j → thomEncoding p a j = thomEncoding p b j) :
    thomEncoding p a ⟨i.val + 1, thomEncoding_succ_lt_natDegree p hne⟩ ≠ 0 := by
  first
  | simp only [thomEncoding_apply] at hne ⊢
    exact derivativeSign_succ_ne_zero p hrolle hne
      (derivativeSign_tail p (fun j hj => htail j (Nat.lt_of_succ_lt_succ hj)))

/-- A root and a distinct point have different derivative signs through any degree bound. -/
theorem derivativeSign_ne_of_eval_eq_zero {p : R[X]} {d : ℕ} (hd : p.natDegree ≤ d)
    (hrolle : PolynomialRolle R) (hp : p ≠ 0) {a b : R} (hab : a ≠ b)
    (hb : p.eval b = 0) :
    (fun i : Fin (d + 1) => derivativeSign p a i.val) ≠
      fun i => derivativeSign p b i.val := by
  first
  | intro h
    exact eval_ne_zero_of_derivativeSign_eq p hrolle hp hab
      (fun _ => TauCeti.derivativeSign_eq_of_forall_le hd
        (fun j _ hj => congrFun h ⟨j, by omega⟩) (Nat.zero_le _)) right_mem_uIcc hb

end Polynomial
end -- closes the original EOF section from source line 42
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Thom/Basic.lean -/

/- BEGIN SOURCE: TauCeti/FieldTheory/RealClosure/FiniteExtension.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Finite extensions of an abstract real closed field

Odd-degree finite extensions of a real closed field are trivial. A field of
characteristic different from two in which every element is a square has no quadratic
extension. These are the degree reductions used by the Sylow argument in `Galois.lean`.

## References

The odd-degree and quadratic-extension steps of the Artin–Schreier argument; see
Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 5](https://www.math.uni-konstanz.de/algebra/WS0910/Notes05.pdf),
Theorem 2.2.
-/

public section

namespace TauCeti.RealClosure

open _root_.Polynomial Module

variable {R E : Type*} [Field R] [IsRealClosed R] [Field E] [Algebra R E]
    [FiniteDimensional R E]

/-- An odd-degree finite extension of a real closed field is trivial. -/
theorem finrank_eq_one_of_odd (h : Odd (finrank R E)) : finrank R E = 1 := by
  first
  | obtain ⟨x, hx⟩ := Field.exists_primitive_element R E
    have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq R x).mp hx
    obtain ⟨a, ha⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hdeg ▸ h)
    rw [← hdeg]
    exact natDegree_eq_of_degree_eq_some
      (degree_eq_one_of_irreducible_of_root (minpoly.irreducible (IsIntegral.of_finite R x)) ha)

section Quadratic

variable {K L : Type*} [Field K] [NeZero (2 : K)]

/-- A square-closed field of characteristic different from two has no quadratic extension. -/
theorem finrank_ne_two_of_forall_isSquare [Field L] [Algebra K L]
    (hsq : ∀ x : K, IsSquare x) : finrank K L ≠ 2 := by
  first
  | intro htwo
    have : Algebra.IsQuadraticExtension K L := ⟨htwo⟩
    obtain ⟨a, b, ⟨e⟩⟩ :=
      Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := K) (A := L)
    exact QuadraticAlgebra.not_isField_of_isSquare_discr (hsq _)
      (e.symm.toRingEquiv.toMulEquiv.isField (Field.toIsField L))

end Quadratic

end TauCeti.RealClosure
end -- closes the original EOF section from source line 30
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/FieldTheory/RealClosure/FiniteExtension.lean -/

/- BEGIN SOURCE: TauCeti/FieldTheory/RealClosure/Galois.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # The Galois-theoretic reduction for real closed fields

A finite Galois extension of a real closed field has a 2-group of automorphisms.
Over a square-closed intermediate extension it is trivial. These degree reductions
are used to prove algebraic closedness in `AlgebraicClosed.lean`.

## References

The Sylow 2-subgroup and index-two subgroup steps of the Artin–Schreier argument; see
Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 5](https://www.math.uni-konstanz.de/algebra/WS0910/Notes05.pdf),
Theorem 2.2.
-/

public section

namespace TauCeti.RealClosure

open Module IntermediateField

variable {R E : Type*} [Field R] [IsRealClosed R] [Field E] [Algebra R E]
    [FiniteDimensional R E] [IsGalois R E]

/-- A finite Galois extension of a real closed field has a 2-group as Galois group. -/
theorem isPGroup_two_algEquiv : IsPGroup 2 (E ≃ₐ[R] E) := by
  first
  | let P : Sylow 2 (E ≃ₐ[R] E) := Classical.choice inferInstance
    have hindex : finrank R (fixedField (P : Subgroup (E ≃ₐ[R] E))) = P.index := by
      rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]
    have hodd : Odd (finrank R (fixedField (P : Subgroup (E ≃ₐ[R] E)))) := by
      rw [hindex]
      exact Nat.odd_iff.mpr (by have := P.not_dvd_index; omega)
    have htop : (P : Subgroup (E ≃ₐ[R] E)) = ⊤ := by
      apply Subgroup.index_eq_one.mp
      rw [← hindex]
      exact finrank_eq_one_of_odd hodd
    have hP := P.isPGroup
    rw [htop] at hP
    exact hP.of_equiv Subgroup.topEquiv

/-- A square-closed field of characteristic different from two has no nontrivial finite
Galois extension whose Galois group is a 2-group. -/
theorem finrank_eq_one_of_isPGroup {K L : Type*} [Field K] [NeZero (2 : K)]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (hsq : ∀ x : K, IsSquare x) (hG : IsPGroup 2 (L ≃ₐ[K] L)) :
    finrank K L = 1 := by
  first
  | have := hG.isNilpotent
    rcases hG.card_eq_or_dvd with hcard | hdvd
    · rwa [IsGalois.card_aut_eq_finrank] at hcard
    · obtain ⟨H, hH, _⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
      have hdim : finrank K (fixedField H) = 2 := by
        rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField, hH]
      exact (finrank_ne_two_of_forall_isSquare hsq hdim).elim

/-- Over a square-closed intermediate extension of a real closed field, every
finite Galois extension of the base becomes trivial. -/
theorem finrank_eq_one_of_isGalois_of_forall_isSquare {C : Type*} [Field C] [Algebra R C]
    [Algebra C E] [IsScalarTower R C E] (hsq : ∀ x : C, IsSquare x) :
    finrank C E = 1 := by
  first
  | have : CharZero C := charZero_of_injective_algebraMap (algebraMap R C).injective
    have : FiniteDimensional C E := FiniteDimensional.right R C E
    have : IsGalois C E := IsGalois.tower_top_of_isGalois R C E
    exact finrank_eq_one_of_isPGroup hsq
      ((isPGroup_two_algEquiv (R := R) (E := E)).of_injective
        (AlgEquiv.restrictScalarsHom R) (AlgEquiv.restrictScalarsHom_injective R))

end TauCeti.RealClosure
end -- closes the original EOF section from source line 26
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/FieldTheory/RealClosure/Galois.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Order/Ring/Square.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Nonnegative square roots of square elements

A square in a linearly ordered ring has a nonnegative square root, by taking the absolute
value of any square root. Only compatibility of the order with addition is needed.
-/

public section

/-- A square in a linearly ordered ring has a nonnegative square root. -/
theorem IsSquare.exists_nonneg_sq {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] {a : R} (ha : IsSquare a) : ∃ r : R, 0 ≤ r ∧ r ^ 2 = a := by
  first
  | obtain ⟨r, hr⟩ := ha.exists_sq
    exact ⟨|r|, abs_nonneg r, by simpa using hr.symm⟩
end -- closes the original EOF section from source line 16
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Order/Ring/Square.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/QuadraticAlgebra/Square.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Square roots in quadratic complexifications

Every element of `QuadraticAlgebra R (-1) 0` is a square when `R` is an ordered field whose
nonnegative elements are squares. The algebraic formula uses two nonnegative square roots
in `R`, without completeness or an Archimedean assumption.
-/

public section

namespace QuadraticAlgebra

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every element of `R[i]` is a square if every nonnegative element of `R` is a square. -/
theorem isSquare_of_forall_nonneg_isSquare (z : QuadraticAlgebra R (-1) 0)
    (hsq : ∀ {a : R}, 0 ≤ a → IsSquare a) : IsSquare z := by
  first
  | by_cases him : z.im = 0
    · rcases le_total 0 z.re with hre | hre
      · obtain ⟨r, hr⟩ := hsq hre
        refine ⟨⟨r, 0⟩, ?_⟩
        ext <;> simp [him, hr]
      · obtain ⟨r, hr⟩ := hsq (neg_nonneg.mpr hre)
        refine ⟨⟨0, r⟩, ?_⟩
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul]
          linear_combination -hr
        · simp [him]
    · obtain ⟨m, hm0, hm⟩ :=
        (hsq (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im))).exists_nonneg_sq
      have hpos : 0 < (m + z.re) / 2 := by
        have : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
        have : -z.re < m := by nlinarith
        exact div_pos (by linarith) (by norm_num)
      obtain ⟨s, _, hs⟩ := (hsq hpos.le).exists_nonneg_sq
      have hsne : s ≠ 0 := fun h => hpos.ne' (by rw [← hs, h]; ring)
      have hs2 : 2 * s ^ 2 = m + z.re := by linarith
      let t := z.im / (2 * s)
      have ht : 2 * s * t = z.im := by
        dsimp only [t]
        field_simp
      -- Multiplying by `(2 * s) ^ 2` clears the denominator of `t`; then `hm` and `hs2`
      -- identify the real part of the square.
      have hprod : (2 * s) ^ 2 * (s ^ 2 - t ^ 2 - z.re) = 0 := by
        linear_combination (2 * s ^ 2 + m - z.re) * hs2 + hm - (2 * s * t + z.im) * ht
      have hre : s ^ 2 - t ^ 2 = z.re := sub_eq_zero.mp
        ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ (mul_ne_zero two_ne_zero hsne)))
      refine ⟨⟨s, t⟩, ?_⟩
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul]
        linear_combination -hre
      · simp only [QuadraticAlgebra.im_mul]
        linear_combination -ht

end QuadraticAlgebra
end -- closes the original EOF section from source line 23
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/QuadraticAlgebra/Square.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Ring/Semireal.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Square obstructions in semireal rings

Semireality excludes `-1` from the squares. The `Fact` instance supplies this obstruction
when constructing a field by adjoining a square root of `-1`.
-/

public section

namespace TauCeti

/-- In a semireal additive group with multiplication and a distinguished `1`, `-1` is not a square.
This supplies the square obstruction used by quadratic-algebra field instances. -/
instance {R : Type*} [AddGroup R] [One R] [Mul R] [IsSemireal R] :
    Fact (¬ IsSquare (-1 : R)) :=
  ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩

end TauCeti
end -- closes the original EOF section from source line 16
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Ring/Semireal.lean -/

/- BEGIN SOURCE: TauCeti/FieldTheory/RealClosure/Sqrt.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-! # Nonnegative square roots in real closed fields

Every nonnegative element of an ordered real closed field has a unique nonnegative square root.
`nonnegSqrt` chooses this root, and on `ℝ` it agrees with `Real.sqrt`.

## Main results

* `nonnegSqrt` chooses the root using real closedness; `nonnegSqrt_nonneg`
  and `sq_nonnegSqrt` characterize it.
* `nonnegSqrt_real_eq_sqrt` identifies the chosen root on `ℝ` with `Real.sqrt`.
-/

public section

namespace TauCeti.RealClosure

section

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The nonnegative square root of a nonnegative element in a real closed field. -/
noncomputable def nonnegSqrt [IsRealClosed R] {a : R} (ha : 0 ≤ a) : R :=
  Classical.choose ((IsSquare.of_nonneg ha).exists_nonneg_sq)

/-- The selected square root is nonnegative. -/
@[simp]
theorem nonnegSqrt_nonneg
    [IsRealClosed R] {a : R} (ha : 0 ≤ a) :
    0 ≤ nonnegSqrt ha :=
  (Classical.choose_spec ((IsSquare.of_nonneg ha).exists_nonneg_sq)).1

/-- The selected square root squares to its input. -/
@[simp]
theorem sq_nonnegSqrt
    [IsRealClosed R] {a : R} (ha : 0 ≤ a) :
    (nonnegSqrt ha) ^ 2 = a :=
  (Classical.choose_spec ((IsSquare.of_nonneg ha).exists_nonneg_sq)).2

/-- The chosen nonnegative square root on `ℝ` agrees with `Real.sqrt`. -/
theorem nonnegSqrt_real_eq_sqrt
    {a : ℝ} (ha : 0 ≤ a) : nonnegSqrt ha = Real.sqrt a := by
  first
  | apply (sq_eq_sq₀ (nonnegSqrt_nonneg ha) (Real.sqrt_nonneg a)).mp
    rw [sq_nonnegSqrt, Real.sq_sqrt ha]

end

end TauCeti.RealClosure
end -- closes the original EOF section from source line 25
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/FieldTheory/RealClosure/Sqrt.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Order/Ring/Ordering/Extension.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Extending field preorderings to orderings

A proper preordering on a field extends to a total ordering. The proof adjoins
one element to a preordering and then applies Zorn's lemma. In particular, it
preserves the prescribed positive elements, as required when ordering a field
extension of an already ordered field.

## References

This is the classical preordering extension argument; see Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 3](https://www.math.uni-konstanz.de/algebra/WS0910/Notes03.pdf),
Lemma 2.1 and Corollaries 3.2 and 3.4. The Lean construction uses Mathlib's
`RingPreordering` and `RingCone` interfaces.
-/

public section

variable {K : Type*} [Field K]

namespace RingPreordering

/-- Adjoin an element whose negative is absent from a field preordering. -/
def adjoin (P : RingPreordering K) (a : K) (ha : -a ∉ P) : RingPreordering K :=
  RingPreordering.mk' {x | ∃ u ∈ P, ∃ v ∈ P, x = u + a * v}
    (by
      rintro x y ⟨u, hu, v, hv, rfl⟩ ⟨w, hw, z, hz, rfl⟩
      exact ⟨u + w, add_mem hu hw, v + z, add_mem hv hz, by ring⟩)
    (by
      rintro x y ⟨u, hu, v, hv, rfl⟩ ⟨w, hw, z, hz, rfl⟩
      exact ⟨u * w + a ^ 2 * (v * z),
        add_mem (mul_mem hu hw) (mul_mem (P.pow_two_mem a) (mul_mem hv hz)),
        u * z + v * w, add_mem (mul_mem hu hz) (mul_mem hv hw), by ring⟩)
    (fun x => ⟨x * x, P.mul_self_mem x, 0, zero_mem P, by simp⟩)
    (by
      rintro ⟨u, hu, v, hv, heq⟩
      by_cases hv0 : v = 0
      · apply P.neg_one_notMem
        have heq' : -1 = u := by simpa only [hv0, mul_zero, add_zero] using heq
        exact heq' ▸ hu
      · apply ha
        have hmem : (1 + u) * v⁻¹ ∈ P :=
          mul_mem (add_mem (one_mem P) hu) (RingPreordering.inv_mem hv)
        have hval : -a = (1 + u) * v⁻¹ := by
          first
          | field_simp
            linear_combination heq
        rwa [← hval] at hmem)

@[simp] theorem mem_adjoin (P : RingPreordering K) (a : K) (ha : -a ∉ P) {x : K} :
    x ∈ adjoin P a ha ↔ ∃ u ∈ P, ∃ v ∈ P, x = u + a * v := (Iff.rfl)

theorem le_adjoin (P : RingPreordering K) (a : K) (ha : -a ∉ P) :
    P ≤ adjoin P a ha :=
  fun x hx => ⟨x, hx, 0, zero_mem P, by simp⟩

theorem self_mem_adjoin (P : RingPreordering K) (a : K) (ha : -a ∉ P) :
    a ∈ adjoin P a ha :=
  ⟨0, zero_mem P, 1, one_mem P, by simp⟩

/-- The generated preordering is contained in every preordering containing its generators. -/
theorem adjoin_le {P Q : RingPreordering K} {a : K} {ha : -a ∉ P}
    (hPQ : P ≤ Q) (haQ : a ∈ Q) : adjoin P a ha ≤ Q := by
  first
  | rintro x ⟨u, hu, v, hv, rfl⟩
    exact add_mem (hPQ hu) (mul_mem haQ (hPQ hv))

@[simp] theorem adjoin_le_iff {P Q : RingPreordering K} {a : K} {ha : -a ∉ P} :
    adjoin P a ha ≤ Q ↔ P ≤ Q ∧ a ∈ Q :=
  ⟨fun h => ⟨(le_adjoin P a ha).trans h, h (self_mem_adjoin P a ha)⟩,
    fun h => adjoin_le h.1 h.2⟩

/-- The union of a nonempty chain of preorderings is a preordering. -/
private def chainUnion (c : Set (RingPreordering K)) (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) : RingPreordering K := by
  first
  | have := hne.to_subtype
    have hd : Directed (· ≤ ·) (fun P : c => P.val.toSubsemiring) :=
      hc.directed.mono_comp _ RingPreordering.toSubsemiring_mono
    exact
      { (⨆ P : c, P.val.toSubsemiring).copy {x | ∃ P ∈ c, x ∈ P} (by
          rw [Subsemiring.coe_iSup_of_directed hd]
          ext x
          simp) with
        mem_of_isSquare' := by
          rintro x ⟨y, rfl⟩
          obtain ⟨P, hP⟩ := hne
          exact ⟨P, hP, P.mul_self_mem y⟩
        neg_one_notMem' := by
          rintro ⟨P, _, hP⟩
          exact P.neg_one_notMem hP }

private theorem le_chainUnion (c : Set (RingPreordering K)) (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) {P : RingPreordering K} (hP : P ∈ c) :
    P ≤ chainUnion c hc hne :=
  fun _ hx => ⟨P, hP, hx⟩

/-- A field preordering extends to an ordering, retaining every prescribed sign. -/
theorem exists_le_isOrdering (P : RingPreordering K) :
    ∃ Q : RingPreordering K, P ≤ Q ∧ Q.IsOrdering := by
  first
  | obtain ⟨Q, hPQ, hQ⟩ := zorn_le_nonempty_Ici₀ P
      (fun c _ hc y hy =>
        ⟨chainUnion c hc ⟨y, hy⟩, fun z hz => le_chainUnion c hc ⟨y, hy⟩ hz⟩) P le_rfl
    have htotal : HasMemOrNegMem Q := ⟨by
      intro a
      by_cases ha : -a ∈ Q
      · exact Or.inr ha
      · exact Or.inl ((hQ (le_adjoin Q a ha)) (self_mem_adjoin Q a ha))⟩
    exact ⟨Q, hPQ, { htotal with toIsPrime := inferInstance }⟩

/-- An element whose negative is absent can be made nonnegative in an extending ordering. -/
theorem exists_le_isOrdering_mem (P : RingPreordering K) {a : K} (ha : -a ∉ P) :
    ∃ Q : RingPreordering K, P ≤ Q ∧ Q.IsOrdering ∧ a ∈ Q := by
  first
  | obtain ⟨Q, hQ, horder⟩ := exists_le_isOrdering (adjoin P a ha)
    exact ⟨Q, (le_adjoin P a ha).trans hQ, horder, hQ (self_mem_adjoin P a ha)⟩

/-- A preordering on a field is a pointed ring cone. -/
def toRingCone (P : RingPreordering K) : RingCone K where
  __ := P.toSubsemiring
  eq_zero_of_mem_of_neg_mem' := P.eq_zero_of_mem_of_neg_mem

@[simp] theorem mem_toRingCone (P : RingPreordering K) {x : K} :
    x ∈ toRingCone P ↔ x ∈ P := (Iff.rfl)

instance (P : RingPreordering K) [P.IsOrdering] : HasMemOrNegMem (toRingCone P) where
  mem_or_neg_mem := mem_or_neg_mem P

/-- The linear order associated to a field ordering. -/
@[instance_reducible] noncomputable def linearOrder (P : RingPreordering K)
    [P.IsOrdering] : LinearOrder K := by
  first
  | classical
    exact .mkOfAddGroupCone (toRingCone P)

theorem isStrictOrderedRing (P : RingPreordering K) [P.IsOrdering] :
    letI := linearOrder P
    IsStrictOrderedRing K := by
  first
  | let := linearOrder P
    have : IsOrderedRing K := .mkOfCone (toRingCone P)
    infer_instance

theorem nonneg_iff (P : RingPreordering K) [P.IsOrdering] (x : K) :
    letI := linearOrder P
    0 ≤ x ↔ x ∈ P := by
  first
  | rw [PartialOrder.mkOfAddGroupCone_le_iff, sub_zero]
    exact mem_toRingCone P

/-- Order a field while respecting all signs in a specified preordering. -/
theorem exists_linearOrder (P : RingPreordering K) :
    ∃ o : LinearOrder K, letI := o
      IsStrictOrderedRing K ∧ ∀ x ∈ P, 0 ≤ x := by
  first
  | obtain ⟨Q, hPQ, hQ⟩ := exists_le_isOrdering P
    let := hQ
    exact ⟨linearOrder Q, isStrictOrderedRing Q, fun x hx => (nonneg_iff Q x).mpr (hPQ hx)⟩

end RingPreordering
end -- closes the original EOF section from source line 30
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Order/Ring/Ordering/Extension.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Order/Ring/Ordering/Semireal.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Ordering formally real fields

The sums of squares in a formally real field form a preordering, which extends to an ordering.
This supplies an order when deriving polynomial intermediate value from `IsRealClosed`.

## References

Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 3](https://www.math.uni-konstanz.de/algebra/WS0910/Notes03.pdf),
Corollary 3.4.
-/

public section

namespace RingPreordering

variable {K : Type*} [CommRing K]

/-- The sums of squares form a proper preordering in a formally real commutative ring. -/
def sumSq [IsSemireal K] : RingPreordering K where
  __ := Subsemiring.sumSq K
  mem_of_isSquare' hx := by simpa using hx.isSumSq
  neg_one_notMem' := by simpa using IsSemireal.not_isSumSq_neg_one K

@[simp] theorem mem_sumSq [IsSemireal K] (x : K) :
    x ∈ sumSq (K := K) ↔ IsSumSq x := Subsemiring.mem_sumSq

end RingPreordering

/-- A formally real field admits a compatible linear order. -/
theorem IsSemireal.exists_linearOrder {K : Type*} [Field K] [IsSemireal K] :
    ∃ o : LinearOrder K, letI := o
      IsStrictOrderedRing K := by
  first
  | obtain ⟨o, ho, _⟩ := RingPreordering.exists_linearOrder (RingPreordering.sumSq (K := K))
    exact ⟨o, ho⟩
end -- closes the original EOF section from source line 23
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Order/Ring/Ordering/Semireal.lean -/

/- BEGIN SOURCE: TauCeti/FieldTheory/RealClosure/Complexification.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Square roots in the complexification of a real closed field

`QuadraticAlgebra.isSquare` specializes the algebraic square-root construction to a real
closed field, without requiring an order on that field as a hypothesis. This square-closure
property is used to prove algebraic closedness of the complexification.

## Main results

* `QuadraticAlgebra.sqrt` constructs a square root in `R[i]` over an ordered real closed field,
  deriving the scalar root existence it needs. `sq_sqrt`, `sqrt_coordinates`, `sqrt_unique`, and
  the sign lemmas characterize this root.
* `QuadraticAlgebra.isSquare` shows every element of `R[i]` is a square when `R` is real closed,
  without choosing an order.
* `QuadraticAlgebra.equivComplex` identifies `ℝ[i]` with `ℂ`, and
  `equivComplex_sqrt` identifies the constructed root with `Complex.sqrt`.

The semireal square obstruction supplies the field instance on
`QuadraticAlgebra R (-1) 0`.
-/

public section

namespace QuadraticAlgebra

open TauCeti.RealClosure

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable [IsRealClosed R]

private noncomputable def complex_sqrt_magnitude
    (a b : R) : R :=
  nonnegSqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))

private theorem complex_sqrt_magnitude_ge_abs
    (a b : R) :
    |a| ≤ complex_sqrt_magnitude a b := by
  first
  | have hm0 : 0 ≤ complex_sqrt_magnitude a b :=
      nonnegSqrt_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))
    have hm : (complex_sqrt_magnitude a b) ^ 2 = a ^ 2 + b ^ 2 :=
      sq_nonnegSqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
    apply (sq_le_sq₀ (abs_nonneg a) hm0).mp
    rw [sq_abs, hm]
    nlinarith [sq_nonneg b]

private theorem complex_sqrt_radicands_nonneg
    (a b : R) :
    0 ≤ (complex_sqrt_magnitude a b + a) / 2 ∧
      0 ≤ (complex_sqrt_magnitude a b - a) / 2 := by
  first
  | have h' := complex_sqrt_magnitude_ge_abs a b
    constructor <;> apply div_nonneg (by linarith [neg_abs_le a, le_abs_self a]) (by norm_num)

private noncomputable def complex_sqrt_real_part
    (a b : R) : R :=
  nonnegSqrt (complex_sqrt_radicands_nonneg a b).1

private noncomputable def complex_sqrt_imag_part
    (a b : R) : R :=
  nonnegSqrt (complex_sqrt_radicands_nonneg a b).2

/-- The square root in `R[i]` whose real part is nonnegative and whose imaginary part is
nonnegative when the input's imaginary part is nonnegative, and nonpositive otherwise. -/
noncomputable def _root_.QuadraticAlgebra.sqrt
    (z : QuadraticAlgebra R (-1) 0) : QuadraticAlgebra R (-1) 0 := by
  first
  | exact ⟨complex_sqrt_real_part z.re z.im,
      if 0 ≤ z.im then complex_sqrt_imag_part z.re z.im
      else -complex_sqrt_imag_part z.re z.im⟩

/-- The coordinates of the chosen square root satisfy the equations obtained by squaring. -/
theorem _root_.QuadraticAlgebra.sqrt_coordinates
    (z : QuadraticAlgebra R (-1) 0) :
    z.sqrt.re ^ 2 - z.sqrt.im ^ 2 = z.re ∧ 2 * z.sqrt.re * z.sqrt.im = z.im := by
  first
  | let a := z.re
    let b := z.im
    let m := complex_sqrt_magnitude a b
    let s := complex_sqrt_real_part a b
    let q := complex_sqrt_imag_part a b
    have hm : m ^ 2 = a ^ 2 + b ^ 2 :=
      sq_nonnegSqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
    have hs0 : 0 ≤ s := nonnegSqrt_nonneg (complex_sqrt_radicands_nonneg a b).1
    have hs : s ^ 2 = (m + a) / 2 :=
      sq_nonnegSqrt (complex_sqrt_radicands_nonneg a b).1
    have hq0 : 0 ≤ q := nonnegSqrt_nonneg (complex_sqrt_radicands_nonneg a b).2
    have hq : q ^ 2 = (m - a) / 2 :=
      sq_nonnegSqrt (complex_sqrt_radicands_nonneg a b).2
    have hreal : s ^ 2 - q ^ 2 = a := by
      rw [hs, hq]
      ring
    have hprod_sq : (2 * s * q) ^ 2 = |b| ^ 2 := by
      calc
        (2 * s * q) ^ 2 = 4 * s ^ 2 * q ^ 2 := by ring
        _ = 4 * ((m + a) / 2) * ((m - a) / 2) := by rw [hs, hq]
        _ = b ^ 2 := by nlinarith [hm]
        _ = |b| ^ 2 := by rw [sq_abs]
    have hprod_nonneg : 0 ≤ 2 * s * q := mul_nonneg (mul_nonneg (by norm_num) hs0) hq0
    have hprod : 2 * s * q = |b| :=
      (sq_eq_sq₀ hprod_nonneg (abs_nonneg b)).mp hprod_sq
    have himag : 2 * s * (if 0 ≤ b then q else -q) = b := by
      by_cases hb : 0 ≤ b
      · simpa [hb, abs_of_nonneg hb] using hprod
      · have hbneg : b < 0 := lt_of_not_ge hb
        rw [ite_eq_right hb]
        calc
          2 * s * -q = -(2 * s * q) := by ring
          _ = -|b| := by rw [hprod]
          _ = b := by simp [abs_of_neg hbneg]
    have ha_def : a = z.re := rfl
    have hb_def : b = z.im := rfl
    have hs_def : s = complex_sqrt_real_part a b := rfl
    have hq_def : q = complex_sqrt_imag_part a b := rfl
    simp only [QuadraticAlgebra.sqrt, ← ha_def, ← hb_def, ← hs_def, ← hq_def]
    constructor
    · by_cases hb : 0 ≤ b <;> simp [hb, hreal]
    · exact himag

/-- The chosen square root squares to its input. -/
@[simp]
theorem _root_.QuadraticAlgebra.sq_sqrt
    (z : QuadraticAlgebra R (-1) 0) : z.sqrt ^ 2 = z := by
  first
  | rw [pow_two]
    obtain ⟨hre, him⟩ := QuadraticAlgebra.sqrt_coordinates z
    have hmul : z = z.sqrt * z.sqrt := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul]
        linear_combination -hre
      · simp only [QuadraticAlgebra.im_mul]
        linear_combination -him
    exact hmul.symm

private theorem complex_sqrt_magnitude_eq_norm (a b : ℝ) :
    complex_sqrt_magnitude a b =
      ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  first
  | rw [Complex.norm_add_mul_I]
    simpa [complex_sqrt_magnitude] using
      nonnegSqrt_real_eq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))

private theorem complex_sqrt_real_part_eq_mathlib (a b : ℝ) :
    complex_sqrt_real_part a b =
      Real.sqrt ((‖(a : ℂ) + (b : ℂ) * Complex.I‖ + a) / 2) := by
  first
  | rw [← complex_sqrt_magnitude_eq_norm]
    exact nonnegSqrt_real_eq_sqrt (complex_sqrt_radicands_nonneg a b).1

private theorem complex_sqrt_imag_part_eq_mathlib (a b : ℝ) :
    complex_sqrt_imag_part a b =
      Real.sqrt ((‖(a : ℂ) + (b : ℂ) * Complex.I‖ - a) / 2) := by
  first
  | rw [← complex_sqrt_magnitude_eq_norm]
    exact nonnegSqrt_real_eq_sqrt (complex_sqrt_radicands_nonneg a b).2

private noncomputable def quadratic_to_complex_hom : QuadraticAlgebra ℝ (-1) 0 →ₐ[ℝ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I, by simp⟩

private theorem quadratic_to_complex_hom_apply (z : QuadraticAlgebra ℝ (-1) 0) :
    quadratic_to_complex_hom z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  first
  | simp [quadratic_to_complex_hom, QuadraticAlgebra.lift]

/-- The real part of the chosen square root is nonnegative. -/
theorem _root_.QuadraticAlgebra.re_sqrt_nonneg
    (z : QuadraticAlgebra R (-1) 0) : 0 ≤ z.sqrt.re :=
  nonnegSqrt_nonneg (complex_sqrt_radicands_nonneg z.re z.im).1

/-- If the input has nonnegative imaginary part, so does its chosen square root. -/
theorem _root_.QuadraticAlgebra.im_sqrt_nonneg_of_im_nonneg
    (z : QuadraticAlgebra R (-1) 0) (hz : 0 ≤ z.im) : 0 ≤ z.sqrt.im := by
  first
  | simpa only [QuadraticAlgebra.sqrt, ite_eq_left hz, complex_sqrt_imag_part] using
      (nonnegSqrt_nonneg (complex_sqrt_radicands_nonneg z.re z.im).2)

/-- If the input has negative imaginary part, its chosen square root has nonpositive
imaginary part. -/
theorem _root_.QuadraticAlgebra.im_sqrt_nonpos_of_im_neg
    (z : QuadraticAlgebra R (-1) 0) (hz : z.im < 0) :
    z.sqrt.im ≤ 0 := by
  first
  | simpa only [QuadraticAlgebra.sqrt, ite_eq_right (not_le_of_gt hz), complex_sqrt_imag_part] using
      (neg_nonpos.mpr (nonnegSqrt_nonneg (complex_sqrt_radicands_nonneg z.re z.im).2))

/-- A square root with nonnegative real part and the chosen imaginary-part sign is `sqrt z`. -/
theorem _root_.QuadraticAlgebra.sqrt_unique
    (z w : QuadraticAlgebra R (-1) 0) (hw_sq : w ^ 2 = z) (hw_re : 0 ≤ w.re)
    (hw_im_sign : if 0 ≤ z.im then 0 ≤ w.im else w.im ≤ 0) : w = z.sqrt := by
  first
  | let v := z.sqrt
    have hv_sq : v ^ 2 = z := by
      simp [v]
    have hfactor : (w - v) * (w + v) = 0 := by
      linear_combination (norm := ring_nf) hw_sq - hv_sq
    rcases mul_eq_zero.mp hfactor with h | h
    · exact sub_eq_zero.mp h
    · have hwv : w = -v := eq_neg_of_add_eq_zero_left h
      have hsum_re : w.re + v.re = 0 := by
        simpa using congrArg QuadraticAlgebra.re h
      have hv_re_nonneg : 0 ≤ v.re := QuadraticAlgebra.re_sqrt_nonneg z
      have hv_re_zero : v.re = 0 := by nlinarith
      have hv_im_eq : 2 * v.re * v.im = z.im := by
        simpa [v] using (QuadraticAlgebra.sqrt_coordinates z).2
      have hz_im_zero : z.im = 0 := by rw [← hv_im_eq, hv_re_zero]; ring
      have hz_im_nonneg : 0 ≤ z.im := by rw [hz_im_zero]
      have hw_im_nonneg' : 0 ≤ w.im := by simpa [hz_im_nonneg] using hw_im_sign
      have hv_im_nonneg : 0 ≤ v.im :=
        QuadraticAlgebra.im_sqrt_nonneg_of_im_nonneg z (by rw [hz_im_zero])
      have hsum_im : w.im + v.im = 0 := by
        simpa using congrArg QuadraticAlgebra.im h
      have hv_im_zero : v.im = 0 := by nlinarith
      have hv_zero : v = 0 := by
        apply QuadraticAlgebra.ext
        · exact hv_re_zero
        · exact hv_im_zero
      change w = v  -- Writing the target as `v` lets the final rewrites by `hwv` and `hv_zero` match.
      rw [hwv, hv_zero]
      simp

/-- The canonical real-algebra equivalence from `ℝ[i]` to `ℂ`. -/
noncomputable def _root_.QuadraticAlgebra.equivComplex :
    QuadraticAlgebra ℝ (-1) 0 ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofBijective quadratic_to_complex_hom (by
    constructor
    · intro z w h
      apply QuadraticAlgebra.ext
      · have hr := congrArg Complex.re h
        simpa [quadratic_to_complex_hom_apply] using hr
      · have hi := congrArg Complex.im h
        simpa [quadratic_to_complex_hom_apply] using hi
    · intro z
      use ⟨z.re, z.im⟩
      rw [quadratic_to_complex_hom_apply]
      apply Complex.ext <;> simp)

/-- The real coordinate of `QuadraticAlgebra.equivComplex` is unchanged. -/
@[simp]
theorem _root_.QuadraticAlgebra.re_equivComplex (z : QuadraticAlgebra ℝ (-1) 0) :
    (QuadraticAlgebra.equivComplex z).re = z.re := by
  first
    -- Expose the algebra hom underlying the equivalence.
  | change (quadratic_to_complex_hom z).re = z.re
    rw [quadratic_to_complex_hom_apply]
    simp

/-- The imaginary coordinate of `QuadraticAlgebra.equivComplex` is unchanged. -/
@[simp]
theorem _root_.QuadraticAlgebra.im_equivComplex (z : QuadraticAlgebra ℝ (-1) 0) :
    (QuadraticAlgebra.equivComplex z).im = z.im := by
  first
    -- Expose the algebra hom underlying the equivalence.
  | change (quadratic_to_complex_hom z).im = z.im
    rw [quadratic_to_complex_hom_apply]
    simp

/-- `QuadraticAlgebra.sqrt` agrees with Mathlib's principal complex square root over `ℝ`. -/
theorem _root_.QuadraticAlgebra.equivComplex_sqrt (z : QuadraticAlgebra ℝ (-1) 0) :
    QuadraticAlgebra.equivComplex z.sqrt =
      Complex.sqrt (QuadraticAlgebra.equivComplex z) := by
  first
    -- Expose the algebra hom underlying the equivalence to apply the complex comparison.
  | change quadratic_to_complex_hom z.sqrt = Complex.sqrt (quadratic_to_complex_hom z)
    rw [quadratic_to_complex_hom_apply, quadratic_to_complex_hom_apply,
      Complex.sqrt_eq_real_add_ite]
    apply Complex.ext
    · simp [QuadraticAlgebra.sqrt, complex_sqrt_real_part_eq_mathlib, Complex.mul_re, apply_ite]
    · simp [QuadraticAlgebra.sqrt, complex_sqrt_imag_part_eq_mathlib, Complex.mul_im, apply_ite]
      by_cases hb : 0 ≤ z.im <;> simp [hb]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Every element of `R[i]` is a square when `R` is real closed, without choosing an order. -/
theorem isSquare (z : QuadraticAlgebra R (-1) 0) : IsSquare z := by
  first
  | obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
    let := o
    have := ho
    use z.sqrt
    simpa [pow_two] using (QuadraticAlgebra.sq_sqrt z).symm

end QuadraticAlgebra
end -- closes the original EOF section from source line 35
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/FieldTheory/RealClosure/Complexification.lean -/

/- BEGIN SOURCE: TauCeti/FieldTheory/RealClosure/AlgebraicClosed.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Algebraic closedness of the complexification

`finrank_eq_one_of_forall_isSquare` proves that a finite extension of a finite
square-closed extension of a real closed field is trivial. `isAlgClosed_of_forall_isSquare`
then proves algebraic closedness of that square-closed field. In particular,
`isAlgClosed_quadraticAlgebra` proves that `R[i] = QuadraticAlgebra R (-1) 0` is
algebraically closed. `Polynomial.natDegree_le_two_of_irreducible` bounds irreducible degrees
by two; the polynomial IVT development uses this bound.
Open `scoped TauCeti.RealClosure` to enable the algebraic-closedness instance on this
quadratic algebra.

The proof puts finite extensions inside a finite normal closure. The 2-group argument
then applies to the Galois group over a square-closed intermediate field.

The degree bound generalizes Mathlib's `Irreducible.natDegree_le_two` from
`Mathlib.Analysis.Complex.Polynomial.Basic`, following its root, minimal polynomial,
and finite-dimension proof over an arbitrary real closed field.

## References

The algebraic argument uses a Sylow 2-subgroup of the Galois group; see Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 5](https://www.math.uni-konstanz.de/algebra/WS0910/Notes05.pdf),
Theorem 2.2.
-/

public section

namespace TauCeti.RealClosure

open Module IntermediateField

variable {R C L : Type*} [Field R] [IsRealClosed R] [Field C] [Algebra R C]
    [FiniteDimensional R C] [Field L] [Algebra R L] [Algebra C L]
    [IsScalarTower R C L] [FiniteDimensional C L]

include R in
/-- Every finite extension of a finite square-closed extension of a real
closed field is trivial. -/
theorem finrank_eq_one_of_forall_isSquare (hsq : ∀ x : C, IsSquare x) :
    finrank C L = 1 := by
  first
  | let M := AlgebraicClosure L
    have : FiniteDimensional R L := FiniteDimensional.trans R C L
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap R L).injective
    have : IsGalois R M := { }
    let N := normalClosure R L M
    let : Algebra C N := ((algebraMap L N).comp (algebraMap C L)).toAlgebra
    have : IsScalarTower C L N := .of_algebraMap_eq' rfl
    have : IsScalarTower R C N := .of_algebraMap_eq' (by
      rw [IsScalarTower.algebraMap_eq R L N, IsScalarTower.algebraMap_eq R C L]
      rfl)
    have hN : Module.finrank C N = 1 := finrank_eq_one_of_isGalois_of_forall_isSquare (R := R) hsq
    exact Nat.eq_one_of_dvd_one (hN ▸ finrank_dvd_finrank_right C L N)

include R in
/-- A finite square-closed extension of a real closed field is algebraically closed. -/
theorem isAlgClosed_of_forall_isSquare (hsq : ∀ x : C, IsSquare x) : IsAlgClosed C := by
  first
  | apply IsAlgClosed.of_exists_root
    intro p _ hp
    have : Fact (Irreducible p) := ⟨hp⟩
    have : FiniteDimensional C (AdjoinRoot p) :=
      (AdjoinRoot.powerBasis hp.ne_zero).finite
    have hdim := finrank_eq_one_of_forall_isSquare (R := R) (L := AdjoinRoot p) hsq
    have hdeg : p.natDegree = 1 := by
      rwa [(AdjoinRoot.powerBasis hp.ne_zero).finrank] at hdim
    exact Polynomial.exists_root_of_degree_eq_one
      ((Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hdeg)

/-- The complexification `R[i]` of a real closed field is algebraically closed. -/
scoped instance isAlgClosed_quadraticAlgebra : IsAlgClosed (QuadraticAlgebra R (-1) 0) :=
  isAlgClosed_of_forall_isSquare (R := R) QuadraticAlgebra.isSquare

open _root_.Polynomial in
/-- Irreducible polynomials over a real closed field have degree at most two. -/
theorem _root_.Polynomial.natDegree_le_two_of_irreducible (p : R[X]) (hp : Irreducible p) :
    p.natDegree ≤ 2 := by
  first
  | obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero
      (QuadraticAlgebra R (-1) 0) p (degree_pos_of_irreducible hp).ne'
    have heq := minpoly.eq_of_irreducible hp hz
    have hdeg : p.natDegree = (minpoly R z).natDegree := by
      rw [← heq, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))]
    rw [hdeg]
    exact (minpoly.natDegree_le z).trans_eq (QuadraticAlgebra.finrank_eq_two _ _)

end TauCeti.RealClosure
end -- closes the original EOF section from source line 38
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/FieldTheory/RealClosure/AlgebraicClosed.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/LinearFactor.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The linear factor `X - C x`, and its reverse

Linear factors, scalar factorizations, and the full power of a root factor.
Over an ordered field, a polynomial of degree at most one has constant sign on a root-free interval.

The *reversed* factor `C x - X` — the shape that arises as `x - θ` in `AdjoinRoot f` — has degree
`1`, like `X - C x` itself, which is the form Mathlib states.

A polynomial of degree at most one with root `x` is `C γ * (X - C x)` for a single scalar `γ`.
Writing it as `C a * X + C b`, the root condition gives `a * x + b = 0`, which identifies the
constant term and factors the polynomial. This works over noncommutative rings, with the scalar
factor on the left.

Factoring out the full multiplicity of a root of a nonzero polynomial leaves a cofactor
that does not vanish at the root.

## Main results

* `Polynomial.modByMonic_X_sub_C_eq_zero`: division by a central linear factor has zero
  remainder at a root.
* `Polynomial.natDegree_C_sub_X`: the reversed linear factor `C x - X` has degree `1`.
* `Polynomial.exists_eq_C_mul_X_sub_C_of_natDegree_le_one`: a polynomial of `natDegree ≤ 1` with
  root `x` is `C γ * (X - C x)` for some `γ`.
* `Polynomial.eval_mul_pos_of_natDegree_le_one_of_no_roots`: constant nonzero sign on a root-free
  closed interval for polynomials of degree at most one.
* `Polynomial.derivative_root_factors`: factor the derivative of a polynomial with two root powers.
* `Polynomial.IsRoot.exists_eq_pow_succ_mul`: factor out a positive power of `X - C x`, leaving a
  cofactor nonzero at `x`.
* `Polynomial.rootMultiplicity_add_eq_left_of_dvd`: adding a multiple of a higher power of
  `X - C x` leaves the root multiplicity at `x` unchanged.
* `Polynomial.rootMultiplicity_neg`: negating a polynomial leaves its root multiplicities
  unchanged.

## Provenance

The statement of `exists_eq_C_mul_X_sub_C_of_natDegree_le_one` generalizes the commutative-ring
result adapted from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, revision `66889eada51a`),
`EllipticCurves/Mathlib/Basic.lean`.
Its consumer is the `x - T` descent map of
`TauCeti/AlgebraicGeometry/EllipticCurve/MordellWeil/XSubT.lean`, where it pins down the line
through a `2`-torsion point.
-/

public section

namespace Polynomial

variable {R : Type*} [Ring R]

/-- Division by `X - c` leaves no remainder at a root `c` that commutes with every coefficient. -/
theorem modByMonic_X_sub_C_eq_zero {B : Type*} [Ring B] {p : B[X]} {c : B}
    (hc : ∀ b, Commute c b) (hp : p.eval c = 0) : p %ₘ (Polynomial.X - C c) = 0 := by
  first
  | nontriviality B
    have hd := degree_modByMonic_lt p (monic_X_sub_C c)
    rw [degree_X_sub_C] at hd
    have hr := eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.mp hd)
    have he := congrArg (Polynomial.eval c) (modByMonic_add_div p (Polynomial.X - C c))
    rw [hr] at he
    simp only [eval_add, eval_C, sub_mul, Polynomial.X_mul, eval_sub, eval_mul_X,
      eval_C_mul, (hc _).eq, sub_self, add_zero, hp] at he
    rw [hr, he, C_0]

/-- The reversed linear polynomial `C x - X` has degree `1`, like `X - C x`. -/
@[simp]
theorem natDegree_C_sub_X {R : Type*} [Ring R] [Nontrivial R] (x : R) :
    (C x - X).natDegree = 1 := by
  first
  | rw [natDegree_sub, natDegree_X_sub_C]

/-- A polynomial of degree at most one with prescribed root `x` is a left scalar multiple of
`X - C x`, over any ring. -/
lemma exists_eq_C_mul_X_sub_C_of_natDegree_le_one {p : R[X]} (hdeg : p.natDegree ≤ 1)
    {x : R} (hx : p.IsRoot x) :
    ∃ γ, p = C γ * (X - C x) := by
  first
  | obtain ⟨a, b, hp⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
    have hx' : a * x + b = 0 := by
      simpa only [IsRoot, hp, eval_add, eval_C_mul, eval_C, eval_X] using hx
    refine ⟨a, ?_⟩
    rw [hp, mul_sub, ← C_mul, eq_neg_of_add_eq_zero_right hx', map_neg, sub_eq_add_neg]

/-- A root of a nonzero polynomial factors out with positive multiplicity and a cofactor
that does not vanish at the root. -/
theorem IsRoot.exists_eq_pow_succ_mul {A : Type*} [CommRing A] {p : A[X]} {a : A}
    (ha : p.IsRoot a) (hp : p ≠ 0) :
    ∃ m : ℕ, ∃ q : A[X], p = (X - C a) ^ (m + 1) * q ∧ q.eval a ≠ 0 := by
  first
  | obtain ⟨q, hq, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hp).mpr ha).ne'
    exact ⟨m, q, by simpa only [hm] using hq, fun h => hn (dvd_iff_isRoot.mpr h)⟩

/-- Adding a multiple of a higher power of `X - C a` does not change the root multiplicity
at `a` of a nonzero polynomial. -/
theorem rootMultiplicity_add_eq_left_of_dvd {A : Type*} [Ring A] {p q : A[X]} {a : A}
    (hp : p ≠ 0) (hq : (X - C a) ^ (p.rootMultiplicity a + 1) ∣ q) :
    (p + q).rootMultiplicity a = p.rootMultiplicity a := by
  first
  | have hpq : p + q ≠ 0 := by
      intro h
      rw [eq_neg_of_add_eq_zero_right h, dvd_neg] at hq
      exact pow_rootMultiplicity_not_dvd hp a hq
    refine le_antisymm ?_ ?_
    · rw [rootMultiplicity_le_iff hpq]
      intro h
      exact pow_rootMultiplicity_not_dvd hp a (by simpa using dvd_sub h hq)
    · apply (le_rootMultiplicity_iff hpq).mpr
      exact dvd_add (pow_rootMultiplicity_dvd p a) ((pow_dvd_pow _ (Nat.le_succ _)).trans hq)

/-- Negating a polynomial does not change its root multiplicity at any point. -/
@[simp]
theorem rootMultiplicity_neg (p : R[X]) (a : R) :
    (-p).rootMultiplicity a = p.rootMultiplicity a := by
  first
  | classical
    simp [rootMultiplicity_eq_multiplicity, multiplicity_neg]

/-- A polynomial of degree at most one has constant nonzero sign on an interval without a root. -/
theorem eval_mul_pos_of_natDegree_le_one_of_no_roots {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : R[X]} (hdeg : p.natDegree ≤ 1) {a b : R}
    (hab : a ≤ b) (hroot : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0) :
    0 < p.eval a * p.eval b := by
  first
  | by_cases hd0 : p.natDegree = 0
    · have hs : p.eval b = p.eval a := by rw [eq_C_of_natDegree_eq_zero hd0]; simp
      rw [hs]
      exact mul_self_pos.mpr (hroot a ⟨le_rfl, hab⟩)
    have hd1 : p.natDegree = 1 := by omega
    have hd : p.degree = 1 := (degree_eq_iff_natDegree_eq_of_pos (by decide)).mpr hd1
    obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one hd
    obtain ⟨c, hc⟩ := exists_eq_C_mul_X_sub_C_of_natDegree_le_one hdeg hr
    have hcne : c ≠ 0 := by
      intro hz
      apply hroot a ⟨le_rfl, hab⟩
      simp [hc, hz]
    have hprod : 0 < (a - r) * (b - r) := by
      rcases lt_or_ge r a with h | h
      · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans_le hab))
      · have hb : b < r := by
          by_contra! hb
          exact hroot r ⟨h, hb⟩ hr
        exact mul_pos_of_neg_of_neg (sub_neg.mpr (hab.trans_lt hb)) (sub_neg.mpr hb)
    simp only [hc, eval_mul, eval_C, eval_sub, eval_X]
    convert mul_pos (mul_self_pos.mpr hcne) hprod using 1
    ring

/-- Factor the derivative after removing the powers contributed by two roots. -/
theorem derivative_root_factors {A : Type*} [CommRing A] (a b : A) (m n : ℕ) (r : A[X]) :
    ((X - C a) ^ (m + 1) * ((X - C b) ^ (n + 1) * r)).derivative =
      (X - C a) ^ m * (X - C b) ^ n *
        (C ((m : A) + 1) * (X - C b) * r + C ((n : A) + 1) * (X - C a) * r +
          (X - C a) * (X - C b) * r.derivative) := by
  first
  | simp only [derivative_mul, derivative_pow_succ, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one]
    simp only [pow_succ]
    ring

end Polynomial

end
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/LinearFactor.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/QuadraticDiscriminant.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/


/-!
# Non-negativity of a binary quadratic form and its discriminant

Mathlib's `discrim_le_zero` shows that a quadratic polynomial over a linearly ordered field which
is non-negative at every point of the field has non-positive discriminant. This file supplies two
facts about the homogeneous two-variable form `a * x ^ 2 + b * x * y + c * y ^ 2` that it does not
give: the reverse implication, and an integral version whose hypothesis is much weaker. It also
records two elementary facts about discriminants used for positive definite integral forms: a
negative discriminant together with `0 ≤ a` forces `0 < a`, and an integral discriminant is `0` or
`1` modulo `4`.

The integral version is the substantial one, and it is worth being precise about what makes it
substantial. Over a *field*, non-negativity along a single line `y = y₀ ≠ 0` already forces
`discrim a b c ≤ 0`: the restriction is a quadratic in `x`, so `discrim_le_zero` applies and the
resulting `y₀ ^ 2 * discrim a b c ≤ 0` may be divided by `y₀ ^ 2`. Over `ℤ` the same hypothesis
with `x` ranging over the *integers* is strictly weaker, and is genuinely not enough: the map
`x ↦ x ^ 2 - x` is non-negative at every integer, yet `discrim 1 (-1) 0 = 1 > 0`, which is
`forall_int_nonneg_and_discrim_pos` below. `Int.discrim_le_zero_of_nonneg_of_lt_abs` says that one
extra condition — that `|y₀|` exceed the leading coefficient — repairs this, with no further
quantification needed.

Together with the reverse implication this gives the upgrade that motivates the file: a form known
to be non-negative only on some sparse subset of `ℤ ⨯ ℤ` — the locus where a fixed prime divides
neither coordinate — is non-negative everywhere.
`Int.discrim_le_zero_of_nonneg_of_not_dvd_of_not_dvd` pins the discriminant from that locus alone,
and `nonneg_of_discrim_le_zero` then propagates the conclusion to every `(x, y)`.

## Main results

* `nonneg_of_discrim_le_zero`: `0 < a` and `discrim a b c ≤ 0` give `0 ≤ a x² + b x y + c y²`.
* `discrim_pos_of_exists_pos_of_exists_neg`: representing both signs forces positive discriminant.
* `Int.discrim_le_zero_of_nonneg_of_lt_abs`: for `a < |y|`, and with no sign condition on `a`,
  non-negativity of `a x² + b x y + c y²` in `x` alone forces `discrim a b c ≤ 0`.
* `Int.discrim_le_zero_of_nonneg_of_not_dvd_of_not_dvd`: the same conclusion from non-negativity
  on `{(x, y) : d ∤ x ∧ d ∤ y}`, for any non-unit `d`.
* `pos_of_nonneg_of_discrim_lt_zero`: a quadratic of negative discriminant with `0 ≤ a` has
  `0 < a`.
* `Int.discrim_emod_four`: `discrim a b c % 4 = b % 2`, so an integral discriminant is `0` or `1`
  modulo `4`.
* `TauCeti.not_dvd_two_mul_mul_add_of_not_dvd_discrim`: a root modulo `p` of a quadratic whose
  discriminant is not divisible by `p` is simple, that is `p ∤ 2 a x + b`;
  `TauCeti.not_dvd_two_mul_add_of_not_dvd_sq_add_four_mul` is the case of the monic quadratic
  `x² + b x − c`.

The two `Int.discrim_le_zero_…` results are proved from a common lemma in which `x` runs over an
arithmetic progression rather than all of `ℤ`. Only one `x` is ever used — the member of the
progression nearest the minimum of the restricted form — so thinning the line to gap `m` costs
exactly a factor `m` in the height hypothesis, which the choice of `y` absorbs; `m = 1` is the full
line.

The weaker hypothesis constraining only `y` is not stated separately: it is strictly stronger
than the one above, so a caller holding it applies the same theorem through
`fun x y _ hy => h x y hy`.

## Provenance

Ported from the AINTLIB `HasseWeil` project (Apache-2.0), revision `513e83879e2f`, file
`HasseWeil/WeilPairing/Discriminant.lean`, declarations `exists_int_balanced`,
`qf_nonneg_of_nonneg_on_coprime` and `qf_nonneg_of_nonneg_on_coprime_both`. The statements here
are strictly stronger: the form is arbitrary rather than `q r² − t r s + s²`, no primality is
assumed, and a single `y` replaces an infinite family of prime powers.

The source proves its two locus results independently, the `d ∤ y` one by an infinite family of
prime powers together with a balanced-remainder lemma. Neither is reproduced. The `d ∤ y`
statement is not carried at all: it follows from the `d ∤ x ∧ d ∤ y` one in a line, its hypothesis
being the stronger of the two. The balanced remainder it needed is Mathlib's `round`.

## References

* Silverman, *The Arithmetic of Elliptic Curves*, V.1.2 — the Cauchy–Schwarz step that turns
  positivity of the degree form on a rank-two lattice into the Hasse inequality of V.1.1.
-/

public section

/-- A binary quadratic form with positive leading coefficient and non-positive discriminant is
non-negative. This is the implication opposite to Mathlib's `discrim_le_zero`, stated for the
homogeneous two-variable form and over a linearly ordered commutative ring rather than a field.
The hypothesis `0 < a` cannot be dropped: `discrim 0 0 (-1) = 0`, while `- y ^ 2` is negative. -/
theorem nonneg_of_discrim_le_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b c : R} (ha : 0 < a) (hd : discrim a b c ≤ 0) (x y : R) :
    0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  first
    -- The completed square `4a·Q = (2ax + by)² + (4ac − b²)y²` uses no division.
  | have hb : 0 ≤ 4 * a * c - b ^ 2 := by rw [discrim] at hd; linarith
    nlinarith [sq_nonneg (2 * a * x + b * y), mul_nonneg hb (sq_nonneg y)]

/-- A homogeneous binary quadratic form which represents both a positive and a negative value
has positive discriminant. The statement needs no division or nondegeneracy hypothesis. -/
theorem discrim_pos_of_exists_pos_of_exists_neg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b c : R}
    (hpos : ∃ x y, 0 < a * x ^ 2 + b * x * y + c * y ^ 2)
    (hneg : ∃ x y, a * x ^ 2 + b * x * y + c * y ^ 2 < 0) : 0 < discrim a b c := by
  first
  | by_contra! hd
    obtain ⟨xp, yp, hp⟩ := hpos
    obtain ⟨xn, yn, hn⟩ := hneg
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have h := nonneg_of_discrim_le_zero (neg_pos.mpr ha)
        ((discrim_neg a b c).symm ▸ hd) xp yp
      nlinarith
    · subst a
      have hb : b = 0 := by
        rw [discrim] at hd
        nlinarith [sq_nonneg b]
      subst b
      simp only [zero_mul, zero_add] at hp hn
      rcases le_or_gt c 0 with hc | hc
      · exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg yp))
      · exact hn.not_ge (mul_nonneg hc.le (sq_nonneg yn))
    · exact hn.not_ge (nonneg_of_discrim_le_zero ha hd xn yn)

/-- A quadratic of negative discriminant with a non-negative leading coefficient has a positive
one: at `a = 0` the discriminant is `b ^ 2`, which is not negative. -/
theorem pos_of_nonneg_of_discrim_lt_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b c : R} (ha : 0 ≤ a) (hd : discrim a b c < 0) : 0 < a :=
  ha.lt_of_ne' fun ha ↦ hd.not_ge <| by simp [discrim, ha, sq_nonneg]

/-- Some member of the progression `x₀ + m * ℤ` puts `2 a x + z` within `a * m` of zero, for any
constant `z`.

This is the point-selection step of `discrim_le_zero_of_pos_of_nonneg_on_progression`, and the
source of the factor `m` in that theorem's height hypothesis. There `z` is the form's `b * y`,
which enters only as a constant. -/
private theorem exists_abs_two_mul_add_le {a m x₀ z : ℤ} (ha : 0 < a) (hm : 0 < m) :
    ∃ k : ℤ, |2 * a * (x₀ + m * k) + z| ≤ a * m := by
  first
    -- take the member nearest the value that would make `2 a x + z` vanish: the rounding error is
    -- at most a half, and the progression's gap scales it by `2 a m`
  | have ham : (0 : ℚ) < 2 * (a : ℚ) * (m : ℚ) := by
      positivity
    set t : ℚ := (-(z : ℚ) - 2 * (a : ℚ) * (x₀ : ℚ)) / (2 * (a : ℚ) * (m : ℚ)) with htdef
    refine ⟨round t, ?_⟩
    have hcast : ((2 * a * (x₀ + m * round t) + z : ℤ) : ℚ)
        = 2 * (a : ℚ) * (m : ℚ) * ((round t : ℚ) - t) := by
      rw [htdef]; field_simp; push_cast; ring
    have hq : |((2 * a * (x₀ + m * round t) + z : ℤ) : ℚ)| ≤ ((a * m : ℤ) : ℚ) := by
      rw [hcast, abs_mul, abs_of_pos ham]
      push_cast
      nlinarith [abs_sub_round t, abs_nonneg ((round t : ℚ) - t), abs_sub_comm (round t : ℚ) t]
    exact_mod_cast hq

/-- **An arithmetic progression of large enough height pins the discriminant.** If a binary
quadratic form over `ℤ` with positive leading coefficient `a` is non-negative at `(x, y)` for a
fixed `y` and every `x` in the progression `x₀ + m * ℤ`, and `a * m < |y|`, then
`discrim a b c ≤ 0`.

The height hypothesis carries a factor `m` that the single-line version does not; `m = 1` is the
full line. -/
private theorem discrim_le_zero_of_pos_of_nonneg_on_progression {a b c m x₀ y : ℤ} (ha : 0 < a)
    (hm : 0 < m) (hy : a * m < |y|)
    (h : ∀ k : ℤ, 0 ≤ a * (x₀ + m * k) ^ 2 + b * (x₀ + m * k) * y + c * y ^ 2) :
    discrim a b c ≤ 0 := by
  first
    -- Only one `x` is used: the member of the progression nearest the minimum of the restricted
    -- form, which satisfies `|2 a x + b y| ≤ a * m`. That is why thinning the line to gap `m` costs
    -- exactly a factor `m` in the height.
  | by_contra! hcon
    rw [discrim] at hcon
    obtain ⟨k, hxa⟩ := exists_abs_two_mul_add_le (x₀ := x₀) (z := b * y) ha hm
    set x : ℤ := x₀ + m * k
    have hsq : (2 * a * x + b * y) ^ 2 ≤ (a * m) ^ 2 := by
      have habs := abs_le.mp hxa
      nlinarith [habs.1, habs.2]
    -- `a * m < |y|` makes the `(4ac − b²)y²` term outweigh it, so the form is negative at `(x, y)`.
    have ham0 : 0 < a * m := by positivity
    have hy2 : (a * m) ^ 2 < y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    have hkey : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2)
        = (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
    nlinarith [h k, hsq, hy2, hkey]

/-- A form with negative leading coefficient is eventually negative along any progression, so the
non-negativity hypothesis is unsatisfiable. -/
private theorem not_forall_nonneg_on_progression_of_neg {a b c m x₀ y : ℤ} (ha : a < 0)
    (hm : 0 < m) :
    ¬ ∀ k : ℤ, 0 ≤ a * (x₀ + m * k) ^ 2 + b * (x₀ + m * k) * y + c * y ^ 2 := fun h => by
  have hA0 : 0 ≤ |b * y| := abs_nonneg _
  have hB0 : 0 ≤ |c * y ^ 2| := abs_nonneg _
  set M : ℤ := |b * y| + |c * y ^ 2| + 1
  have hM1 : 1 ≤ M := by omega
  -- The progression reaches past `M`, and there the square already dominates the rest.
  set k : ℤ := M + |x₀| with hk
  have hk0 : 0 ≤ k := by have := abs_nonneg x₀; omega
  set x : ℤ := x₀ + m * k with hx
  have hxM : M ≤ x := by
    first
    | have h1 : k ≤ m * k := le_mul_of_one_le_left hk0 hm
      have h2 : -|x₀| ≤ x₀ := neg_abs_le x₀
      rw [hx, hk] at *
      linarith
  have h1 : a * x ^ 2 ≤ -(x ^ 2) := by nlinarith [sq_nonneg x]
  have h2 : b * x * y ≤ |b * y| * x := by
    first
    | nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self (b * y))) (by linarith : (0 : ℤ) ≤ x)]
  have h3 : c * y ^ 2 ≤ |c * y ^ 2| := le_abs_self _
  have h4 : |b * y| * x + |c * y ^ 2| + 1 ≤ x ^ 2 := by nlinarith
  linarith [h k]

/-- A form with zero leading coefficient is linear along a progression, so non-negativity there
forces the slope `b * y * m` to vanish; with `y ≠ 0` and `0 < m` that makes `b = 0`. -/
private theorem eq_zero_of_forall_nonneg_on_progression_of_ne {b c m x₀ y : ℤ} (hy : y ≠ 0)
    (hm : 0 < m)
    (h : ∀ k : ℤ, 0 ≤ 0 * (x₀ + m * k) ^ 2 + b * (x₀ + m * k) * y + c * y ^ 2) : b = 0 := by
  first
  | by_contra hb
    set C : ℤ := b * y * x₀ + c * y ^ 2 with hC
    have hid : ∀ k : ℤ, 0 * (x₀ + m * k) ^ 2 + b * (x₀ + m * k) * y + c * y ^ 2
        = b * y * m * k + C := fun k => by rw [hC]; ring
    have hC0 : 0 ≤ |C| := abs_nonneg _
    have hCle : C ≤ |C| := le_abs_self _
    have hpos : 0 < (b * y * m) ^ 2 := by positivity
    -- At this `k` the linear term is `-(|C| + 1) * (b y m)²`, which the constant cannot offset.
    have hx := h (-((|C| + 1) * (b * y * m)))
    rw [hid] at hx
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ |C| + 1)
      (by linarith : (0 : ℤ) ≤ (b * y * m) ^ 2 - 1)]

/-- **A progression of large enough height pins the discriminant, whatever the sign of `a`.** No
sign hypothesis on `a` is needed; this is the form both public theorems specialise. -/
private theorem discrim_le_zero_of_nonneg_on_progression {a b c m x₀ y : ℤ} (hm : 0 < m)
    (hy : a * m < |y|)
    (h : ∀ k : ℤ, 0 ≤ a * (x₀ + m * k) ^ 2 + b * (x₀ + m * k) * y + c * y ^ 2) :
    discrim a b c ≤ 0 := by
  first
    -- A negative leading coefficient makes the hypothesis unsatisfiable; a zero one collapses the
    -- form to a linear function, forcing `b = 0`; a positive one is the case that does the work.
  | rcases lt_trichotomy a 0 with ha | ha | ha
    · exact absurd h (not_forall_nonneg_on_progression_of_neg ha hm)
    · subst ha
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy
      rw [discrim, eq_zero_of_forall_nonneg_on_progression_of_ne hy0 hm h]
      simp
    · exact discrim_le_zero_of_pos_of_nonneg_on_progression ha hm hy h

/-- **A single line of large enough height pins the discriminant.** If a binary quadratic form
over `ℤ` is non-negative at `(x, y)` for a fixed `y` with `a < |y|` and every integer `x`, then
`discrim a b c ≤ 0`, that is `b ^ 2 ≤ 4 * a * c`.

No sign hypothesis on `a` is needed. A negative leading coefficient makes the hypothesis
unsatisfiable, and a zero one collapses the form to a linear function of `x`, forcing `b = 0`.

The height hypothesis `a < |y|` is necessary, not an artefact of the proof: without it the
integer-valued hypothesis is strictly weaker than its field counterpart, as
`forall_int_nonneg_and_discrim_pos` witnesses. -/
theorem Int.discrim_le_zero_of_nonneg_of_lt_abs {a b c y : ℤ} (hy : a < |y|)
    (h : ∀ x : ℤ, 0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2) : discrim a b c ≤ 0 :=
  -- The whole line is the progression of gap `1` through `0`.
  discrim_le_zero_of_nonneg_on_progression (x₀ := 0) one_pos (by simpa using hy)
    fun k => by simpa using h k

/-- The height hypothesis of `Int.discrim_le_zero_of_nonneg_of_lt_abs` cannot be dropped:
`x ↦ x ^ 2 - x` is non-negative at every integer, yet its discriminant is positive. Here the
leading coefficient and `|y|` are both `1`, so `a < |y|` fails by exactly one. -/
private theorem forall_int_nonneg_and_discrim_pos :
    (∀ x : ℤ, 0 ≤ 1 * x ^ 2 + (-1) * x * 1 + 0 * 1 ^ 2) ∧ 0 < discrim (1 : ℤ) (-1) 0 := by
  first
  | refine ⟨fun x => ?_, by norm_num [discrim]⟩
    rcases le_or_gt x 0 with hx | hx
    · nlinarith
    · nlinarith [Int.add_one_le_iff.mpr hx]

/-- Every member of the progression `1 + max |d| 2 * ℤ` avoids the multiples of a non-unit `d`.

The modulus is `|d|` in the intended case, `2` being needed only for `d = 0`: there the multiples
of `d` are `{0}` alone, and what has to be said is that `1 + 2 * k` is odd, hence nonzero. -/
private theorem not_dvd_one_add_max_mul {d : ℤ} (hd : ¬ IsUnit d) (k : ℤ) :
    ¬ d ∣ 1 + max |d| 2 * k := by
  first
  | intro hdvd
    rcases eq_or_ne d 0 with rfl | hd0
    · rw [zero_dvd_iff] at hdvd
      rw [abs_zero, max_eq_right (by norm_num)] at hdvd
      omega
    · have hd2 : 1 < |d| := by
        have h1 : d.natAbs ≠ 1 := fun hh => hd (Int.isUnit_iff_natAbs_eq.mpr hh)
        have h0 : d.natAbs ≠ 0 := fun hh => hd0 (Int.natAbs_eq_zero.mp hh)
        have : (1 : ℤ) < (d.natAbs : ℤ) := by
          exact_mod_cast Nat.lt_of_le_of_ne (by omega) (by omega)
        rwa [Int.abs_eq_natAbs]
      rw [max_eq_left (by omega), add_comm] at hdvd
      have hd1 : d ∣ (1 : ℤ) :=
        (dvd_add_right (((dvd_abs d d).mpr dvd_rfl).mul_right k)).mp hdvd
      exact absurd (Int.le_of_dvd one_pos ((abs_dvd d 1).mpr hd1)) (by omega)

/-- **The locus where `d` divides neither coordinate pins the discriminant.** If a binary
quadratic form over `ℤ` is non-negative at every `(x, y)` with `d ∤ x` and `d ∤ y`, for a non-unit
`d`, then `discrim a b c ≤ 0`.

The one-coordinate variant, constraining only `y`, is not stated separately: its hypothesis holds
on a strictly larger set of points, so it is the stronger of the two and a caller holding it
applies this theorem through `fun x y _ hy => h x y hy`. The implication does not run the other
way, and it is this form that an elliptic curve supplies, the pencil `r π − s` being known to be
an isogeny only away from both coordinates.

`d = 0` is allowed, the hypothesis then being non-negativity at every `(x, y)` with `x ≠ 0` and
`y ≠ 0`. -/
theorem Int.discrim_le_zero_of_nonneg_of_not_dvd_of_not_dvd {a b c d : ℤ} (hd : ¬ IsUnit d)
    (h : ∀ x y : ℤ, ¬ d ∣ x → ¬ d ∣ y → 0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2) :
    discrim a b c ≤ 0 := by
  first
    -- Both coordinates run over `1 + max |d| 2 * ℤ`, every member of which avoids the multiples of
    -- `d`; the widened gap costs a factor `max |d| 2` in the height, which the choice of `y` absorbs.
  | set m : ℤ := max |d| 2 with hmdef
    have hm2 : 2 ≤ m := le_max_right _ _
    have hm0 : 0 < m := by omega
    have hdm : ∀ k : ℤ, ¬ d ∣ 1 + m * k := fun k => by rw [hmdef]; exact not_dvd_one_add_max_mul hd k
    -- One second coordinate serves every case: it avoids `d` and clears the widened height bound.
    have hA : 0 ≤ |a| := abs_nonneg a
    have haA : a ≤ |a| := le_abs_self a
    have hAm : 0 ≤ |a| * m := mul_nonneg hA hm0.le
    set y : ℤ := 1 + m * (|a| * m) with hy
    have hmm : 0 ≤ m * (|a| * m) := mul_nonneg hm0.le hAm
    have hy0 : 0 < y := by rw [hy]; linarith
    have hheight : a * m < |y| := by
      rw [abs_of_pos hy0, hy]
      have h1 : a * m ≤ |a| * m := mul_le_mul_of_nonneg_right haA hm0.le
      have h2 : |a| * m ≤ m * (|a| * m) := by nlinarith
      linarith
    have hyd : ¬ d ∣ y := hdm _
    exact discrim_le_zero_of_nonneg_on_progression hm0 hheight fun k => h _ y (hdm k) hyd


/-- The discriminant `b² - 4 a c` of integers `a`, `b`, `c` leaves the remainder `b % 2` on
division by `4`, so it is `0` or `1` modulo `4`. -/
@[simp]
theorem Int.discrim_emod_four (a b c : ℤ) : discrim a b c % 4 = b % 2 := by
  first
  | rw [discrim, mul_assoc, Int.sub_mul_emod_self_left, Int.sq_emod_four]

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- A root modulo `p` of a quadratic whose discriminant is not divisible by `p` is simple: the
derivative `2 a x + b` is not divisible by `p`, since
`(2 a x + b)² = 4 a (a x² + b x + c) + discrim a b c`. -/
theorem not_dvd_two_mul_mul_add_of_not_dvd_discrim {p a b c x : R}
    (hd : ¬ p ∣ discrim a b c) (hx : p ∣ a * (x * x) + b * x + c) : ¬ p ∣ 2 * a * x + b :=
  fun h ↦ hd <| by
    rw [show discrim a b c = (2 * a * x + b) ^ 2 - 4 * a * (a * (x * x) + b * x + c) by
      rw [discrim]; ring]
    exact dvd_sub (dvd_pow h two_ne_zero) (hx.mul_left _)

/-- A root modulo `p` of the monic quadratic `x² + b x − c` is simple when `p ∤ b² + 4 c`: the
derivative `2 x + b` is not divisible by `p`. This is
`TauCeti.not_dvd_two_mul_mul_add_of_not_dvd_discrim` for the monic quadratic, whose discriminant
is `b² + 4 c`. -/
theorem not_dvd_two_mul_add_of_not_dvd_sq_add_four_mul {p b c x : R} (hd : ¬ p ∣ b ^ 2 + 4 * c)
    (hx : p ∣ x ^ 2 + b * x - c) : ¬ p ∣ 2 * x + b := by
  first
  | simpa using not_dvd_two_mul_mul_add_of_not_dvd_discrim (a := 1) (c := -c)
      (by rwa [discrim, mul_neg, sub_neg_eq_add, mul_one]) (by rwa [one_mul, ← sq, ← sub_eq_add_neg])

end TauCeti
end -- closes the original EOF section from source line 84
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/QuadraticDiscriminant.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/QuadraticDiscriminant.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Separability and splitting criteria for quadratic polynomials

Mathlib's `Mathlib/Algebra/QuadraticDiscriminant.lean` works with the *equation*
`a x² + b x + c = 0` and relates its solutions to `discrim a b c = b² - 4 a c`. This file reads
those facts back as statements about the *polynomial* `C a * X ^ 2 + C b * X + C c`. Wherever a
statement mentions the discriminant it uses Mathlib's `discrim` rather than its expansion, so
that Mathlib's discriminant API applies to it directly; the two criteria phrased by a root or by
an Artin-Schreier condition mention no discriminant at all.

Over an ordered commutative ring, `TauCeti.quadratic_pos_iff_of_discrim_neg` and
`TauCeti.quadratic_neg_iff_of_discrim_neg` identify the sign of a quadratic with negative
discriminant from its leading coefficient.

Over a field, with `a ≠ 0`:

* `Polynomial.separable_quadratic_iff_discrim_ne_zero`: separable exactly when `discrim a b c ≠ 0`;
* `Polynomial.splits_quadratic_iff_exists_root`: splits exactly when it has a root — the
  characteristic-free core the other two are read off from;
* `Polynomial.splits_quadratic_iff_isSquare`: away from characteristic two, splits exactly when
  `discrim a b c` is a square;
* `Polynomial.splits_quadratic_of_discrim_eq_zero`: over a perfect field, splits as soon as
  `discrim a b c = 0`;
* `Polynomial.exists_quadratic_eq_zero_and_two_mul_add_eq_zero_of_discrim_eq_zero`: over a perfect
  field, if `discrim a b c = 0` then some `x` is a root of the quadratic and of its derivative;
* `Polynomial.card_rootSet_quadratic_of_discrim_eq_zero`: if it splits and `discrim a b c = 0`, it
  has exactly one root;
* `Polynomial.splits_quadratic_iff_exists_artinSchreier_of_two_eq_zero`: in characteristic two,
  where the discriminant degenerates to `b²` (`discrim_eq_sq_of_two_eq_zero`) and the square-class
  criterion says nothing, splits exactly when the
  Artin-Schreier invariant `a c / b²` lies in the image of `z ↦ z² + z`, written division-free.
  Here `b ≠ 0` is also required, which by `separable_quadratic_iff_discrim_ne_zero` is separability.

Three statements need neither a field nor `a ≠ 0`, and are stated over a commutative (semi)ring:
`Polynomial.derivative_quadratic`, computing the derivative as `2 a X + b`; the Bézout-type
`Polynomial.sq_derivative_quadratic_sub_mul_eq_C_discrim`, `(P')² - 4 a P = C (discrim a b c)`; and
its consequence `Polynomial.separable_quadratic_of_isUnit_discrim`, that the quadratic is separable
whenever its discriminant is a unit. Over a field that last statement is one direction of
`Polynomial.separable_quadratic_iff_discrim_ne_zero`, in every characteristic.

The two splitting criteria are consumed by the node-polynomial criteria of
`TauCeti/AlgebraicGeometry/EllipticCurve/NodePolynomial.lean`, which advance
`TauCetiRoadmap/EllipticCurves/README.md` §Layer 5 (twists): whether the node polynomial of a
multiplicative reduction splits over the residue field is exactly whether that reduction is split.

Adapted from the FLT project (`ImperialCollegeLondon/FLT`,
`FLT/Mathlib/Algebra/Polynomial/QuadraticDiscriminant.lean` at the roadmap's pin `bc2fe8ff7396`,
FLT PR #1088, Apache 2.0). That file's own header reads `Authors: Kevin Buzzard, Claude`;
following this repository's convention for adapted material, the upstream authorship is credited
here rather than in the copyright header. Ported with the source's `@[expose]` dropped, and
without its companion `FLT/Mathlib/Algebra/Polynomial/Splits.lean`: that file's
`Splits.of_natDegree_le_two_of_isRoot` is superseded here by Mathlib's own
`Polynomial.Splits.of_natDegree_eq_two`, which the one consumer can use directly since it knows
the degree is exactly two.
-/

public section

/-- In characteristic two the discriminant degenerates to `b²`, since `4 = 0` kills the `a c`
term. This is why `splits_quadratic_iff_isSquare` says nothing there: `discrim a b c` is
automatically a square. -/
theorem discrim_eq_sq_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b c : R) :
    discrim a b c = b ^ 2 := by
  first
  | have h4 : (4 : R) = 0 := by linear_combination (2 : R) * h2
    rw [discrim]
    linear_combination -(a * c) * h4

namespace Polynomial

/-- The derivative of the quadratic `a X² + b X + c` is `2 a X + b`. -/
-- Deliberately not `@[simp]`: Mathlib's simp set already rewrites this left-hand side to
-- `C a * ((1 + 1) * X) + C b`, so the lemma is not in simp normal form and `simpNF` rejects it.
theorem derivative_quadratic {R : Type*} [CommSemiring R] (a b c : R) :
    derivative (C a * X ^ 2 + C b * X + C c) = 2 * C a * X + C b := by
  first
  | simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
      zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat]
    ring

/-- The Bézout-type identity `(P')² - 4 a · P = C (discrim a b c)` for the quadratic
`P = a X² + b X + c`: the discriminant is an explicit `R[X]`-combination of `P` and its
derivative, which is what makes it a coprimality witness in
`separable_quadratic_of_isUnit_discrim`. -/
theorem sq_derivative_quadratic_sub_mul_eq_C_discrim {R : Type*} [CommRing R] (a b c : R) :
    derivative (C a * X ^ 2 + C b * X + C c) ^ 2
      - 4 * C a * (C a * X ^ 2 + C b * X + C c) = C (discrim a b c) := by
  first
  | rw [derivative_quadratic, discrim]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring

/-- A quadratic `a X² + b X + c` over any commutative ring is separable as soon as `discrim a b c`
is a unit. No hypothesis on `a` is needed: once the discriminant is inverted, the Bézout-type
identity `sq_derivative_quadratic_sub_mul_eq_C_discrim` writes `1` as an `R[X]`-combination of the
polynomial and its derivative. -/
theorem separable_quadratic_of_isUnit_discrim {R : Type*} [CommRing R] {a b c : R}
    (h : IsUnit (discrim a b c)) : (C a * X ^ 2 + C b * X + C c).Separable := by
  first
  | set P := C a * X ^ 2 + C b * X + C c
    have hid : derivative P ^ 2 - 4 * C a * P = C (discrim a b c) :=
      sq_derivative_quadratic_sub_mul_eq_C_discrim a b c
    have hinv : C ((h.unit⁻¹ : Rˣ) : R) * C (discrim a b c) = 1 := by
      rw [← C_mul, h.val_inv_mul, C_1]
    rw [separable_def]
    exact ⟨-(C ((h.unit⁻¹ : Rˣ) : R) * 4 * C a), C ((h.unit⁻¹ : Rˣ) : R) * derivative P,
      by linear_combination C ((h.unit⁻¹ : Rˣ) : R) * hid + hinv⟩

/-- A quadratic polynomial `a X² + b X + c` (with `a ≠ 0`) over a field is separable exactly when
`discrim a b c` is nonzero. This holds in every characteristic; contrast
`splits_quadratic_iff_isSquare`, which asks for the discriminant to be a square rather than
nonzero, and only away from characteristic two. The reverse direction needs neither a field nor
`a ≠ 0`: it is `separable_quadratic_of_isUnit_discrim`. -/
theorem separable_quadratic_iff_discrim_ne_zero {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Separable ↔ discrim a b c ≠ 0 := by
  first
  | set P := C a * X ^ 2 + C b * X + C c with hP
    have hid : derivative P ^ 2 - 4 * C a * P = C (discrim a b c) :=
      sq_derivative_quadratic_sub_mul_eq_C_discrim a b c
    constructor
    · intro hsep hdisc
      rw [hdisc, map_zero] at hid
      have hdvd : P ∣ derivative P ^ 2 := ⟨4 * C a, by linear_combination hid⟩
      exact not_isUnit_of_natDegree_pos P (by rw [hP, natDegree_quadratic ha]; norm_num)
        (((separable_def P).mp hsep).pow_right.isUnit_of_dvd' dvd_rfl hdvd)
    · exact fun hdisc ↦ separable_quadratic_of_isUnit_discrim (isUnit_iff_ne_zero.mpr hdisc)

/-- A quadratic `a X² + b X + c` (`a ≠ 0`) over a field splits exactly when it has a root. This is
the characteristic-free core of the two split criteria below, which only restate "has a root":
`splits_quadratic_iff_isSquare` in terms of the discriminant, and
`splits_quadratic_iff_exists_artinSchreier_of_two_eq_zero` in terms of the Artin-Schreier
invariant `a c / b²`. -/
theorem splits_quadratic_iff_exists_root {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Splits ↔ ∃ x, a * x ^ 2 + b * x + c = 0 := by
  first
  | set p := C a * X ^ 2 + C b * X + C c with hp
    have hdeg : p.natDegree = 2 := natDegree_quadratic ha
    constructor
    · intro hs
      obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hdeg]; norm_num))
      refine ⟨x, ?_⟩
      simp only [hp, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
      linear_combination hx
    · rintro ⟨x, hx⟩
      refine Splits.of_natDegree_eq_two hdeg (x := x) ?_
      simp only [hp, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      linear_combination hx

/-- Over a field of characteristic `≠ 2`, a quadratic `a X² + b X + c` (with `a ≠ 0`) *splits*
exactly when `discrim a b c` is a square. Compare `separable_quadratic_iff_discrim_ne_zero`,
which asks for the discriminant to be nonzero rather than square, and holds in every
characteristic. -/
theorem splits_quadratic_iff_isSquare {k : Type*} [Field k] [NeZero (2 : k)] {a b c : k}
    (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Splits ↔ IsSquare (discrim a b c) := by
  first
  | rw [splits_quadratic_iff_exists_root ha]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨2 * a * x + b, by rw [discrim_eq_sq_of_quadratic_eq_zero (a := a) (b := b) (c := c)
        (x := x) (by linear_combination hx)]; ring⟩
    · rintro ⟨s, hs⟩
      obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨s, by rw [hs]⟩
      exact ⟨x, by linear_combination hx⟩

/-- Over a field of characteristic `2`, a quadratic `a X² + b X + c` with `a, b ≠ 0` splits
exactly when its Artin-Schreier invariant `a c / b²` lies in the image of `z ↦ z² + z`, written
division-free as `∃ z, b² (z² + z) = a c`. Here the square-class criterion
`splits_quadratic_iff_isSquare` says nothing, since `discrim a b c = b²` is automatically a
square; the hypothesis `b ≠ 0` is
exactly separability, by `separable_quadratic_iff_discrim_ne_zero`. -/
theorem splits_quadratic_iff_exists_artinSchreier_of_two_eq_zero {k : Type*} [Field k]
    (h2 : (2 : k) = 0) {a b c : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Splits ↔ ∃ z, b ^ 2 * (z ^ 2 + z) = a * c := by
  first
  | rw [splits_quadratic_iff_exists_root ha]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨a * x / b, ?_⟩
      field_simp
      linear_combination hx - c * h2
    · rintro ⟨z, hz⟩
      refine ⟨b * z / a, ?_⟩
      field_simp
      linear_combination hz + a * c * h2

/-- Over a perfect field, a quadratic `a X² + b X + c` (with `a ≠ 0`) whose discriminant vanishes
splits. Perfectness is needed in characteristic two, where `X² - c` can have vanishing
discriminant without a root. -/
theorem splits_quadratic_of_discrim_eq_zero {k : Type*} [Field k] [PerfectField k] {a b c : k}
    (ha : a ≠ 0) (hd : discrim a b c = 0) : (C a * X ^ 2 + C b * X + C c).Splits := by
  first
  | set p := C a * X ^ 2 + C b * X + C c
    have hdeg : p.natDegree = 2 := natDegree_quadratic ha
    have hsep : ¬ p.Separable := by
      rw [separable_quadratic_iff_discrim_ne_zero ha, not_not]
      exact hd
    have hroots : p.roots ≠ 0 := fun h0 ↦ hsep (PerfectField.separable_of_irreducible
      ((irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 h0))
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hroots
    exact Splits.of_natDegree_eq_two hdeg (mem_roots'.1 hx).2

/-- Over a perfect field, a quadratic `a X² + b X + c` (with `a ≠ 0`) whose discriminant vanishes
has a double root: some `x` is a root of the quadratic and of its derivative `2 a X + b`. Away from
characteristic two this is `x = -b / (2 a)`; in characteristic two `b = 0` and `x` is the square
root of `c / a`, which is where perfectness is needed. -/
theorem exists_quadratic_eq_zero_and_two_mul_add_eq_zero_of_discrim_eq_zero {k : Type*} [Field k]
    [PerfectField k] {a b c : k} (ha : a ≠ 0) (hd : discrim a b c = 0) :
    ∃ x, a * x ^ 2 + b * x + c = 0 ∧ 2 * a * x + b = 0 := by
  first
  | obtain ⟨x, hx⟩ := (splits_quadratic_iff_exists_root ha).1
      (splits_quadratic_of_discrim_eq_zero ha hd)
    refine ⟨x, hx, pow_eq_zero_iff two_ne_zero |>.1 ?_⟩
    rw [← discrim_eq_sq_of_quadratic_eq_zero (a := a) (b := b) (c := c) (by linear_combination hx),
      hd]

/-- A split quadratic `a X² + b X + c` (with `a ≠ 0`) whose discriminant vanishes has exactly one
root. -/
theorem card_rootSet_quadratic_of_discrim_eq_zero {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0)
    (hs : (C a * X ^ 2 + C b * X + C c).Splits) (hd : discrim a b c = 0) :
    Fintype.card ((C a * X ^ 2 + C b * X + C c).rootSet k) = 1 := by
  first
  | set p := C a * X ^ 2 + C b * X + C c
    have hdeg : p.natDegree = 2 := natDegree_quadratic ha
    have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    have hs' : (p.map (algebraMap k k)).Splits := by rwa [Algebra.algebraMap_self, map_id]
    have hne : Fintype.card (p.rootSet k) ≠ 2 := by
      rw [← hdeg, Ne, card_rootSet_eq_natDegree_iff_of_splits hp0 hs',
        separable_quadratic_iff_discrim_ne_zero ha, not_not]
      exact hd
    have hle : Fintype.card (p.rootSet k) ≤ 2 := by
      rw [← hdeg, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact ncard_rootSet_le p k
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by rw [degree_eq_natDegree hp0, hdeg]; decide)
    have hpos : 0 < Fintype.card (p.rootSet k) :=
      Fintype.card_pos_iff.2 ⟨⟨x, mem_rootSet.2 ⟨hp0, by simpa using hx⟩⟩⟩
    omega

end Polynomial

namespace TauCeti

open _root_.Polynomial

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A quadratic with negative discriminant is positive at every argument exactly when its
leading coefficient is positive. -/
theorem quadratic_pos_iff_of_discrim_neg {a b c : R} (hd : discrim a b c < 0) (x : R) :
    0 < (C a * X ^ 2 + C b * X + C c).eval x ↔ 0 < a := by
  first
  | simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    have ha0 : a ≠ 0 := by
      intro ha
      subst a
      simp only [discrim, zero_mul, mul_zero, sub_zero] at hd
      nlinarith [sq_nonneg b]
    have hsq : ∀ s : R, discrim a b c ≠ s ^ 2 := by
      intro s hs
      exact (not_le.mpr hd) (by rw [hs]; exact sq_nonneg s)
    have hne : a * x ^ 2 + b * x + c ≠ 0 := by
      simpa only [sq] using quadratic_ne_zero_of_discrim_ne_sq hsq x
    constructor
    · intro hx
      rcases lt_or_gt_of_ne ha0 with ha | ha
      · have hnonneg := nonneg_of_discrim_le_zero (a := -a) (b := -b) (c := -c)
          (by simpa only [neg_pos] using ha)
          (by simpa only [discrim_neg] using hd.le) x 1
        simp only [one_pow, mul_one] at hnonneg
        nlinarith
      · exact ha
    · intro ha
      have hnonneg := nonneg_of_discrim_le_zero ha hd.le x 1
      simp only [one_pow, mul_one] at hnonneg
      exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- With negative discriminant, a quadratic is negative everywhere exactly when its
leading coefficient is negative. -/
theorem quadratic_neg_iff_of_discrim_neg {a b c : R} (hd : discrim a b c < 0) (x : R) :
    (C a * X ^ 2 + C b * X + C c).eval x < 0 ↔ a < 0 := by
  first
  | have h := quadratic_pos_iff_of_discrim_neg (a := -a) (b := -b) (c := -c)
      (by simpa only [discrim_neg] using hd) x
    have heq : (C (-a) * X ^ 2 + C (-b) * X + C (-c)).eval x =
        -(C a * X ^ 2 + C b * X + C c).eval x := by
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring
    simpa only [heq, neg_pos] using h

end TauCeti

end
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/QuadraticDiscriminant.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/RealClosed/Quadratic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-! # Signs of irreducible quadratics over real closed fields

An irreducible quadratic over an ordered real closed field has negative discriminant.
Its value is therefore everywhere nonzero and has the sign of its leading coefficient.
The discriminant criterion also gives the converse characterization of irreducibility.
These facts supply the quadratic case of the algebraic polynomial intermediate value theorem.

The general sign calculation in `TauCeti.Algebra.Polynomial.QuadraticDiscriminant` only
requires an ordered ring; real closedness is used to turn a nonnegative discriminant into a
square. The quadratic discriminant and root criteria are those of
`Mathlib.Algebra.QuadraticDiscriminant`.
-/

public section

namespace TauCeti

open _root_.Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable [IsRealClosed R]

/-- A genuine quadratic over a real closed field is irreducible exactly when its
discriminant is negative. -/
@[simp]
theorem irreducible_quadratic_iff_discrim_neg {a b c : R} (ha : a ≠ 0) :
    Irreducible (C a * X ^ 2 + C b * X + C c) ↔ discrim a b c < 0 := by
  first
  | let p : R[X] := C a * X ^ 2 + C b * X + C c
    have hdeg : p.natDegree = 2 := natDegree_quadratic ha
    constructor
    · intro hi
      by_contra hn
      have hd : 0 ≤ discrim a b c := le_of_not_gt hn
      obtain ⟨s, hs⟩ := (IsRealClosed.nonneg_iff_isSquare.mp hd)
      obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨s, hs⟩
      have hroot : p.IsRoot x := by
        simp only [p, IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        nlinarith [hx]
      exact (hi.not_isRoot_of_natDegree_ne_one (by rw [hdeg]; decide)) hroot
    · intro hd
      have hnot : ∀ x, ¬ p.IsRoot x := by
        intro x
        have hsq : ∀ s : R, discrim a b c ≠ s ^ 2 := by
          intro s hs
          exact (not_le.mpr hd) (by rw [hs]; exact sq_nonneg s)
        simpa only [p, IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X, sq] using
          quadratic_ne_zero_of_discrim_ne_sq hsq x
      exact irreducible_of_degree_le_three_of_not_isRoot (p := p)
        (by rw [Finset.mem_Icc, hdeg]; decide) hnot

/-- Positivity of the value of an irreducible quadratic over a real closed field is equivalent
to positivity of its leading coefficient. -/
theorem irreducible_quadratic_eval_pos_iff {a b c : R} (ha : a ≠ 0)
    (hi : Irreducible (C a * X ^ 2 + C b * X + C c)) (x : R) :
    0 < (C a * X ^ 2 + C b * X + C c).eval x ↔ 0 < a := by
  first
  | exact quadratic_pos_iff_of_discrim_neg ((irreducible_quadratic_iff_discrim_neg ha).mp hi) x

/-- The negative-sign counterpart of `irreducible_quadratic_eval_pos_iff`. -/
theorem irreducible_quadratic_eval_neg_iff {a b c : R} (ha : a ≠ 0)
    (hi : Irreducible (C a * X ^ 2 + C b * X + C c)) (x : R) :
    (C a * X ^ 2 + C b * X + C c).eval x < 0 ↔ a < 0 := by
  first
  | exact quadratic_neg_iff_of_discrim_neg ((irreducible_quadratic_iff_discrim_neg ha).mp hi) x

/-- The value of an irreducible polynomial of degree two is positive exactly when its leading
coefficient is positive. This form does not require a coefficient presentation. -/
@[simp]
theorem irreducible_quadratic_eval_pos_iff_leadingCoeff_pos {p : R[X]} (hi : Irreducible p)
    (hdeg : p.natDegree = 2) (x : R) : 0 < p.eval x ↔ 0 < p.leadingCoeff := by
  first
  | have hrepr := eq_quadratic_of_degree_le_two (p := p) (degree_le_of_natDegree_le hdeg.le)
    have ha : p.coeff 2 ≠ 0 := by
      simpa only [leadingCoeff, hdeg] using (leadingCoeff_ne_zero.mpr hi.ne_zero)
    have h := irreducible_quadratic_eval_pos_iff ha (hrepr ▸ hi) x
    rw [← hrepr] at h
    simpa only [leadingCoeff, hdeg] using h

/-- The negative-sign form for an arbitrary irreducible quadratic. -/
@[simp]
theorem irreducible_quadratic_eval_neg_iff_leadingCoeff_neg {p : R[X]} (hi : Irreducible p)
    (hdeg : p.natDegree = 2) (x : R) : p.eval x < 0 ↔ p.leadingCoeff < 0 := by
  first
  | have hrepr := eq_quadratic_of_degree_le_two (p := p) (degree_le_of_natDegree_le hdeg.le)
    have ha : p.coeff 2 ≠ 0 := by
      simpa only [leadingCoeff, hdeg] using (leadingCoeff_ne_zero.mpr hi.ne_zero)
    have h := irreducible_quadratic_eval_neg_iff ha (hrepr ▸ hi) x
    rw [← hrepr] at h
    simpa only [leadingCoeff, hdeg] using h

/-- An irreducible quadratic has the same nonzero sign at any two points. -/
theorem irreducible_quadratic_eval_mul_pos {p : R[X]} (hp : Irreducible p)
    (hdeg : p.natDegree = 2) (a b : R) : 0 < p.eval a * p.eval b := by
  first
  | rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp.ne_zero) with h | h
    · exact mul_pos_of_neg_of_neg
        ((irreducible_quadratic_eval_neg_iff_leadingCoeff_neg hp hdeg a).mpr h)
        ((irreducible_quadratic_eval_neg_iff_leadingCoeff_neg hp hdeg b).mpr h)
    · exact mul_pos ((irreducible_quadratic_eval_pos_iff_leadingCoeff_pos hp hdeg a).mpr h)
        ((irreducible_quadratic_eval_pos_iff_leadingCoeff_pos hp hdeg b).mpr h)

end TauCeti
end -- closes the original EOF section from source line 28
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/RealClosed/Quadratic.lean -/

/- BEGIN SOURCE: TauCeti/FieldTheory/RealClosure/IVT.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Polynomial intermediate values over an abstract real closed field

The polynomial API gives roots from strict or weak endpoint sign changes and both
orientations of closed-interval image inclusion. `Polynomial.eval_mul_pos_of_no_roots`
is the constant-sign result used by polynomial Rolle.

Irreducible factors have degree at most two; quadratic factors have constant
nonzero sign, so a sign change forces a root of a linear factor.

## References

Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 5](https://www.math.uni-konstanz.de/algebra/WS0910/Notes05.pdf),
Corollaries 3.1 and 3.2.
-/

public section

namespace TauCeti.RealClosure

open _root_.Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- A polynomial has constant nonzero sign on any closed interval containing
none of its roots. -/
theorem _root_.Polynomial.eval_mul_pos_of_no_roots (p : R[X]) {a b : R} (hab : a ≤ b)
    (hroot : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0) : 0 < p.eval a * p.eval b := by
  first
  | revert hroot
    induction p using WfDvdMonoid.induction_on_irreducible with
    | zero =>
      intro hroot
      exact (hroot a ⟨le_rfl, hab⟩ (by simp)).elim
    | unit p hp =>
      intro hroot
      have heq := eq_C_of_degree_eq_zero (isUnit_iff_degree_eq_zero.mp hp)
      have hsame : p.eval b = p.eval a := by rw [heq]; simp
      rw [hsame]
      exact mul_self_pos.mpr (hroot a ⟨le_rfl, hab⟩)
    | mul p q _ hq ih =>
      intro hroot
      have hp' : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0 := by
        intro x hx hp
        apply hroot x hx
        simp [hp]
      have hq' : ∀ x ∈ Set.Icc a b, q.eval x ≠ 0 := by
        intro x hx hq
        apply hroot x hx
        simp [hq]
      have hdeg : q.natDegree = 1 ∨ q.natDegree = 2 := by
        have := q.natDegree_le_two_of_irreducible hq
        have := hq.natDegree_pos
        omega
      have hqpos : 0 < q.eval a * q.eval b := hdeg.elim
        (fun h => eval_mul_pos_of_natDegree_le_one_of_no_roots h.le hab hq')
        (fun h => irreducible_quadratic_eval_mul_pos hq h a b)
      simpa only [eval_mul, mul_mul_mul_comm] using mul_pos hqpos (ih hp')

/-- A nonpositive product of endpoint values gives a root on the closed interval. -/
theorem _root_.Polynomial.exists_root_Icc_of_mul_nonpos (p : R[X]) {a b : R} (hab : a ≤ b)
    (h : p.eval a * p.eval b ≤ 0) : ∃ c ∈ Set.Icc a b, p.eval c = 0 := by
  first
  | by_contra! hroot
    exact not_le_of_gt (eval_mul_pos_of_no_roots p hab hroot) h

/-- Weakly opposite endpoint signs give a root on the closed interval. -/
theorem _root_.Polynomial.exists_root_Icc (p : R[X]) {a b : R} (hab : a ≤ b)
    (ha : p.eval a ≤ 0) (hb : 0 ≤ p.eval b) :
    ∃ c ∈ Set.Icc a b, p.eval c = 0 :=
  exists_root_Icc_of_mul_nonpos p hab (mul_nonpos_of_nonpos_of_nonneg ha hb)

/-- Polynomial IVT over an arbitrary real closed ordered field, including
non-Archimedean fields. -/
theorem _root_.Polynomial.exists_root_Ioo (p : R[X]) {a b : R} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  first
  | obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_root_Icc p hab.le ha.le hb.le
    refine ⟨c, ⟨hac.lt_of_ne ?_, hcb.lt_of_ne ?_⟩, hc⟩
    · rintro rfl
      exact ha.ne hc
    · rintro rfl
      exact hb.ne' hc

/-- The symmetric sign-change form of polynomial IVT. -/
theorem _root_.Polynomial.exists_root_Ioo_of_mul_neg (p : R[X]) {a b : R} (hab : a < b)
    (h : p.eval a * p.eval b < 0) : ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  first
  | rcases mul_neg_iff.mp h with h | h
    · obtain ⟨c, hc, he⟩ := exists_root_Ioo (-p) hab (by simpa using h.1) (by simpa using h.2)
      exact ⟨c, hc, by simpa using he⟩
    · exact exists_root_Ioo p hab h.1 h.2

/-- Polynomial intermediate value on a closed interval, for `p.eval a ≤ y ≤ p.eval b`. -/
theorem _root_.Polynomial.intermediate_value_Icc (p : R[X]) {a b : R} (hab : a ≤ b) :
    Set.Icc (p.eval a) (p.eval b) ⊆ p.eval '' Set.Icc a b := by
  first
  | rintro y ⟨hay, hyb⟩
    obtain ⟨c, hc, he⟩ := exists_root_Icc (p - C y) hab
      (by simpa using sub_nonpos.mpr hay) (by simpa using sub_nonneg.mpr hyb)
    exact ⟨c, hc, by simpa only [eval_sub, eval_C, sub_eq_zero] using he⟩

/-- Polynomial intermediate value on a closed interval, for `p.eval b ≤ y ≤ p.eval a`. -/
theorem _root_.Polynomial.intermediate_value_Icc' (p : R[X]) {a b : R} (hab : a ≤ b) :
    Set.Icc (p.eval b) (p.eval a) ⊆ p.eval '' Set.Icc a b := by
  first
  | rintro y ⟨hby, hya⟩
    obtain ⟨c, hc, he⟩ := exists_root_Icc (C y - p) hab
      (by simpa using sub_nonpos.mpr hya) (by simpa using sub_nonneg.mpr hby)
    exact ⟨c, hc, (by simpa only [eval_sub, eval_C, sub_eq_zero] using he : y = p.eval c).symm⟩

end TauCeti.RealClosure
end -- closes the original EOF section from source line 28
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/FieldTheory/RealClosure/IVT.lean -/

/- BEGIN SOURCE: TauCeti/FieldTheory/RealClosure/AbstractRolle.lean -/
section
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/


/-! # Polynomial Rolle over an abstract real closed field

`polynomialRolle_of_isRealClosed` supplies `TauCeti.PolynomialRolle R` from `IsRealClosed R`.
The direct `Polynomial.exists_derivative_root` and
`Polynomial.exists_eval_sub_eq_derivative_eval_mul` give Rolle and mean value without a separate
Rolle premise. The four `Polynomial.*On_of_derivative_*` theorems give monotonicity,
antitonicity, and their strict variants on closed intervals. Under `IsRealClosed`, use these
direct statements; `TauCeti.Algebra.Polynomial.Rolle` instead derives the same consequences
from an explicit polynomial Rolle hypothesis over a general ordered field.

Between consecutive roots, removing their multiplicities leaves a polynomial
of constant nonzero sign. A factor of the derivative has opposite signs at
the endpoints, so polynomial IVT supplies the required critical point.

## References

Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 6](https://www.math.uni-konstanz.de/algebra/WS0910/Notes06.pdf),
Corollary 2.2.
-/

public section

namespace TauCeti.RealClosure

open _root_.Polynomial Set

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Rolle between consecutive distinct roots, allowing arbitrary endpoint multiplicities. -/
private theorem exists_derivative_root_of_consecutive (p : R[X]) {a b : R} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0)
    (hroot : ∀ x ∈ Ioo a b, p.eval x ≠ 0) :
    ∃ c ∈ Ioo a b, p.derivative.eval c = 0 := by
  first
  | have hp : p ≠ 0 := by
      intro h
      obtain ⟨c, hc⟩ := exists_between hab
      exact hroot c hc (by simp [h])
    obtain ⟨m, q, hpq, hqa⟩ := IsRoot.exists_eq_pow_succ_mul ha hp
    have hq0 : q ≠ 0 := by intro h; exact hqa (by simp [h])
    have hqb : q.eval b = 0 := by
      rw [hpq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hb
      exact (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hab.ne'))
    obtain ⟨n, r, hqr, hrb⟩ := IsRoot.exists_eq_pow_succ_mul hqb hq0
    have hra : r.eval a ≠ 0 := by
      intro h
      apply hqa
      rw [hqr]
      simp [h]
    have hrr : ∀ x ∈ Icc a b, r.eval x ≠ 0 := by
      intro x hx
      rcases hx.1.eq_or_lt with rfl | hax
      · exact hra
      rcases hx.2.eq_or_lt with rfl | hxb
      · exact hrb
      intro h
      apply hroot x ⟨hax, hxb⟩
      rw [hpq, hqr]
      simp [h]
    -- Removing `(X - C a) ^ m * (X - C b) ^ n` from the derivative leaves the factor `d`.
    let d : R[X] := C ((m : R) + 1) * (X - C b) * r +
      C ((n : R) + 1) * (X - C a) * r + (X - C a) * (X - C b) * r.derivative
    have hderiv : p.derivative = (X - C a) ^ m * (X - C b) ^ n * d := by
      rw [hpq, hqr]
      exact derivative_root_factors a b m n r
    have hda : d.eval a = ((m : R) + 1) * (a - b) * r.eval a := by simp [d]
    have hdb : d.eval b = ((n : R) + 1) * (b - a) * r.eval b := by simp [d]
    have hm : 0 < (m : R) + 1 := by positivity
    have hn : 0 < (n : R) + 1 := by positivity
    have hsign : d.eval a * d.eval b < 0 := by
      rw [hda, hdb]
      have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hab) (sub_pos.mpr hab)
      have hpos := eval_mul_pos_of_no_roots r hab.le hrr
      convert mul_neg_of_pos_of_neg (mul_pos hm hn) (mul_neg_of_neg_of_pos hneg hpos) using 1
      ring
    obtain ⟨c, hc, hd⟩ := exists_root_Ioo_of_mul_neg d hab hsign
    exact ⟨c, hc, by rw [hderiv]; simp [hd]⟩

/-- Between any two distinct roots there is a root of the formal derivative. -/
theorem _root_.Polynomial.exists_derivative_root_of_isRoot (p : R[X]) {a b : R} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) :
    ∃ c ∈ Ioo a b, p.derivative.eval c = 0 := by
  first
  | classical
    by_cases hp : p = 0
    · obtain ⟨c, hac, hcb⟩ := exists_between hab
      exact ⟨c, ⟨hac, hcb⟩, by simp [hp]⟩
    have hbmem : b ∈ p.roots.toFinset := by simpa [mem_roots hp] using hb
    obtain ⟨b', hb'mem, hab', hnext⟩ :=
      Finset.exists_next_right (s := p.roots.toFinset) ⟨b, hbmem, hab⟩
    have hb' : p.eval b' = 0 := by simpa [mem_roots hp] using hb'mem
    have hb'b : b' ≤ b := hnext b hbmem hab
    have hroot : ∀ x ∈ Ioo a b', p.eval x ≠ 0 := by
      intro x hx hz
      have hmem : x ∈ p.roots.toFinset := by simpa [mem_roots hp] using hz
      exact hx.2.not_ge (hnext x hmem hx.1)
    obtain ⟨c, hc, hd⟩ := exists_derivative_root_of_consecutive p hab' ha hb' hroot
    exact ⟨c, ⟨hc.1, hc.2.trans_le hb'b⟩, hd⟩

/-- Polynomial Rolle follows from the abstract real-closed-field axioms. -/
theorem polynomialRolle_of_isRealClosed : PolynomialRolle R := by
  first
  | apply PolynomialRolle.of_forall
    intro p a b hab heq
    obtain ⟨c, hc, hd⟩ := exists_derivative_root_of_isRoot (p - C (p.eval a)) hab
      (by simp) (by simp [heq])
    exact ⟨c, hc, by simpa using hd⟩

/-- Equal endpoint values give an interior derivative root over a real closed field. -/
theorem _root_.Polynomial.exists_derivative_root (p : R[X]) {a b : R}
    (hab : a < b) (h : p.eval a = p.eval b) : ∃ c ∈ Ioo a b, p.derivative.eval c = 0 :=
  polynomialRolle_of_isRealClosed.exists_derivative_root p hab h

/-- Polynomial mean value over an ordered real closed field. -/
theorem _root_.Polynomial.exists_eval_sub_eq_derivative_eval_mul (p : R[X]) {a b : R}
    (hab : a < b) :
    ∃ c ∈ Ioo a b, p.eval b - p.eval a = p.derivative.eval c * (b - a) :=
  polynomialRolle_of_isRealClosed.exists_eval_sub_eq_derivative_eval_mul p hab

/-- A nonnegative formal derivative makes polynomial evaluation monotone on an interval. -/
theorem _root_.Polynomial.monotoneOn_of_derivative_nonneg (p : R[X]) {a b : R}
    (hd : ∀ x ∈ Ioo a b, 0 ≤ p.derivative.eval x) : MonotoneOn p.eval (Icc a b) :=
  polynomialRolle_of_isRealClosed.monotoneOn p hd

/-- A nonpositive formal derivative makes polynomial evaluation antitone on an interval. -/
theorem _root_.Polynomial.antitoneOn_of_derivative_nonpos (p : R[X]) {a b : R}
    (hd : ∀ x ∈ Ioo a b, p.derivative.eval x ≤ 0) : AntitoneOn p.eval (Icc a b) :=
  polynomialRolle_of_isRealClosed.antitoneOn p hd

/-- A positive formal derivative makes polynomial evaluation strictly monotone on an interval. -/
theorem _root_.Polynomial.strictMonoOn_of_derivative_pos (p : R[X]) {a b : R}
    (hd : ∀ x ∈ Ioo a b, 0 < p.derivative.eval x) : StrictMonoOn p.eval (Icc a b) :=
  polynomialRolle_of_isRealClosed.strictMonoOn p hd

/-- A negative formal derivative makes polynomial evaluation strictly antitone on an interval. -/
theorem _root_.Polynomial.strictAntiOn_of_derivative_neg (p : R[X]) {a b : R}
    (hd : ∀ x ∈ Ioo a b, p.derivative.eval x < 0) : StrictAntiOn p.eval (Icc a b) :=
  polynomialRolle_of_isRealClosed.strictAntiOn p hd

end TauCeti.RealClosure
end -- closes the original EOF section from source line 37
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/FieldTheory/RealClosure/AbstractRolle.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Stack/Delineation.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Delineations of families of real polynomials

Let `P k x`, for `k` in an index type `ι`, be real polynomials depending on a parameter `x` in a
base `X`. A *delineation* of `P` is a common stack for the whole family: finitely many
continuous functions `θ₀ < θ₁ < ⋯ < θₘ₋₁` on `X` such that

* each member is either the zero polynomial at every point of the base or at none, and has the
  same degree at every point;
* at every point, the roots of every nonzero member are among the values `θᵢ x`, every `θᵢ x` is
  a root of some member, and the multiplicity of `θᵢ x` as a root of `P k x` does not depend on
  `x`;
* every member is sign-invariant on each section and each sector of the stack.

This is the conclusion of Collins' delineability theorem, the step that lifts a cylindrical
algebraic decomposition by one dimension.

Over a nonempty base the ordered list of root functions of a delineation is the increasing
enumeration of the real roots of the nonzero members, so a delineation is unique. Delineations
restrict along continuous maps of bases.

The main theorem `TauCeti.nonempty_delineation` constructs a delineation over a preconnected base
from invariant algebraic data: if the coefficients of every member are continuous, every member is
nullified everywhere or nowhere, and the degree of every member, its number of distinct complex
roots and the degree of the gcd of every pair of distinct members are constant on the base, then
the family has a delineation. Its root functions are the common ordered real roots given by the
family matching lemma `Polynomial.exists_continuous_ordered_common_roots_of_preconnectedSpace`.

When the derivative of every member is zero or a member, Thom's lemma shows that two points of
one fiber at which all members have the same signs lie in the same section or sector. So the cells
of the stack are cut out by sign conditions on the members.

For a family obtained from polynomials `f` in `n + 1` variables by singling out the first one with
`MvPolynomial.finSuccEquiv`, every `f` is sign-invariant on each cell of the stack in
`ℝ^(n + 1)`, the cells being the images of the sections and sectors under `TauCeti.cylinder`.

## Main declarations

* `TauCeti.Delineation`: a common stack of the roots of a family of real polynomials.
* `TauCeti.Delineation.range_root`: the root functions enumerate the real roots of the nonzero
  members.
* `TauCeti.Delineation.isRoot_iff`: the roots of a nonzero member are the sections in which it has
  positive multiplicity.
* `TauCeti.Delineation.instSubsingleton`: over a nonempty base a family has at most one
  delineation.
* `TauCeti.Delineation.comp`: restriction of a delineation along a continuous map of bases.
* `TauCeti.nonempty_delineation`: existence of a delineation over a preconnected base from
  constant degrees, numbers of distinct complex roots and pairwise gcd degrees.
* `TauCeti.exists_delineation_of_isRoot_iff`: an ordered continuous enumeration of the real roots
  of a single nowhere-zero family, with constant multiplicities, is a delineation.
* `TauCeti.exists_delineation_ball_of_isRoot_iff`: the local version on a ball in a real normed
  space, for families that are nonzero, of constant degree and with continuous coefficients near
  the center.
* `TauCeti.Delineation.root_notMem_uIcc_of_sign_eval_eq`,
  `TauCeti.Delineation.mk_mem_sectionSet_iff_of_sign_eval_eq`,
  `TauCeti.Delineation.mk_mem_sectorSet_iff_of_sign_eval_eq`: when the derivative of every
  member is zero or a member, points of one fiber with the same signs are not separated by the
  stack.
* `TauCeti.Delineation.signInvariant_eval₂_of_mem_stackCells`: the polynomials in `n + 1`
  variables behind a family are sign-invariant on every ambient cell of a delineation.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1 (Theorem 5.16).
-/

public section

open Function Polynomial Set

namespace TauCeti

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P : ι → X → ℝ[X]}

/-- A *delineation* of a family `P k x` of real polynomials over a base `X` is a common stack of
their roots: continuous functions `root 0 < ⋯ < root (count - 1)` on `X` such that each member is
zero everywhere or nowhere and has constant degree, the roots of each nonzero member are among
the `root i x`, each `root i` is a root of some member, the multiplicity of `root i x` as a root of
`P k x` is a constant `multiplicity k i`, and each member is sign-invariant on every section and
every sector of the stack. -/
structure Delineation (P : ι → X → ℝ[X]) where
  /-- The number of sections of the stack. -/
  count : ℕ
  /-- The root functions, listed in increasing order. -/
  root : Fin count → X → ℝ
  /-- Each root function is continuous. -/
  continuous_root (i : Fin count) : Continuous (root i)
  /-- At each point the root functions are strictly increasing in their index. -/
  strictMono_root (x : X) : StrictMono fun i ↦ root i x
  /-- The multiplicity of the `i`-th root function as a root of the `k`-th member. -/
  multiplicity : ι → Fin count → ℕ
  /-- The multiplicity of `root i x` as a root of `P k x` is `multiplicity k i` at every `x`. -/
  rootMultiplicity_root (k : ι) (i : Fin count) (x : X) :
    (P k x).rootMultiplicity (root i x) = multiplicity k i
  /-- Every root of a nonzero member is the value of a root function. -/
  exists_root_eq (k : ι) (x : X) : P k x ≠ 0 → ∀ t, (P k x).IsRoot t → ∃ i, root i x = t
  /-- Every root function is a root of some member. -/
  exists_multiplicity_pos (i : Fin count) : ∃ k, 0 < multiplicity k i
  /-- Each member is the zero polynomial at every point or at none. -/
  eq_zero_or_ne_zero (k : ι) : (∀ x, P k x = 0) ∨ ∀ x, P k x ≠ 0
  /-- Each member has the same degree at every point. -/
  natDegree_eq (k : ι) (x y : X) : (P k x).natDegree = (P k y).natDegree
  /-- Each member is sign-invariant on each section. -/
  signInvariant_sectionSet (k : ι) (i : Fin count) :
    SignInvariant (fun z : X × ℝ ↦ (P k z.1).eval z.2) (sectionSet root i)
  /-- Each member is sign-invariant on each sector. -/
  signInvariant_sectorSet (k : ι) (j : Fin (count + 1)) :
    SignInvariant (fun z : X × ℝ ↦ (P k z.1).eval z.2) (sectorSet root j)

namespace Delineation

/-- Construct a delineation from continuous ordered roots with specified constant
multiplicities. The roots must cover every nonzero member, and each section must have
positive multiplicity in some member. On a preconnected base these data imply
sign-invariance on all sections and sectors. -/
def ofRoots [PreconnectedSpace X] {n : ℕ} {θ : Fin n → X → ℝ} {m : ι → Fin n → ℕ}
    (hcoeff : ∀ k j, Continuous fun x ↦ (P k x).coeff j)
    (hnull : ∀ k, (∀ x, P k x = 0) ∨ ∀ x, P k x ≠ 0)
    (hdeg : ∀ k x y, (P k x).natDegree = (P k y).natDegree)
    (hθ : ∀ i, Continuous (θ i)) (hmono : ∀ x, StrictMono fun i ↦ θ i x)
    (hmult : ∀ k i x, (P k x).rootMultiplicity (θ i x) = m k i)
    (hroots : ∀ k x, P k x ≠ 0 → ∀ t, (P k x).IsRoot t → ∃ i, θ i x = t)
    (hpos : ∀ i, ∃ k, 0 < m k i) : Delineation P := by
  first
  | have hP (k : ι) : Continuous fun z : X × ℝ ↦ (P k z.1).eval z.2 := by
      rcases isEmpty_or_nonempty X with hX | hX
      · exact continuous_of_const fun z ↦ isEmptyElim z.1
      · obtain ⟨x₀⟩ := hX
        exact continuous_eval_of_continuous_coeff (fun j _ ↦ hcoeff k j)
          fun x ↦ (hdeg k x x₀).le
    exact {
      count := n
      root := θ
      continuous_root := hθ
      strictMono_root := hmono
      multiplicity := m
      rootMultiplicity_root := hmult
      exists_root_eq := hroots
      exists_multiplicity_pos := hpos
      eq_zero_or_ne_zero := hnull
      natDegree_eq := hdeg
      signInvariant_sectionSet := fun k i ↦ signInvariant_eval_sectionSet
        (I := {i | 0 < m k i}) (hP k) (hθ i) (fun x ↦ (hmono x).injective) (hnull k)
        fun x hk t ↦ (isRoot_iff_of_rootMultiplicity (fun i ↦ hmult k i x)
          (hroots k x hk) hk t).trans (by simp only [mem_ofPred_eq, and_comm])
      signInvariant_sectorSet := fun k _ ↦
        signInvariant_eval_sectorSet (hP k) hθ hmono (hnull k) fun x hk ↦ hroots k x hk }

section

variable [PreconnectedSpace X] {n : ℕ} {θ : Fin n → X → ℝ} {m : ι → Fin n → ℕ}
  (hcoeff : ∀ k j, Continuous fun x ↦ (P k x).coeff j)
  (hnull : ∀ k, (∀ x, P k x = 0) ∨ ∀ x, P k x ≠ 0)
  (hdeg : ∀ k x y, (P k x).natDegree = (P k y).natDegree)
  (hθ : ∀ i, Continuous (θ i)) (hmono : ∀ x, StrictMono fun i ↦ θ i x)
  (hmult : ∀ k i x, (P k x).rootMultiplicity (θ i x) = m k i)
  (hroots : ∀ k x, P k x ≠ 0 → ∀ t, (P k x).IsRoot t → ∃ i, θ i x = t)
  (hpos : ∀ i, ∃ k, 0 < m k i)

/-- The delineation constructed from ordered roots has the specified number of sections. -/
@[simp]
theorem ofRoots_count :
    (ofRoots hcoeff hnull hdeg hθ hmono hmult hroots hpos).count = n := (rfl)

/-- The delineation constructed from ordered roots has the specified root functions. -/
@[simp]
theorem ofRoots_root
    (i : Fin (ofRoots hcoeff hnull hdeg hθ hmono hmult hroots hpos).count) (x : X) :
    (ofRoots hcoeff hnull hdeg hθ hmono hmult hroots hpos).root i x =
      θ (Fin.cast (ofRoots_count hcoeff hnull hdeg hθ hmono hmult hroots hpos) i) x := (rfl)

/-- The delineation constructed from ordered roots has the specified multiplicities. -/
@[simp]
theorem ofRoots_multiplicity (k : ι)
    (i : Fin (ofRoots hcoeff hnull hdeg hθ hmono hmult hroots hpos).count) :
    (ofRoots hcoeff hnull hdeg hθ hmono hmult hroots hpos).multiplicity k i =
      m k (Fin.cast (ofRoots_count hcoeff hnull hdeg hθ hmono hmult hroots hpos) i) := (rfl)

end

/-- Any family of real polynomials over an empty base has a delineation. -/
theorem nonempty_of_isEmpty [IsEmpty X] (P : ι → X → ℝ[X]) : Nonempty (Delineation P) :=
  ⟨{
    count := 0
    root := Fin.elim0
    continuous_root := fun i ↦ i.elim0
    strictMono_root := fun x ↦ isEmptyElim x
    multiplicity := fun _ ↦ Fin.elim0
    rootMultiplicity_root := fun _ i ↦ i.elim0
    exists_root_eq := fun _ x ↦ isEmptyElim x
    exists_multiplicity_pos := fun i ↦ i.elim0
    eq_zero_or_ne_zero := fun _ ↦ .inl isEmptyElim
    natDegree_eq := fun _ x ↦ isEmptyElim x
    signInvariant_sectionSet := fun _ i ↦ i.elim0
    signInvariant_sectorSet := fun _ _ ↦ subsingleton_of_subsingleton.signInvariant }⟩

variable (D : Delineation P)

/-- The roots of a nonzero member of the family are exactly the values of the root functions in
which it has positive multiplicity. -/
theorem isRoot_iff {k : ι} {x : X} (hk : P k x ≠ 0) (t : ℝ) :
    (P k x).IsRoot t ↔ ∃ i, D.root i x = t ∧ 0 < D.multiplicity k i :=
  isRoot_iff_of_rootMultiplicity (fun i ↦ D.rootMultiplicity_root k i x)
    (D.exists_root_eq k x hk) hk t

/-- On a sector, the evaluation of a nonzero fiber cannot vanish: every root lies
on a section, and sections are disjoint from sectors. -/
theorem eval_ne_zero_of_mem_sectorSet {k : ι} {j : Fin (D.count + 1)} {z : X × ℝ}
    (hk : P k z.1 ≠ 0) (hz : z ∈ sectorSet D.root j) : (P k z.1).eval z.2 ≠ 0 := by
  first
  | intro hzero
    obtain ⟨i, hi⟩ := D.exists_root_eq k z.1 hk z.2 hzero
    exact disjoint_left.1 (disjoint_sectionSet_sectorSet D.root i j)
      (mem_sectionSet.2 hi) hz

/-- A member of the family has positive multiplicity in a root function exactly when it is
nonzero and vanishes there. -/
theorem multiplicity_pos_iff {k : ι} {i : Fin D.count} (x : X) :
    0 < D.multiplicity k i ↔ P k x ≠ 0 ∧ (P k x).IsRoot (D.root i x) := by
  first
  | rw [← D.rootMultiplicity_root k i x, rootMultiplicity_pos']

/-- A member of the family that is zero somewhere has multiplicity zero in every root function. -/
theorem multiplicity_eq_zero {k : ι} {x : X} (hk : P k x = 0) (i : Fin D.count) :
    D.multiplicity k i = 0 := by
  first
  | rw [← D.rootMultiplicity_root k i x, hk, rootMultiplicity_zero]

/-- At every point of the base, the values of the root functions are exactly the real roots of
the nonzero members of the family. -/
theorem range_root (x : X) :
    range (fun i ↦ D.root i x) = {t | ∃ k, P k x ≠ 0 ∧ (P k x).IsRoot t} := by
  first
  | ext t
    refine ⟨?_, fun ⟨k, hk, ht⟩ ↦ D.exists_root_eq k x hk t ht⟩
    rintro ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := D.exists_multiplicity_pos i
    exact ⟨k, (D.multiplicity_pos_iff x).1 hk⟩

/-- Over a nonempty base a family of real polynomials has at most one delineation: the root
functions are the increasing enumeration of the real roots of the nonzero members, and the
multiplicities are their root multiplicities. -/
instance instSubsingleton [Nonempty X] : Subsingleton (Delineation P) where
  allEq D D' := by
    first
    | obtain ⟨x⟩ := ‹Nonempty X›
      have hrange (y : X) : range (fun i ↦ D.root i y) = range fun i ↦ D'.root i y := by
        rw [D.range_root, D'.range_root]
      -- the two stacks have the same number of sections, the number of roots at `x`
      have hcount : D.count = D'.count := by
        have h := congrArg (fun s : Set ℝ ↦ Nat.card s) (hrange x)
        simp only [Nat.card_range_of_injective (D.strictMono_root x).injective,
          Nat.card_range_of_injective (D'.strictMono_root x).injective, Nat.card_eq_fintype_card,
          Fintype.card_fin] at h
        exact h
      revert hrange hcount
      obtain ⟨c, r, -, hr, m, hm, -⟩ := D
      obtain ⟨c', r', -, hr', m', hm', -⟩ := D'
      rintro hrange (rfl : c = c')
      obtain rfl : r = r' := funext fun i ↦ funext fun y ↦ congrFun
        (((hr y).range_inj_of_wellFoundedLT (hr' y)).1 (hrange y)) i
      obtain rfl : m = m' := funext fun k ↦ funext fun i ↦ (hm k i x).symm.trans (hm' k i x)
      rfl

/-- Restriction of a delineation along a continuous map of bases. -/
def comp (f : Y → X) (hf : Continuous f) : Delineation fun k y ↦ P k (f y) where
  count := D.count
  root i y := D.root i (f y)
  continuous_root i := (D.continuous_root i).comp hf
  strictMono_root y := D.strictMono_root (f y)
  multiplicity := D.multiplicity
  rootMultiplicity_root k i y := D.rootMultiplicity_root k i (f y)
  exists_root_eq k y := D.exists_root_eq k (f y)
  exists_multiplicity_pos := D.exists_multiplicity_pos
  eq_zero_or_ne_zero k := (D.eq_zero_or_ne_zero k).imp (fun h y ↦ h (f y)) fun h y ↦ h (f y)
  natDegree_eq k y y' := D.natDegree_eq k (f y) (f y')
  signInvariant_sectionSet k i := by
    first
    | refine (congrArg _ (sectionSet_comp D.root f i)).mpr ?_
      exact (D.signInvariant_sectionSet k i).comp (u := Prod.map f id) (mapsTo_preimage _ _)
  signInvariant_sectorSet k j := by
    first
    | refine (congrArg _ (sectorSet_comp D.root f j)).mpr ?_
      exact (D.signInvariant_sectorSet k j).comp (u := Prod.map f id) (mapsTo_preimage _ _)

/-- The restriction of a delineation has the same number of sections. -/
@[simp]
theorem comp_count (f : Y → X) (hf : Continuous f) : (D.comp f hf).count = D.count := (rfl)

/-- The root functions of the restriction of a delineation are the original root functions
composed with the map of bases. -/
@[simp]
theorem comp_root (f : Y → X) (hf : Continuous f) (i : Fin (D.comp f hf).count) (y : Y) :
    (D.comp f hf).root i y = D.root (Fin.cast (D.comp_count f hf) i) (f y) := (rfl)

/-- The restriction of a delineation has the same multiplicities. -/
@[simp]
theorem comp_multiplicity (f : Y → X) (hf : Continuous f) (k : ι) (i : Fin (D.comp f hf).count) :
    (D.comp f hf).multiplicity k i = D.multiplicity k (Fin.cast (D.comp_count f hf) i) := (rfl)

end Delineation

/-- **Delineability from invariant fiber data.** Let `P k x`, for `k` in a finite index type, be
real polynomials whose coefficients depend continuously on a parameter `x` in a preconnected
space. Suppose that each member is zero everywhere or nowhere, and that the degree of each member,
its number of distinct complex roots and the degree of the gcd of every pair of distinct members
do not depend on `x`. Then the family has a delineation. -/
theorem nonempty_delineation [Finite ι] [PreconnectedSpace X]
    (hcoeff : ∀ k i, Continuous fun x ↦ (P k x).coeff i)
    (hnull : ∀ k, (∀ x, P k x = 0) ∨ ∀ x, P k x ≠ 0)
    (hdeg : ∀ k x y, (P k x).natDegree = (P k y).natDegree)
    (hcard : ∀ k x y, ((P k x).aroots ℂ).toFinset.card = ((P k y).aroots ℂ).toFinset.card)
    (hgcd : Pairwise fun k l ↦ ∀ x y, (EuclideanDomain.gcd (P k x) (P l x)).natDegree =
      (EuclideanDomain.gcd (P k y) (P l y)).natDegree) :
    Nonempty (Delineation P) := by
  first
  | rcases isEmpty_or_nonempty X with hX | hX
    · exact Delineation.nonempty_of_isEmpty P
    obtain ⟨x₀⟩ := id hX
    -- the common ordered real roots of the members that are nowhere zero
    obtain ⟨n, r, hrc, hrm, hroot, hmult⟩ :=
      exists_continuous_ordered_common_roots_of_preconnectedSpace
        (ι := {k // ∀ x, P k x ≠ 0}) (F := fun k ↦ P k.1) (d := fun k ↦ (P k.1 x₀).natDegree)
        (fun k i _ ↦ hcoeff k.1 i)
        (fun k x ↦ by rw [degree_eq_natDegree (k.2 x), hdeg k.1 x x₀])
        (fun k x₀ ↦ .of_forall fun x ↦ (hcard k.1 x x₀).le)
        (fun k l hkl x₀ ↦ .of_forall fun x ↦ hgcd (Subtype.coe_ne_coe.2 hkl) x x₀)
    -- a member which is zero somewhere is zero everywhere
    have hzero {k : ι} (h : ¬∀ x, P k x ≠ 0) (x : X) : P k x = 0 :=
      (hnull k).resolve_right h x
    let m (k : ι) (i : Fin n) : ℕ := (P k x₀).rootMultiplicity (r x₀ i)
    have hm (k : ι) (i : Fin n) (x : X) : (P k x).rootMultiplicity (r x i) = m k i := by
      by_cases hk : ∀ x, P k x ≠ 0
      · exact hmult ⟨k, hk⟩ i x x₀
      · simp only [m, hzero hk, rootMultiplicity_zero]
    have hsub (k : ι) (x : X) (hk : P k x ≠ 0) (t : ℝ) (ht : (P k x).IsRoot t) :
        ∃ i, r x i = t :=
      (hroot x t).1 ⟨⟨k, fun y h ↦ hk (hzero (fun h' ↦ h' y h) x)⟩, ht⟩
    refine ⟨Delineation.ofRoots hcoeff hnull hdeg hrc hrm hm hsub fun i ↦ ?_⟩
    obtain ⟨⟨k, hk⟩, hki⟩ := (hroot x₀ (r x₀ i)).2 ⟨i, rfl⟩
    exact ⟨k, (rootMultiplicity_pos (hk x₀)).2 hki⟩

/-- **Delineation from an ordered root enumeration.** Let `F x` be nowhere-zero real polynomials
of constant degree whose coefficients depend continuously on a parameter `x` in a preconnected
space. If continuous, pointwise strictly increasing functions `θ i` enumerate the real roots of
every `F x`, each with a multiplicity independent of `x`, then the `θ i` are the root functions
of a delineation of `F`. -/
theorem exists_delineation_of_isRoot_iff [PreconnectedSpace X] {F : X → ℝ[X]} {k : ℕ}
    {θ : Fin k → X → ℝ} (hcoeff : ∀ j, Continuous fun x ↦ (F x).coeff j) (hF : ∀ x, F x ≠ 0)
    (hdeg : ∀ x y, (F x).natDegree = (F y).natDegree) (hθ : ∀ i, Continuous (θ i))
    (hmono : ∀ x, StrictMono fun i ↦ θ i x) (hroots : ∀ x t, (F x).IsRoot t ↔ ∃ i, θ i x = t)
    (hmult : ∀ i x y, (F x).rootMultiplicity (θ i x) = (F y).rootMultiplicity (θ i y)) :
    ∃ D : Delineation fun (_ : Unit) x ↦ F x, ∀ i, ∃ j, D.root i = θ j := by
  first
  | classical
    -- over an empty base the multiplicities are unconstrained, and `1` is a valid choice
    let m (i : Fin k) : ℕ := if h : Nonempty X then (F h.some).rootMultiplicity (θ i h.some) else 1
    have hm (i : Fin k) (x : X) : (F x).rootMultiplicity (θ i x) = m i := by
      simp only [m, show Nonempty X from ⟨x⟩, ↓reduceDIte]
      exact hmult i _ _
    have hpos (i : Fin k) : 0 < m i := by
      by_cases h : Nonempty X
      · obtain ⟨x⟩ := h
        exact hm i x ▸ (rootMultiplicity_pos (hF x)).2 ((hroots x _).2 ⟨i, rfl⟩)
      · simp [m, h]
    exact ⟨Delineation.ofRoots (fun _ ↦ hcoeff) (fun _ ↦ .inr hF) (fun _ ↦ hdeg)
      hθ hmono (fun _ ↦ hm) (fun _ x _ t ↦ (hroots x t).1)
      (fun i ↦ ⟨(), hpos i⟩), fun i ↦ ⟨i, rfl⟩⟩

open Filter Metric Topology in
/-- **Local delineation from local root data.** Let `F b` be real polynomials over a real
normed space, nonzero and of constant degree near `b₀`, whose coefficients are continuous near
`b₀`. Suppose that on a neighborhood `U` of `b₀`, continuous and pointwise strictly increasing
functions `s i` enumerate the real roots of `F b`, with multiplicities independent of `b`. Then
on some ball around `b₀` inside `U` the restrictions of the `s i` are the root functions of a
delineation of `F`. -/
theorem exists_delineation_ball_of_isRoot_iff {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {F : B → ℝ[X]} {b₀ : B} {d k : ℕ} {s : Fin k → B → ℝ} {U : Set B}
    (hcoeff : ∀ᶠ b in 𝓝 b₀, ∀ j, ContinuousAt (fun b ↦ (F b).coeff j) b)
    (hF : ∀ᶠ b in 𝓝 b₀, F b ≠ 0) (hdeg : ∀ᶠ b in 𝓝 b₀, (F b).natDegree = d)
    (hU : U ∈ 𝓝 b₀) (hs : ∀ i, ContinuousOn (s i) U)
    (hmono : ∀ b ∈ U, StrictMono fun i ↦ s i b)
    (hroots : ∀ b ∈ U, ∀ t, (F b).IsRoot t ↔ ∃ i, s i b = t)
    (hmult : ∀ b ∈ U, ∀ i, (F b).rootMultiplicity (s i b) = (F b₀).rootMultiplicity (s i b₀)) :
    ∃ ε > 0, ball b₀ ε ⊆ U ∧ ∃ D : Delineation (fun (_ : Unit) (b : ball b₀ ε) ↦ F b),
      ∀ i, ∃ j, ∀ b : ball b₀ ε, D.root i b = s j b := by
  first
  | obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (Filter.Eventually.and hU (hcoeff.and (hF.and hdeg)))
    have hVU : ball b₀ ε ⊆ U := fun b hb ↦ (hball hb).1
    have : PreconnectedSpace (ball b₀ ε) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_ball b₀ ε).isPreconnected
    obtain ⟨D, hD⟩ := exists_delineation_of_isRoot_iff (θ := fun i (b : ball b₀ ε) ↦ s i b)
      (fun j ↦ continuous_iff_continuousAt.2 fun b ↦
        ((hball b.2).2.1 j).comp continuous_subtype_val.continuousAt)
      (fun b ↦ (hball b.2).2.2.1) (fun b c ↦ (hball b.2).2.2.2.trans (hball c.2).2.2.2.symm)
      (fun i ↦ ((hs i).mono hVU).domRestrict) (fun b ↦ hmono b (hVU b.2))
      (fun b ↦ hroots b (hVU b.2))
      fun i b c ↦ (hmult b (hVU b.2) i).trans (hmult c (hVU c.2) i).symm
    exact ⟨ε, hε, hVU, D, fun i ↦ (hD i).imp fun _ hj b ↦ congrFun hj b⟩

/-! ### Families closed under differentiation up to zero -/

namespace Delineation

variable (D : Delineation P)

/-- **Thom's lemma for delineations.** Suppose that at a point `x` of the base the derivative of
every member of the family is zero or a member. If every member has the same sign at two distinct
points `t ≠ t'` of the fiber over `x`, then no root function takes a value in `[t, t']` at `x`. -/
theorem root_notMem_uIcc_of_sign_eval_eq {x : X}
    (hder : ∀ k, derivative (P k x) = 0 ∨ ∃ l, P l x = derivative (P k x))
    {t t' : ℝ} (htt' : t ≠ t')
    (h : ∀ k, SignType.sign ((P k x).eval t) = SignType.sign ((P k x).eval t'))
    (i : Fin D.count) : D.root i x ∉ uIcc t t' := by
  first
  | obtain ⟨k, hk⟩ := D.exists_multiplicity_pos i
    obtain ⟨hk0, hroot⟩ := (D.multiplicity_pos_iff x).1 hk
    -- every iterated derivative of a member is zero or a member, so it has the same sign at `t`
    -- and `t'`
    have hiter (j : ℕ) : derivative^[j] (P k x) = 0 ∨ ∃ l, P l x = derivative^[j] (P k x) := by
      induction j with
      | zero => exact .inr ⟨k, rfl⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        obtain h0 | ⟨l, hl⟩ := ih
        · exact .inl (by rw [h0, derivative_zero])
        · rw [← hl]
          exact hder l
    have hsign (j : ℕ) : derivativeSign (P k x) t j = derivativeSign (P k x) t' j := by
      obtain h0 | ⟨l, hl⟩ := hiter j
      · simp only [derivativeSign_def, h0, eval_zero]
      · simpa only [derivativeSign_def, hl] using h l
    exact fun hi ↦ eval_ne_zero_of_derivativeSign_eq _
      (RealClosure.polynomialRolle_of_isRealClosed (R := ℝ)) hk0 htt' hsign hi hroot.eq_zero

/-- Suppose that at a point `x` of the base the derivative of every member of the family is zero
or a member. Then two points of the fiber over `x` at which every member has the same sign lie in
the same sections. -/
theorem mk_mem_sectionSet_iff_of_sign_eval_eq
    {x : X} (hder : ∀ k, derivative (P k x) = 0 ∨ ∃ l, P l x = derivative (P k x)) {t t' : ℝ}
    (h : ∀ k, SignType.sign ((P k x).eval t) = SignType.sign ((P k x).eval t'))
    (i : Fin D.count) : (x, t) ∈ sectionSet D.root i ↔ (x, t') ∈ sectionSet D.root i := by
  first
  | rcases eq_or_ne t t' with rfl | htt'
    · rfl
    have hi := D.root_notMem_uIcc_of_sign_eval_eq hder htt' h i
    simp only [mem_sectionSet]
    exact iff_of_false (fun he ↦ hi (he ▸ left_mem_uIcc)) fun he ↦ hi (he ▸ right_mem_uIcc)

/-- Suppose that at a point `x` of the base the derivative of every member of the family is zero
or a member. Then two points of the fiber over `x` at which every member has the same sign lie in
the same sectors. -/
theorem mk_mem_sectorSet_iff_of_sign_eval_eq
    {x : X} (hder : ∀ k, derivative (P k x) = 0 ∨ ∃ l, P l x = derivative (P k x)) {t t' : ℝ}
    (h : ∀ k, SignType.sign ((P k x).eval t) = SignType.sign ((P k x).eval t'))
    (j : Fin (D.count + 1)) : (x, t) ∈ sectorSet D.root j ↔ (x, t') ∈ sectorSet D.root j := by
  first
  | rcases eq_or_ne t t' with rfl | htt'
    · rfl
    have hi (i : Fin D.count) :
        (D.root i x < t ↔ D.root i x < t') ∧ (t < D.root i x ↔ t' < D.root i x) := by
      have := D.root_notMem_uIcc_of_sign_eval_eq hder htt' h i
      rw [mem_uIcc] at this
      grind
    simp only [mem_sectorSet, hi]

end Delineation

section MvPolynomial

variable {A : Type*} [CommRing A] {n : ℕ} {φ : A →+* ℝ}
  {F : Finset (MvPolynomial (Fin n) A)[X]} {S : Set (Fin n → ℝ)}

/-- For a delineation of the fibers of `MvPolynomial.finSuccEquiv A n f` over `S`, the polynomial
`f` in `n + 1` variables, evaluated along `φ`, is sign-invariant on every cell of the stack in
`ℝ^(n + 1)`. -/
theorem Delineation.signInvariant_eval₂_of_mem_stackCells
    (D : Delineation fun (p : F) (x : S) ↦ p.1.map (MvPolynomial.eval₂Hom φ x.1))
    {f : MvPolynomial (Fin (n + 1)) A} (hf : MvPolynomial.finSuccEquiv A n f ∈ F)
    {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells S D.root) :
    SignInvariant (fun y ↦ MvPolynomial.eval₂ φ y f) E := by
  first
  | have key : (fun y ↦ MvPolynomial.eval₂ φ y f) ∘ cylinder S =
        fun z ↦ ((MvPolynomial.finSuccEquiv A n f).map (MvPolynomial.eval₂Hom φ z.1.1)).eval z.2 :=
      funext fun z ↦ by
        rw [Function.comp_apply, cylinder_def, MvPolynomial.polynomial_eval_map_finSuccEquiv]
    rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rw [signInvariant_image, key]
    exacts [D.signInvariant_sectionSet ⟨_, hf⟩ i, D.signInvariant_sectorSet ⟨_, hf⟩ j]

end MvPolynomial

end TauCeti
end -- closes the original EOF section from source line 87
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Stack/Delineation.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Projection/Delineability.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Collins delineability

Let `F` be a finite family of polynomials in one distinguished variable over a commutative ring
`R`, and let `φ x : R →+* ℝ` be a family of specializations parametrized by a preconnected space
`X`. If the elements of the Collins projection `F.collinsProjection` depend continuously on `x`
after specialization, and the set of those that vanish does not depend on `x`, then the
specialized family `p.map (φ x)`, `p ∈ F`, has a delineation over `X`: a common stack of
continuous, strictly ordered root functions on whose sections and sectors every member is
sign-invariant (`TauCeti.Delineation`).

The main case is `R = MvPolynomial (Fin n) A` for a coefficient map `φ : A →+* ℝ`, specialized at
the points `x` of a preconnected set `S ⊆ ℝⁿ` by `MvPolynomial.eval₂Hom φ x`. This is Collins'
delineability theorem: if every element of the projection is sign-invariant on `S`, the family is
delineable over `S`. Taking `A = ℝ` and `φ = RingHom.id ℝ` gives real families; taking `A = ℤ`
and `φ = Int.castRingHom ℝ` gives integer families whose projection is computed over `ℤ`.
Nothing is assumed about the formal leading coefficients, which may vanish on `S`, nor are
nullified members excluded: the reducta in the projection account for both. No semialgebraicity of
`S` is needed.
Only the zero pattern of the projection is used, not its signs.

## Main results

* `TauCeti.nonempty_delineation_of_collinsProjection`: a family of specializations along which the
  Collins projection is continuous and has a constant zero pattern delineates the family.
* `TauCeti.nonempty_delineation_of_signInvariant_collinsProjection`: **Collins delineability**
  over a preconnected subset of `ℝⁿ` on which the projection is sign-invariant.
* `TauCeti.nonempty_delineation_image_finSuccEquiv_map_of_signInvariant_collinsProjection`:
  delineability after mapping the coefficients of a multivariate family injectively into `ℝ`.

## References

* G. E. Collins, *Quantifier elimination for real closed fields by cylindrical algebraic
  decomposition*, Lecture Notes in Computer Science 33 (1975), 134–183.
* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Section 5.1 (Theorem 5.16) and Chapter 11.
* D. Jovanović, *Solving Non-Linear Arithmetic*, dissertation, New York University, 2012,
  Definition 2.5 and Theorem 2.6.
-/

public section

open Polynomial

namespace TauCeti

section General

variable {R X : Type*} [CommRing R] [TopologicalSpace X] [PreconnectedSpace X] {F : Finset R[X]}

/-- **Delineability from the Collins projection.** Let `φ x : R →+* ℝ` be specializations
parametrized by a preconnected space `X`. If every element of the Collins projection of `F`
specializes continuously in `x`, and whether it specializes to zero does not depend on `x`, then
the specialized family `p.map (φ x)`, `p ∈ F`, has a delineation over `X`. -/
theorem nonempty_delineation_of_collinsProjection (φ : X → R →+* ℝ)
    (hcont : ∀ a ∈ F.collinsProjection, Continuous fun x ↦ φ x a)
    (hzero : ∀ a ∈ F.collinsProjection, ∀ x y, φ x a = 0 ↔ φ y a = 0) :
    Nonempty (Delineation fun (p : F) x ↦ p.1.map (φ x)) := by
  first
  | refine nonempty_delineation (fun p i ↦ ?_) (fun p ↦ ?_)
      (fun p x y ↦ Finset.natDegree_map_eq_of_collinsProjection (fun a ha ↦ hzero a ha x y) p.2)
      (fun p x y ↦ ?_)
      fun p q _ x y ↦
        Finset.natDegree_gcd_map_eq_of_collinsProjection (fun a ha ↦ hzero a ha x y) p.2 q.2
    · -- the coefficients up to the degree are elements of the projection, the others vanish
      simp only [coeff_map]
      rcases le_or_gt i p.1.natDegree with hi | hi
      · exact hcont _ (Finset.coeff_mem_collinsProjection p.2 p.1.self_mem_reducta hi)
      · simpa [coeff_eq_zero_of_natDegree_lt hi] using continuous_const
    · by_cases h : ∃ x, p.1.map (φ x) = 0
      · obtain ⟨x, hx⟩ := h
        exact .inl fun y ↦
          (Finset.map_eq_zero_iff_of_collinsProjection (fun a ha ↦ hzero a ha x y) p.2).1 hx
      · exact .inr fun x hx ↦ h ⟨x, hx⟩
    · -- count distinct complex roots after composing with the injective map `ℝ → ℂ`
      have hzero' (a) (ha : a ∈ F.collinsProjection) :
          (algebraMap ℝ ℂ).comp (φ x) a = 0 ↔ (algebraMap ℝ ℂ).comp (φ y) a = 0 := by
        simpa using hzero a ha x y
      simpa only [aroots, map_map] using
        Finset.card_roots_toFinset_map_eq_of_collinsProjection hzero' p.2

end General

section MvPolynomial

variable {A : Type*} [CommRing A] {n : ℕ} {φ : A →+* ℝ}
  {F : Finset (MvPolynomial (Fin n) A)[X]} {S : Set (Fin n → ℝ)}

/-- **Collins delineability.** Let `F` be a finite family of polynomials in one distinguished
variable whose coefficients are polynomials over `A` in the base coordinates, and let
`φ : A →+* ℝ`. If every element of the Collins projection of `F` is sign-invariant, after
evaluation along `φ`, on a preconnected set `S ⊆ ℝⁿ`, then the family of fibers
`p.map (MvPolynomial.eval₂Hom φ x)`, `p ∈ F`, `x ∈ S`, has a delineation over `S`.

Only the zero pattern of the projection on `S` is used; see
`TauCeti.nonempty_delineation_of_collinsProjection`. -/
theorem nonempty_delineation_of_signInvariant_collinsProjection (hS : IsPreconnected S)
    (h : ∀ q ∈ F.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval₂ φ x q) S) :
    Nonempty (Delineation fun (p : F) (x : S) ↦ p.1.map (MvPolynomial.eval₂Hom φ x.1)) := by
  first
  | have := isPreconnected_iff_preconnectedSpace.1 hS
    refine nonempty_delineation_of_collinsProjection (fun x : S ↦ MvPolynomial.eval₂Hom φ x.1)
      (fun q _ ↦ ?_) fun q hq x y ↦ ?_
    · simp only [MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval_map]
      exact (MvPolynomial.continuous_eval _).comp continuous_subtype_val
    · simpa only [MvPolynomial.coe_eval₂Hom, sign_eq_zero_iff] using
        (congrArg (· = 0) (signInvariant_def.1 (h q hq) x x.2 y y.2)).to_iff

/-- **Delineability of families mapped to `ℝ`.** Let `P` be a finite family of polynomials in
the variables `X 0, …, X n` over `A`, and let `φ : A →+* ℝ` be injective. If every element of the
Collins projection computed over `A`, with `X 0` singled out, is sign-invariant after evaluation
along `φ` on a preconnected set `S ⊆ ℝⁿ`, then the family obtained by mapping `P` to `ℝ` and
singling out `X 0` has a delineation over `S`. -/
theorem nonempty_delineation_image_finSuccEquiv_map_of_signInvariant_collinsProjection
    [DecidableEq (MvPolynomial (Fin n) A)[X]] [DecidableEq (MvPolynomial (Fin n) ℝ)[X]]
    (hφ : Function.Injective φ) {P : Finset (MvPolynomial (Fin (n + 1)) A)}
    (hS : IsPreconnected S)
    (h : ∀ q ∈ (P.image (MvPolynomial.finSuccEquiv A n)).collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ φ x q) S) :
    Nonempty (Delineation fun (p : P.image fun f ↦ MvPolynomial.finSuccEquiv ℝ n (f.map φ))
      (x : S) ↦ p.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.1)) := by
  first
  | classical
    refine nonempty_delineation_of_signInvariant_collinsProjection hS fun q hq ↦ ?_
    rw [Finset.collinsProjection_image_finSuccEquiv_map hφ] at hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
    simpa only [MvPolynomial.eval₂_id, MvPolynomial.eval_map] using h r hr

end MvPolynomial

end TauCeti
end -- closes the original EOF section from source line 53
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Projection/Delineability.lean -/
