# Barycentric subdivision preserves face rings as modules

[![Build](https://img.shields.io/github/actions/workflow/status/caiusdfolkerts/research/project-barycentric_invariance.yml?branch=main&label=&style=flat)](https://github.com/caiusdfolkerts/research/actions/workflows/project-barycentric_invariance.yml)

[Paper (PDF)](paper.pdf) · [TeX](https://caiusfolkerts.com/research/papers/barycentric-face-rings/barycentric-face-rings-tex.zip) · [Lean statement](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem13.lean#L10483-L10486) · [Result index](#main-results)

This project contains the full Lean4 formalisation for all principal results in my paper *Barycentric subdivision preserves face rings as modules*.

## Verification

If you have Elan and Git installed, run below commands from this directory.

```sh
lake exe cache get
lake build
```

## Main results

Numbered references below follow the version used for the Lean formalisation. The linked paper has been revised.

Here's a guide to help you navigate this repo! All verified theorems/propositions/corollaries are linked to their corresponding Lean4 declarations in the table below. Note declaration names use `FourPapers.Universal`.

| Paper result | Lean statements | Formalised content |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem13.lean#L10477-L10478), [`theoremOneParameterModuleEquiv`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem13.lean#L10483-L10486) | The coherent parameter-module comparison for the original quotient rings. |
| Theorem 1.2 ([excerpt](#theorem-12)) | [`theorem_1_2`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem12.lean#L34204-L34207), [`theorem_1_2_relative`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem12.lean#L33574-L33577), [`theorem_1_2_multiplicative`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem12.lean#L35345-L35352), [`theorem_1_2_relative_multiplicative`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem12.lean#L37736-L37743), [`theorem_1_2_equivariant`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem12.lean#L34214-L34220), [`theorem_1_2_grothendieck`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem12.lean#L34266-L34269) | Actual derived Tor, absolute and relative filtrations, both products, equivariance and field representation classes. |
| Theorem 1.3 | [`theorem_1_3_uniform_iff`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem13.lean#L22340-L22343) | Both directions of the factorial-unit criterion, including nonisomorphism without that hypothesis. |
| Theorem 9.4 ([excerpt](#theorem-94)) | [`theorem_9_4_scalarIdeal`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem94.lean#L28984-L28987), [`theorem_9_4_obstructionModule`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem94.lean#L28994-L28997), [`theorem_9_4_universalAnnihilator`](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/barycentric_invariance/source/theorem94.lean#L29013-L29014) | The exact factorial scalar ideal, coherent comparison module and first-cohomology obstruction. |

## Lean statements from the larger files

The following excerpts show the declaration headers for Theorems 1.2 and 9.4 in case GitHub truncates the source preview.

### Theorem 1.2

```lean
def theorem_1_2 (j i : ℕ) :
    originalTorAssociatedGraded K hs d hrank j i ≃ₗ[K]
      (⨁ S : {S : Finset (Fin d) // rankSubsetDegree S = j},
        rankSelectedCohomology K hs d hrank S.val i)

def theorem_1_2_relative (j i : ℕ) :
    originalRelativeTorAssociatedGraded K hs d hrank Q hQ j i ≃ₗ[K]
      (⨁ S : {S : Finset (Fin d) // rankSubsetDegree S = j},
        rankSelectedRelativeCohomology K hs d hrank Q S.val i)

theorem theorem_1_2_multiplicative (j k i l : ℕ)
    (x : originalTorAssociatedGraded K hs d hrank j i)
    (y : originalTorAssociatedGraded K hs d hrank k l) :
    theorem_1_2 K hs d hrank (j + k) (i + l)
        (originalTorAssociatedGradedProduct K hs d hrank j k i l x y) =
      rankSelectedCohomologyProduct K hs d hrank j k i l
        (theorem_1_2 K hs d hrank j i x)
        (theorem_1_2 K hs d hrank k l y)

theorem theorem_1_2_relative_multiplicative (j k i l : ℕ)
    (x : originalRelativeTorAssociatedGraded K hs d hrank Q hQ j i)
    (y : originalRelativeTorAssociatedGraded K hs d hrank Q hQ k l) :
    theorem_1_2_relative K hs d hrank Q hQ (j + k) (i + l)
      (originalRelativeTorAssociatedGradedProduct K hs d hrank Q hQ j k i l x y) =
    rankSelectedRelativeCohomologyProduct K hs d hrank Q hQ j k i l
      (theorem_1_2_relative K hs d hrank Q hQ j i x)
      (theorem_1_2_relative K hs d hrank Q hQ k l y)

theorem theorem_1_2_equivariant (j i : ℕ) (g : G)
    (x : originalTorAssociatedGraded K hs d hrank j i) :
    theorem_1_2 K hs d hrank j i
      (originalTorAssociatedRepresentation K hs d hrank a j i g x) =
      DirectSum.lmap (fun S : {S : Finset (Fin d) // rankSubsetDegree S = j} =>
        (rankSelectedCohomologyAction K hs d hrank (a.orderIso g) S.val i).hom)
        (theorem_1_2 K hs d hrank j i x)

theorem theorem_1_2_grothendieck (j i : ℕ) :
    classOf K G (originalTorFiniteRepresentation K hs d hrank a j i) =
      ∑ S : {S : Finset (Fin d) // rankSubsetDegree S = j},
        classOf K G (rankSelectedFiniteRepresentation K hs d hrank a S.val i)
```

### Theorem 9.4

```lean
theorem theorem_9_4_scalarIdeal :
    invariantScalarIdeal K (fun σ : Equiv.Perm V => finsetOrderCongr σ)
      simplexOrderAction_one simplexOrderAction_mul =
      Ideal.span {((Fintype.card V - 1).factorial : K)}

def theorem_9_4_obstructionModule :
    Submodule.span K {(comparisonObstruction K (simplex_isSimplicialPoset (V := V))
      (fun σ : Equiv.Perm V => finsetOrderCongr σ) simplexOrderAction_one simplexOrderAction_mul)} ≃ₗ[K]
      (K ⧸ Ideal.span {((Fintype.card V - 1).factorial : K)})

theorem theorem_9_4_universalAnnihilator (d : ℕ) (hrank : ∀ p : P, faceRank p ≤ d) :
    ((d - 1).factorial : K) • comparisonObstruction K hs act h₁ hmul = 0
```
