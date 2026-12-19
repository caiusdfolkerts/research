module

public import HeineShephard.Planar.Semialgebraic

/-! # A finite polynomial sign test on the independent matrix entries

The same finite table works over arbitrary real inputs and at rational inputs
using only rational polynomial evaluation. The table is given existentially.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MvPolynomial

namespace HeineShephard.Planar

variable {σ : Type} {n : ℕ}

theorem sign_at_rat (x : σ → ℚ) (p : MvPolynomial σ ℚ) :
    SignType.sign (RationalSigns.ev ((algebraMap ℚ ℝ) ∘ x) p) =
      SignType.sign (eval x p) := by
  have he : RationalSigns.ev ((algebraMap ℚ ℝ) ∘ x) p =
      (algebraMap ℚ ℝ) (eval x p) := by
    rw [RationalSigns.ev,coe_eval₂Hom,eval₂_eq_eval_map,map_eval]
  rw [he]
  change SignType.sign (↑(eval x p) : ℝ) = SignType.sign (eval x p)
  simp only [sign_apply,Rat.cast_pos,Rat.cast_lt_zero]

/-- Every symmetric matrix of order n is specified by unordered pairs,
including pairs on the diagonal. -/
def symEntries (e : Sym2 (Fin n) ≃ σ) (x : σ → ℝ) : Mat n :=
  Matrix.of fun i j => x (e s(i,j))

theorem symEntries_symm (e : Sym2 (Fin n) ≃ σ) (x : σ → ℝ) : (symEntries e x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [symEntries,Matrix.of_apply,Sym2.eq_swap (a := j) (b := i)]

theorem symEntries_surj (e : Sym2 (Fin n) ≃ σ) {B : Mat n} (hb : B.IsSymm) :
    ∃ x, symEntries e x = B := by
  refine ⟨(Sym2.lift ⟨fun i j => B i j,fun i j => (hb.apply i j).symm⟩) ∘ e.symm,?_⟩
  ext i j
  simp only [symEntries,Matrix.of_apply,Function.comp_apply,Equiv.symm_apply_apply,Sym2.lift_mk]

theorem matrix_sign_table [Finite σ] (hn : 0 < n) (e : Sym2 (Fin n) ≃ σ) :
    ∃ F : Finset (MvPolynomial σ ℚ), ∃ accept : Finset (F → SignType),
      (∀ x : σ → ℝ, IsMixedArea (symEntries e x) ↔
        (fun p : F => SignType.sign (RationalSigns.ev x p.val)) ∈ accept) ∧
      (∀ x : σ → ℚ, IsMixedArea (symEntries e ((algebraMap ℚ ℝ) ∘ x)) ↔
        (fun p : F => SignType.sign (eval x p.val)) ∈ accept) := by
  classical
  have hs : IsSemialgebraicOverQ {x | IsMixedArea (symEntries e x)} := by
    apply RationalSigns.controlled_iff.mp
    simp only [Set.mem_ofPred_eq,ordered_gram_criterion hn (symEntries_symm _ _)]
    exact orderedGram_projection (fun i j => e s(i,j))
  obtain ⟨F,Φ,hΦ⟩ := hs
  let accept := Finset.univ.filter Φ
  have test (x : σ → ℝ) : IsMixedArea (symEntries e x) ↔
      (fun p : F => SignType.sign (RationalSigns.ev x p.val)) ∈ accept := by
    have hh := Set.ext_iff.mp hΦ x
    simpa only [Set.mem_ofPred_eq,RationalSigns.ev,accept, Finset.mem_filter, Finset.mem_univ, true_and] using hh
  exact ⟨F,accept,test,fun x => by simp_rw [test,sign_at_rat]⟩

/-- The final observation of §3.2. No extra variables enter the sign test. -/
theorem four_sign_table :
    ∃ e : Sym2 (Fin 4) ≃ Fin 10, ∃ F : Finset (MvPolynomial (Fin 10) ℚ),
      ∃ accept : Finset (F → SignType), ∀ x : Fin 10 → ℝ,
        IsMixedArea (symEntries e x) ↔
          (fun p : F => SignType.sign (RationalSigns.ev x p.val)) ∈ accept := by
  have hc : Fintype.card (Sym2 (Fin 4)) = 10 := by rw [Sym2.card,Fintype.card_fin]; decide
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨F,accept,h,_⟩ := matrix_sign_table (by norm_num : 0 < 4) e
  exact ⟨e,F,accept,h⟩

end HeineShephard.Planar
