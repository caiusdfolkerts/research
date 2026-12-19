module

public import HeineShephard.Planar.RationalSigns
public import TauCeti.Algebra.Polynomial.RealClosed.RootsBelow
public import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex
public import TauCeti.RingTheory.Polynomial.Reductum

/-! # Rational sign tests for specialized root counts

The method is that of the Tau Ceti real-algebraic geometry library,
`Semialgebraic/RootCount` and `Semialgebraic/SharedRoots`.
By applying its signed subresultant theorem to the real specializations
of a family over ℚ, all auxiliary polynomials remain over ℚ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Polynomial
namespace HeineShephard.Planar.RationalSigns
variable {σ : Type}

abbrev Family (σ : Type) := (MvPolynomial σ ℚ)[X]

theorem Controlled.vanish (P : Family σ) :
    Controlled (fun x => fun j : ℕ => (P.map (ev x)).coeff j = 0) := by
  apply Controlled.map
    (Controlled.finite (u := fun x (i : Fin (P.natDegree+1)) => ev x (P.coeff i) = 0)
      fun _ => Controlled.zero _)
  intro x y h
  funext j
  by_cases hj : j < P.natDegree + 1
  · simp only [coeff_map]
    exact congrFun h ⟨j, hj⟩
  · simp [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega)]

theorem Controlled.null (P : Family σ) : Controlled (fun x => P.map (ev x) = 0) := by
  apply (Controlled.vanish P).map
  intro x y h
  have he (q : ℝ[X]) : q = 0 ↔ ∀ j, q.coeff j = 0 :=
    ⟨fun eqn => by simp [eqn], fun hz => by ext j; simp [hz]⟩
  rw [he, he]
  exact congrArg (fun f : ℕ → Prop => ∀ i, f i) h

theorem Controlled.degree (P : Family σ) : Controlled (fun x => (P.map (ev x)).natDegree) := by
  apply (Controlled.vanish P).map
  intro x y h
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact (congrFun h j).mpr (coeff_eq_zero_of_natDegree_lt hj)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact (congrFun h j).mp (coeff_eq_zero_of_natDegree_lt hj)

theorem Controlled.pmv (L : List (MvPolynomial σ ℚ)) :
    Controlled (fun x => (L.map (ev x)).permanencesMinusVariations) := by
  classical
  refine ⟨L.toFinset, fun x y h => List.permanencesMinusVariations_congr ?_⟩
  simp only [List.map_map]
  exact List.map_congr_left fun p hp => h p (List.mem_toFinset.mpr hp)

/-- A single rational list works on the entire degree-`d` stratum. -/
def countList (P : Family σ) (d : ℕ) : List (MvPolynomial σ ℚ) :=
  let Q := P.reductum (d + 1)
  (List.range (d + 1)).reverse.map (signedPsc Q (derivative Q) d (d - 1))

theorem root_count {P : Family σ} {x : σ → ℝ} {d : ℕ}
    (hd : (P.map (ev x)).natDegree = d) :
    ((P.map (ev x)).roots.toFinset.card : ℤ) =
      ((countList P d).map (ev x)).permanencesMinusVariations := by
  rw [card_roots_toFinset_eq_permanencesMinusVariations_signedPsc, natDegree_derivative, hd]
  have he : P.map (ev x) = (P.reductum (d + 1)).map (ev x) := by
    rw [← hd, map_reductum_natDegree_map_add_one]
  rw [he, derivative_map]
  apply congrArg List.permanencesMinusVariations
  unfold countList
  rw [List.map_map]
  exact List.map_congr_left fun _ _ => signedPsc_map_map _ _ _ _ _ _

theorem Controlled.rootCount (P : Family σ) :
    Controlled (fun x => (P.map (ev x)).roots.toFinset.card) := by
  apply (Controlled.degree P).join
    (Controlled.finite (u := fun x (i : Fin (P.natDegree+1)) =>
      ((countList P i).map (ev x)).permanencesMinusVariations) fun _ => Controlled.pmv _)
  intro x y hd hs
  have h := congrFun hs ⟨(P.map (ev x)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩
  exact Int.ofNat_inj.mp ((root_count (P := P) (x := x) rfl).trans
    (h.trans (root_count hd.symm).symm))

def below (a : ℝ) (S : Finset ℝ) : ℕ := (S.filter (· < a)).card

theorem Controlled.belowCount (P : Family σ) (T : MvPolynomial σ ℚ) :
    Controlled (fun x => below (ev x T) (P.map (ev x)).roots.toFinset) := by
  classical
  let Q := P.comp (C T - X ^ 2)
  have hcount (x : σ → ℝ) (h : P.map (ev x) ≠ 0) :
      (Q.map (ev x)).roots.toFinset.card = 2 * below (ev x T) (P.map (ev x)).roots.toFinset +
        if ev x (P.eval T) = 0 then 1 else 0 := by
    simp only [Q, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, card_roots_toFinset_comp_C_sub_X_sq h, IsRoot.def,
      eval_map_apply, below]
  apply (Controlled.null P).join (Controlled.rootCount Q)
  -- The parity term also detects a root at the endpoint.
  intro x y hn hc
  by_cases h : P.map (ev x) = 0
  · simp [h, hn.mp h, below]
  rw [hcount x h, hcount y (mt hn.mpr h)] at hc
  split_ifs at hc <;> omega

end HeineShephard.Planar.RationalSigns
