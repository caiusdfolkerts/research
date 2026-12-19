module

public import HeineShephard.Planar.RootSigns

/-! # Rational descriptions of ordered sections and sectors

The signs control which univariate families are nonzero on each fiber.
Therefore one can count shared distinct roots using a product over just
the nonzero families, with no assumptions about collisions or multiplicity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Polynomial
namespace HeineShephard.Planar.RationalSigns

variable {σ : Type} {n : ℕ}

def status (a : ℝ) (S : Finset ℝ) : Prop × ℕ := (a ∈ S, below a S)

theorem Controlled.statusOne (P : Family σ) (T : MvPolynomial σ ℚ) :
    Controlled (fun x => status (ev x T) (P.map (ev x)).roots.toFinset) := by
  apply Controlled.pair _ (Controlled.belowCount _ _)
  apply (Controlled.null P).join (Controlled.zero (P.eval T))
  intro x y hn ht
  simp only [Multiset.mem_toFinset, mem_roots', IsRoot.def, eval_map_apply, ne_eq, hn, ht]

def jointRoots (F : Finset (Family σ)) (x : σ → ℝ) : Finset ℝ :=
  F.biUnion fun P => (P.map (ev x)).roots.toFinset

theorem jointRoots_eq (F A : Finset (Family σ)) (hAF : A ⊆ F) (x : σ → ℝ)
    (hA : ∀ P ∈ F, P ∈ A ↔ P.map (ev x) ≠ 0) :
    jointRoots F x = ((∏ P ∈ A, P).map (ev x)).roots.toFinset := by
  classical
  have hne : ∀ P ∈ A, P.map (ev x) ≠ 0 := fun P hp => (hA P (hAF hp)).mp hp
  rw [Polynomial.map_prod, roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hne)]
  ext r
  simp only [jointRoots, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_bind, Finset.mem_val]
  exact ⟨fun ⟨P, hp, hr⟩ => ⟨P, (hA P hp).mpr (ne_zero_of_mem_roots hr), hr⟩,
    fun ⟨P, hp, hr⟩ => ⟨P, hAF hp, hr⟩⟩

theorem Controlled.statusJoint (F : Finset (Family σ)) (T : MvPolynomial σ ℚ) :
    Controlled (fun x => status (ev x T) (jointRoots F x)) := by
  classical
  apply (Controlled.finite (u := fun x (P : F) => P.val.map (ev x) = 0)
    fun _ => Controlled.null _).join
    (Controlled.finite (u := fun x (A : F.powerset) =>
      status (ev x T) ((∏ P ∈ A.val, P).map (ev x)).roots.toFinset)
      fun _ => Controlled.statusOne _ _)
  intro x y hz hs
  let A := F.filter fun P => P.map (ev x) ≠ 0
  have hAF : A ⊆ F := Finset.filter_subset _ _
  have hx (P : Family σ) (hP : P ∈ F) : P ∈ A ↔ P.map (ev x) ≠ 0 := by simp [A, hP]
  have hy (P : Family σ) (hP : P ∈ F) : P ∈ A ↔ P.map (ev y) ≠ 0 :=
    (hx P hP).trans (not_congr (Iff.of_eq (congrFun hz ⟨P,hP⟩)))
  rw [jointRoots_eq F A hAF x hx, jointRoots_eq F A hAF y hy]
  exact congrFun hs ⟨A, Finset.mem_powerset.mpr hAF⟩

theorem Controlled.cylinder (F : Finset (Family (Fin n))) :
    Controlled (fun y : Fin (n+1) → ℝ => status (y 0) (jointRoots F (Fin.tail y))) := by
  classical
  let lift := (MvPolynomial.rename (R := ℚ) (Fin.succ (n := n))).toRingHom
  have he (P : Family (Fin n)) (y : Fin (n+1) → ℝ) :
      (P.map lift).map (ev y) = P.map (ev (Fin.tail y)) := by
    ext j
    simp only [coeff_map, lift, ev, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.eval₂Hom_rename]
    rfl
  convert Controlled.statusJoint (F.image (fun P => P.map lift)) (MvPolynomial.X 0) using 1
  funext y
  simp only [jointRoots, Finset.image_biUnion, he]
  simp [ev]

end HeineShephard.Planar.RationalSigns
