module

public import HeineShephard.Curvature.CompilerSplit
public import Mathlib.Data.List.Count

/-!
# Partial derivatives in the spherical variables

Delete one occurrence of the requested variable in each monomial
and multiply by its multiplicity. This operation commutes with
separating the first block of variables.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MvPolynomial MixedVolume.Represented

variable {d : ℕ} {α : Type} [Representation α]

def diff (i : ℕ) (p : Poly) : Poly :=
  p.map fun m => (m.1 * (frequency m.2 i : ℚ), m.2.erase i)

@[fun_prop] theorem primitive_erase {w : α → Word} {i : α → ℕ} (hw : Primitive w) (hi : Primitive i) :
    Primitive (fun x => (w x).erase (i x)) := by
  let step := fun (i j : ℕ) (p : Word × Word) =>
    (j :: p.1, if j = i then p.1 else j :: p.2)
  have h : Primitive (fun x => (w x).foldr (step (i x)) ([], [])) := by
    unfold step
    fun_prop
  refine (Primitive.snd.comp h).of_eq ?_
  intro x
  have he (l : Word) : l.foldr (step (i x)) ([], []) = (l, l.erase (i x)) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldr_cons, ih]
      by_cases hj : j = i x <;> simp [step, hj]
  exact congrArg Prod.snd (he _)

@[fun_prop] theorem primitive_diff {p : α → Poly} {i : α → ℕ} (hi : Primitive i) (hp : Primitive p) :
    Primitive (fun x => diff (i x) (p x)) := by unfold diff frequency; fun_prop

@[fun_prop] theorem effective_diff {p : α → Poly} {i : α → ℕ} (hi : Effective i) (hp : Effective p) :
    Effective (fun x => diff (i x) (p x)) :=
  (primitive_diff Primitive.fst Primitive.snd).effective.comp (hi.pair hp)

theorem powers_erase (w : Word) (i : ℕ) :
    powers (w.erase i) = powers w - Finsupp.single i 1 := by
  have hfreq (v : Word) (j : ℕ) : frequency v j = v.count j := by
    induction v with
    | nil => rfl
    | cons x v ih =>
      unfold frequency at *
      by_cases h : x = j <;> simp [h, ih]
  ext j
  rw [Finsupp.tsub_apply, powers_apply, powers_apply, hfreq, hfreq, List.count_erase]
  by_cases h : i = j <;> simp [h, Ne.symm]

theorem denote_diff (i : ℕ) (p : Poly) : denote (diff i p) = pderiv i (denote p) := by
  induction p with
  | nil => simp [diff]
  | cons m p ih =>
    unfold diff at ih ⊢
    rw [List.map_cons, denote_cons, ih, denote_cons, map_add, term, term, pderiv_monomial,
      powers_erase, powers_apply]

theorem separate_pderiv (i : Fin d) (P : Ring) :
    separate d (pderiv i.val P) = pderiv i (separate d P) := by
  have hx (j : ℕ) : separate d (pderiv i.val (X j)) = pderiv i (separate d (X j)) := by
    by_cases h : j = i.val
    · rw [h, separate_X, pderiv_X_self, pderiv_X_self, map_one]
    rw [pderiv_X_of_ne h, map_zero]
    by_cases hj : j < d
    · rw [separate_X ⟨j,hj⟩, pderiv_X_of_ne (show (⟨j,hj⟩ : Fin d) ≠ i from
        fun he => h (congrArg Fin.val he))]
    simp [separate, hj]
  induction P using MvPolynomial.induction_on with
  | C q => rw [pderiv_C, map_zero, separate_C, pderiv_C]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X _ j hp => rw [pderiv_mul, map_add, map_mul, map_mul, hp, hx, map_mul, pderiv_mul]

theorem separate_diff (i : Fin d) (p : Poly) :
    separate d (denote (diff i.val p)) = pderiv i (separate d (denote p)) := by
  rw [denote_diff, separate_pderiv]

end HeineShephard.Curvature.Checker
