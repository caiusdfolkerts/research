module

public import HeineShephard.Curvature.ComputableArithmetic
public import HeineShephard.Curvature.Basis

/-!
# Uniform codes for rational homogeneous polynomials

The exponents are the same multi-indices used for volume coefficients.
At fixed degree each coefficient has its own address in a rational list.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume.Represented HeineShephard.Uniform VolumePolynomials MvPolynomial

variable {d l : ℕ}

def indices (d l : ℕ) := (words d (l + 1)).filter fun w => w.sum = l

def multi (a : MultiIndex d l) := pack a.val

theorem mem_indices {w : Word} :
    w ∈ indices d l ↔ ∃ a : MultiIndex d l, multi a = w := by
  rw [indices, List.mem_filter, mem_words, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, rfl⟩, hv⟩
    exact ⟨⟨v, by simpa only [pack, List.sum_ofFn] using hv⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.val, rfl⟩, by simpa only [multi, pack, List.sum_ofFn] using a.property⟩

theorem all_indices (d l : ℕ) (P : Word → Prop) :
    AllMem (indices d l) P ↔ ∀ a : MultiIndex d l, P (multi a) := by
  simp only [AllMem, mem_indices, forall_exists_index, forall_apply_eq_imp_iff]

theorem sum_indices {R : Type} [AddCommMonoid R] (d l : ℕ) (f : Word → R) :
    ((indices d l).map f).sum = ∑ a : MultiIndex d l, f (multi a) := by
  exact sum_words_filter (fun w => w.sum = l) (fun v : Fin d → Fin (l + 1) =>
    ∑ i, (v i).val = l) (fun v => by simp [pack, List.sum_ofFn]) f

def coordinate (l : ℕ) (c : List ℚ) (w : Word) : ℚ := c.getD (Nat.ofDigits (l + 2) w) 0

theorem coordinate_multi (c : List ℚ) (a : MultiIndex d l) :
    coordinate l c (multi a) = coefficients d l c a := rfl

noncomputable def polynomial (d l : ℕ) (c : List ℚ) : Poly d :=
  ∑ a : MultiIndex d l, monomial (exponent a) (coordinate l c (multi a))

theorem homogeneous_polynomial (d l : ℕ) (c : List ℚ) : (polynomial d l c).IsHomogeneous l :=
  IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_monomial _ (degree_exponent a)

theorem coeff_polynomial (c : List ℚ) (a : MultiIndex d l) :
    (polynomial d l c).coeff (exponent a) = coordinate l c (multi a) := by
  simp [polynomial, coeff_monomial, exponent_injective.eq_iff]

theorem homogeneous_ext {p q : Poly d} (hp : p.IsHomogeneous l) (hq : q.IsHomogeneous l)
    (h : ∀ a : MultiIndex d l, p.coeff (exponent a) = q.coeff (exponent a)) : p = q := by
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = l
  · rw [← exponent_multiIndexOfDegree e he, h]
  · rw [Finsupp.degree_eq_weight_one] at he
    exact (not_ne_iff.mp (fun h => he (hp h))).trans (not_ne_iff.mp (fun h => he (hq h))).symm

theorem exists_polynomial {p : Poly d} (hp : p.IsHomogeneous l) :
    ∃ c, polynomial d l c = p := by
  obtain ⟨c, hc⟩ := coefficients_surjective d l (fun a => p.coeff (exponent a))
  refine ⟨c, homogeneous_ext (homogeneous_polynomial _ _ _) hp fun a => ?_⟩
  rw [coeff_polynomial, coordinate_multi, hc]

theorem polynomial_zero_iff (d l : ℕ) (c : List ℚ) :
    polynomial d l c = 0 ↔ AllMem (indices d l) (fun w => coordinate l c w = 0) := by
  rw [all_indices]
  constructor
  · intro h a
    rw [← coeff_polynomial c a, h]
    rfl
  · intro h
    apply homogeneous_ext (homogeneous_polynomial _ _ _) (isHomogeneous_zero _ _ _)
    intro a
    rw [coeff_polynomial, h a]
    rfl

theorem polynomial_one_iff (d : ℕ) (c : List ℚ) :
    polynomial d 0 c = 1 ↔ AllMem (indices d 0) (fun w => coordinate 0 c w = 1) := by
  have h₀ (a : MultiIndex d 0) : (1 : Poly d).coeff (exponent a) = 1 := by
    rw [(Finsupp.degree_eq_zero_iff _).mp (degree_exponent a)]
    simp
  rw [all_indices]
  constructor
  · intro h a
    rw [← coeff_polynomial c a, h, h₀]
  · intro h
    apply homogeneous_ext (homogeneous_polynomial _ _ _) (isHomogeneous_one _ _)
    intro a
    rw [coeff_polynomial, h a, h₀]

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_indices {d l : α → ℕ} (hd : Primitive d) (hl : Primitive l) :
    Primitive (fun x => indices (d x) (l x)) := by
  unfold indices
  fun_prop

@[fun_prop] theorem primitive_coordinate {l : α → ℕ} {c : α → List ℚ} {w : α → Word}
    (hl : Primitive l) (hc : Primitive c) (hw : Primitive w) :
    Primitive (fun x => coordinate (l x) (c x) (w x)) := by
  unfold coordinate
  fun_prop

@[fun_prop] theorem effective_indices {d l : α → ℕ} (hd : Effective d) (hl : Effective l) :
    Effective (fun x => indices (d x) (l x)) :=
  (primitive_indices Primitive.fst Primitive.snd).effective.comp (hd.pair hl)

@[fun_prop] theorem effective_coordinate {l : α → ℕ} {c : α → List ℚ} {w : α → Word}
    (hl : Effective l) (hc : Effective c) (hw : Effective w) :
    Effective (fun x => coordinate (l x) (c x) (w x)) :=
  (primitive_coordinate Primitive.fst (Primitive.fst.comp Primitive.snd)
    (Primitive.snd.comp Primitive.snd)).effective.comp (hl.pair (hc.pair hw))

end HeineShephard.Curvature.Data
