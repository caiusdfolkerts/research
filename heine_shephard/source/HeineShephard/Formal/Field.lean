/-
Copyright (c) 2026 Caius Folkerts. Released under the Apache 2.0 license.
-/
module

public import Mathlib.ModelTheory.Definability
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# First-order definability in expansions of the ordered real field

The operations below act on Mathlib's actual first-order graphs. All parameters
remain in the given set A, which may be empty. In particular no limit, supremum,
period or auxiliary real constant is implicitly named.
-/

@[expose] public section
open FirstOrder
namespace HeineShephard

/-- The ordered ring operations are definable over the allowed parameters.
This also covers languages in which the operations are given by graphs. -/
class FieldDefs (L : Language) [L.Structure ℝ] (A : Set ℝ) : Prop where
  zero : A.DefinableFun L (fun _ : Fin 0 → ℝ => (0 : ℝ))
  one : A.DefinableFun L (fun _ : Fin 0 → ℝ => (1 : ℝ))
  add : A.DefinableFun L (fun x : Fin 2 → ℝ => x 0 + x 1)
  mul : A.DefinableFun L (fun x : Fin 2 → ℝ => x 0 * x 1)
  le : A.Definable L {x : Fin 2 → ℝ | x 0 ≤ x 1}

end HeineShephard
open HeineShephard
namespace Set
variable {L : Language} [L.Structure ℝ] {A : Set ℝ} {ι κ : Type}

/-- Existential quantification, with the new coordinate at `none`. -/
theorem Definable.exists_real {P : (ι → ℝ) → ℝ → Prop}
    (h : A.Definable L {x : Option ι → ℝ | P (x ∘ some) (x none)}) :
    A.Definable L {x | ∃ y, P x y} := by
  have h' := h.preimage_comp (fun i : Option ι => i.elim (Sum.inr ()) Sum.inl)
  convert h'.exists_of_finite using 1
  ext x
  change (∃ y, P x y) ↔ ∃ u : Unit → ℝ, P x (u ())
  exact ⟨fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩, fun ⟨u, hu⟩ => ⟨_, hu⟩⟩

theorem Definable.forall_real {P : (ι → ℝ) → ℝ → Prop}
    (h : A.Definable L {x : Option ι → ℝ | P (x ∘ some) (x none)}) :
    A.Definable L {x | ∀ y, P x y} := by
  convert (Definable.exists_real (P := fun x y => ¬ P x y) h.compl).compl using 1
  ext; simp

theorem Definable.imp {p q : (ι → ℝ) → Prop} (hp : A.Definable L {x | p x})
    (hq : A.Definable L {x | q x}) : A.Definable L {x | p x → q x} := by
  convert hp.compl.union hq using 1
  ext; simp [imp_iff_not_or]

namespace DefinableFun

variable {f g : (ι → ℝ) → ℝ}

theorem reindex (hf : A.DefinableFun L f) (u : ι → κ) :
    A.DefinableFun L (fun x => f (x ∘ u)) := by
  exact Definable.preimage_comp (Option.map u) hf

theorem pair (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.DefinableMap L (fun x => ![f x, g x]) := by
  intro i
  fin_cases i
  · exact hf
  · exact hg

variable [FieldDefs L A]

@[fun_prop] theorem zero : A.DefinableFun L (fun _ : ι → ℝ => (0 : ℝ)) :=
  (FieldDefs.zero (L := L) (A := A)).reindex Fin.elim0

@[fun_prop] theorem one : A.DefinableFun L (fun _ : ι → ℝ => (1 : ℝ)) :=
  (FieldDefs.one (L := L) (A := A)).reindex Fin.elim0

@[fun_prop] theorem add (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.DefinableFun L (fun x => f x + g x) :=
  DefinableFun.comp (hf.pair hg) FieldDefs.add

@[fun_prop] theorem mul (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.DefinableFun L (fun x => f x * g x) :=
  DefinableFun.comp (hf.pair hg) FieldDefs.mul

theorem le (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {x | f x ≤ g x} :=
  FieldDefs.le.preimage_map (hf.pair hg)

theorem lt (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {x | f x < g x} := by
  convert (hg.le hf).compl using 1
  ext; simp

@[fun_prop] theorem neg (hf : A.DefinableFun L f) :
    A.DefinableFun L (fun x => -f x) := by
  have hy : A.DefinableFun L (fun x : Option ι → ℝ => x none) := proj L
  unfold DefinableFun
  convert ((hf.reindex some).add hy).ofPred_eq zero using 1
  ext x
  exact neg_eq_iff_add_eq_zero

@[fun_prop] theorem sub (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.DefinableFun L (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[fun_prop] theorem inv (hf : A.DefinableFun L f) :
    A.DefinableFun L (fun x => (f x)⁻¹) := by
  have hy : A.DefinableFun L (fun x : Option ι → ℝ => x none) := proj L
  have hx := hf.reindex some
  unfold DefinableFun
  convert ((hx.mul hy).ofPred_eq one).union
      ((hx.ofPred_eq zero).inter (hy.ofPred_eq zero)) using 1
  ext x
  change (f (x ∘ some))⁻¹ = x none ↔
    f (x ∘ some) * x none = 1 ∨ (f (x ∘ some) = 0 ∧ x none = 0)
  by_cases h : f (x ∘ some) = 0
  · simp [h, eq_comm]
  simp only [h, false_and, or_false]
  rw [← mul_right_inj' h, mul_inv_cancel₀ h, eq_comm]

@[fun_prop] theorem div (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.DefinableFun L (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

@[fun_prop] theorem pow (hf : A.DefinableFun L f) (n : ℕ) :
    A.DefinableFun L (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (ι := ι) (L := L) (A := A))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

@[fun_prop] theorem nat (n : ℕ) :
    A.DefinableFun L (fun _ : ι → ℝ => (n : ℝ)) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using (zero (ι := ι) (L := L) (A := A))
  | succ n ih => simpa only [Nat.cast_succ] using ih.add one

@[fun_prop] theorem int (z : ℤ) :
    A.DefinableFun L (fun _ : ι → ℝ => (z : ℝ)) := by
  cases z with
  | ofNat n => simpa using (nat (ι := ι) (L := L) (A := A) n)
  | negSucc n => simpa using (nat (ι := ι) (L := L) (A := A) (n+1)).neg

@[fun_prop] theorem rat (q : ℚ) :
    A.DefinableFun L (fun _ : ι → ℝ => (q : ℝ)) := by
  simpa only [Rat.cast_def] using
    (int (ι := ι) (L := L) (A := A) q.num).div (nat q.den)

end DefinableFun
end Set
