module

public import HeineShephard.Curvature.UniformWords
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Arithmetic closure rules used in the tabulation programs
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume.Represented

variable {α β : Type} [Representation α] [Representation β]

@[fun_prop] theorem primitive_factorial {n : α → ℕ} (hn : Primitive n) :
    Primitive (fun x => (n x).factorial) := by
  have h : Primitive (fun p : α × ℕ × ℕ => (p.2.1 + 1) * p.2.2) := by fun_prop
  apply (Primitive.nat_rec hn (Primitive.const 1) h).of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ i ih => rw [Nat.factorial_succ, Nat.rec_add_one, ih]

@[fun_prop] theorem primitive_choose {n k : α → ℕ} (hn : Primitive n) (hk : Primitive k) :
    Primitive (fun x => (n x).choose (k x)) := by
  have h : Primitive (fun x => if k x ≤ n x then
      (n x).factorial / ((k x).factorial * (n x - k x).factorial) else 0) := by fun_prop
  apply h.of_eq
  intro x
  split
  next he => exact (Nat.choose_eq_factorial_div_factorial he).symm
  next he => exact (Nat.choose_eq_zero_of_lt (lt_of_not_ge he)).symm

@[fun_prop] theorem primitive_multichoose {n k : α → ℕ} (hn : Primitive n) (hk : Primitive k) :
    Primitive (fun x => (n x).multichoose (k x)) := by
  simp_rw [Nat.multichoose_eq]
  fun_prop

@[fun_prop] theorem effective_choose {n k : α → ℕ} (hn : Effective n) (hk : Effective k) :
    Effective (fun x => (n x).choose (k x)) :=
  (primitive_choose Primitive.fst Primitive.snd).effective.comp (hn.pair hk)

@[fun_prop] theorem effective_words {n k : α → ℕ} (hn : Effective n) (hk : Effective k) :
    Effective (fun x => words (n x) (k x)) :=
  (primitive_words Primitive.fst Primitive.snd).effective.comp (hn.pair hk)

@[fun_prop] theorem effective_append {f g : α → List β} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x ++ g x) :=
  (Primitive.list_append Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

@[fun_prop] theorem effective_nat_add {n k : α → ℕ} (hn : Effective n) (hk : Effective k) :
    Effective (fun x => n x + k x) :=
  (Primitive.nat_add Primitive.fst Primitive.snd).effective.comp (hn.pair hk)

@[fun_prop] theorem effective_nat_sub {n k : α → ℕ} (hn : Effective n) (hk : Effective k) :
    Effective (fun x => n x - k x) :=
  (Primitive.nat_sub Primitive.fst Primitive.snd).effective.comp (hn.pair hk)

@[fun_prop] theorem effective_nat_mul {n k : α → ℕ} (hn : Effective n) (hk : Effective k) :
    Effective (fun x => n x * k x) :=
  (Primitive.nat_mul Primitive.fst Primitive.snd).effective.comp (hn.pair hk)

@[fun_prop] theorem effective_inv {x : α → ℚ} (hx : Effective x) :
    Effective (fun a => (x a)⁻¹) := Primitive.id.inv.effective.comp hx

end HeineShephard.Curvature.Data
