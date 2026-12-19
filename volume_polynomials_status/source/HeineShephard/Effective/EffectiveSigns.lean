/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
/- Decidable coefficient-sign branches with exact primitive-recursive semantics. -/
module

public import mixed_volume.computability.rational_primrec

set_option autoImplicit false

@[expose] public section

namespace MixedVolume.EffectiveSigns
open RationalCode

/-- Sign detection uses integer comparisons on a denominator-positive code. -/
def Nonnegative (c : Code) : Prop := c.2.1 ≤ c.1

instance (c : Code) : Decidable (Nonnegative c) := inferInstanceAs (Decidable (c.2.1 ≤ c.1))

theorem nonnegative_iff (c : Code) : Nonnegative c ↔ 0 ≤ eval c := by
  have hd : 0 < (denominator c : ℚ) := by exact_mod_cast denominator_pos c
  rw [eval,le_div_iff₀ hd,zero_mul,sub_nonneg]
  exact_mod_cast (Iff.rfl : c.2.1 ≤ c.1 ↔ c.2.1 ≤ c.1)

theorem nonnegative_primrec : PrimrecPred Nonnegative :=
  Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) Primrec.fst

def AllNonnegative {n : ℕ} (c : Fin n → Code) : Prop := ∀ i, Nonnegative (c i)

instance {n : ℕ} (c : Fin n → Code) : Decidable (AllNonnegative c) :=
  inferInstanceAs (Decidable (∀ i, Nonnegative (c i)))

theorem allNonnegative_iff {n : ℕ} (c : Fin n → Code) :
    AllNonnegative c ↔ ∀ i, 0 ≤ eval (c i) := by
  simp only [AllNonnegative,nonnegative_iff]

theorem allNonnegative_primrec (n : ℕ) :
    PrimrecPred (AllNonnegative (n := n)) := by
  have hlist : Primrec (fun c : Fin n → Code => List.ofFn c) :=
    Primrec.list_ofFn (fun i => Primrec.fin_app.comp Primrec.id (Primrec.const i))
  have h := (PrimrecPred.forall_mem_list nonnegative_primrec).comp hlist
  exact h.of_eq (fun c => by simp [AllNonnegative])

/-- Replace any array with a negative coefficient by one fixed fallback array. -/
def nonnegativeBranch {n : ℕ} (fallback c : Fin n → Code) : Fin n → Code :=
  if AllNonnegative c then c else fallback

theorem branch_primrec {α : Type*} [Primcodable α] {n : ℕ}
    (fallback : Fin n → Code) {f : α → Fin n → Code} (hf : Primrec f) :
    Primrec (fun x => nonnegativeBranch fallback (f x)) :=
  Primrec.ite ((allNonnegative_primrec n).comp hf) hf (Primrec.const fallback)

def decode {n : ℕ} (c : Fin n → Code) : Fin n → ℚ := fun i => eval (c i)

theorem branch_nonnegative {n : ℕ} (fallback c : Fin n → Code)
    (hfall : ∀ i, 0 ≤ eval (fallback i)) :
    ∀ i, 0 ≤ decode (nonnegativeBranch fallback c) i := by
  by_cases h : AllNonnegative c
  · simpa only [nonnegativeBranch,ite_eq_left h,decode] using (allNonnegative_iff c).1 h
  · simpa only [nonnegativeBranch,ite_eq_right h,decode] using hfall

/-- Exact semantic preservation for a locus whose realizable arrays have
nonnegative coefficients. The fallback must actually be outside that locus. -/
theorem branch_preserves {n : ℕ} (R : (Fin n → ℚ) → Prop)
    (hR : ∀ a, R a → ∀ i, 0 ≤ a i)
    (fallback c : Fin n → Code) (hbad : ¬ R (decode fallback)) :
    R (decode (nonnegativeBranch fallback c)) ↔ R (decode c) := by
  by_cases h : AllNonnegative c
  · simp only [nonnegativeBranch,ite_eq_left h]
  · rw [nonnegativeBranch,ite_eq_right h]
    constructor
    · intro hfalse
      exact False.elim (hbad hfalse)
    · intro hc
      exact False.elim (h ((allNonnegative_iff c).2 (hR (decode c) hc)))

end MixedVolume.EffectiveSigns
