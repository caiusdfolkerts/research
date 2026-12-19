/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import matrix_mortality.undecidability.problems

/-! Computability-theoretic endpoints for the geometric reductions.

The source is Mathlib's universal evaluator at input zero. The completeness
claim ranges over all recursively enumerable predicates on any primitive-coded
type. No external automata undecidability theorem is assumed.
-/

@[expose] public section
set_option autoImplicit false

namespace MixedVolume.Completeness

open MatrixMortality.Undecidability Encodable

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Every semidecidable predicate many-one reduces to halting at input zero. -/
theorem re_reduces_halting {p : α → Prop} (hp : REPred p) : p ≤₀ CodeHalts := by
  have h : Partrec₂ (fun a : α => fun _ : ℕ =>
      Part.assert (p a) (fun _ => Part.some ())) :=
    ((show Partrec _ from hp).comp Computable.fst).to₂
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h
  refine ⟨fun a => Nat.Partrec.Code.curry c (encode a),
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode).to_comp,?_⟩
  intro a
  change p a ↔ (Nat.Partrec.Code.eval (Nat.Partrec.Code.curry c (encode a)) 0).Dom
  rw [Nat.Partrec.Code.eval_curry,hc]
  simp [Part.assert]

/-- Taking complements preserves the same computable reduction map. -/
theorem complement_reduction {p : α → Prop} {q : β → Prop} (h : p ≤₀ q) :
    (fun a => ¬p a) ≤₀ (fun b => ¬q b) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun a => not_congr (he a)⟩

/-- Co-recursive enumerability and hardness under computable many-one reductions. -/
def CoREComplete (q : β → Prop) : Prop :=
  REPred (fun b => ¬q b) ∧
    ∀ (p : ℕ → Prop), REPred (fun n => ¬p n) → p ≤₀ q

theorem complete_of_nonhalting_reduction {q : β → Prop}
    (upper : REPred (fun b => ¬q b))
    (hard : (fun c => ¬CodeHalts c) ≤₀ q) : CoREComplete q := by
  refine ⟨upper,?_⟩
  intro p hp
  have h := complement_reduction (re_reduces_halting hp)
  have h' : p ≤₀ (fun c => ¬CodeHalts c) := by
    simpa only [not_not] using h
  exact h'.trans hard

/-- Every co-r.e.-hard target in this development is undecidable. -/
theorem not_computable_of_nonhalting_reduction {q : β → Prop}
    (hard : (fun c => ¬CodeHalts c) ≤₀ q) : ¬ComputablePred q := by
  intro hq
  have h := ComputablePred.computable_of_manyOneReducible hard hq
  exact codeHalts_not_computable (h.not.of_eq (fun _ => not_not))

/-- A co-r.e.-hard target cannot itself be recursively enumerable. -/
theorem not_re_of_nonhalting_reduction {q : β → Prop}
    (hard : (fun c => ¬CodeHalts c) ≤₀ q) : ¬REPred q := by
  intro hq
  obtain ⟨f,hf,he⟩ := hard
  have h : REPred (fun c => q (f c)) := (show Partrec _ from hq).comp hf
  exact ComputablePred.halting_problem_not_re 0 (h.of_eq (fun c => (he c).symm))

/-- Undecidability on a promise domain also excludes partial algorithms that
may diverge outside that domain. Every emitted hard instance meets the promise. -/
theorem no_partial_decider_on_promise {q promise : β → Prop}
    (emit : Nat.Partrec.Code → β) (effective : Computable emit)
    (promised : ∀ c, promise (emit c))
    (correct : ∀ c, q (emit c) ↔ ¬ CodeHalts c) :
    ¬ ∃ decision : β →. Bool, Partrec decision ∧
      ∀ b, promise b → ∃ answer : Bool,
        answer ∈ decision b ∧ (answer = true ↔ q b) := by
  classical
  rintro ⟨decision,hd,answers⟩
  choose answer member accurate using (fun c => answers (emit c) (promised c))
  have ha : Computable answer := (hd.comp effective).of_eq_tot member
  have hnon : ComputablePred (fun c => ¬ CodeHalts c) := by
    apply ComputablePred.computable_iff.mpr
    refine ⟨answer,ha,?_⟩
    funext c
    exact propext ((accurate c).trans (correct c)).symm
  exact codeHalts_not_computable (hnon.not.of_eq (fun _ => not_not))

/-- Exact finite certificate search yields a recursively enumerable language. -/
theorem certificate_re {q : β → Prop} (verify : β × ℕ → Prop)
    (effective : ComputablePred verify)
    (correct : ∀ b, q b ↔ ∃ n, verify (b,n)) : REPred q := by
  classical
  have hr : Partrec (fun b => Nat.rfind (fun n => Part.some (decide (verify (b,n))))) :=
    Partrec.rfind effective.decide.partrec
  apply hr.dom_re.of_eq
  intro b
  rw [correct b]
  refine Nat.rfind_dom.trans ?_
  simp

/-- A sound and complete effective finite-certificate verifier is impossible. -/
theorem no_finite_certificates {q : β → Prop}
    (hard : (fun c => ¬CodeHalts c) ≤₀ q) :
    ¬ ∃ verify : β × ℕ → Prop, ComputablePred verify ∧
      ∀ b, q b ↔ ∃ n, verify (b,n) := by
  rintro ⟨verify,effective,correct⟩
  exact not_re_of_nonhalting_reduction hard (certificate_re verify effective correct)

end MixedVolume.Completeness

end
