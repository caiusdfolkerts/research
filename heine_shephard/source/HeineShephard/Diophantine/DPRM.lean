module

public import HeineShephard.Diophantine.Equations
public import PaperLib.NumberTheory.Diophantine.DPRM

/-!
# Many-one completeness for integer solvability

DPRM produces one fixed polynomial with a parameter for a given r.e.
predicate. We prove separately that specializing that parameter gives
a primitive recursive map into the ordinary list of integer monomials.
-/

@[expose] public section

namespace HeineShephard.Hilbert
open Computability MvPolynomial

theorem primrec_compute : Primrec₂ compute := by
  have hprod : Primrec (fun p : List ℤ × List ℕ =>
      p.2.foldr (fun i b => p.1.getD i 0 * b) 1) := by
    exact Primrec.list_foldr (h := fun (x : List ℤ × List ℕ) (t : ℕ × ℤ) => x.1.getD t.1 0 * t.2)
      Primrec.snd (Primrec.const 1)
      (primrec_int_mul.comp ((Primrec.list_getD 0).comp
        (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  apply Primrec₂.mk
  apply Primrec.list_foldr
    (h := fun p : Equation × List ℤ => fun t : (ℤ × List ℕ) × ℤ =>
      t.1.1 * t.1.2.foldr (fun i b => p.2.getD i 0 * b) 1 + t.2)
    Primrec.fst (Primrec.const 0)
  exact (primrec_int_add.comp
    (primrec_int_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (hprod.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))))
    (Primrec.snd.comp Primrec.snd)).to₂

theorem solvable_re : REPred Solvable := by
  have h : PrimrecPred (fun p : (Equation × ℕ) × List ℤ => compute p.1.1 p.2 = 0) :=
    Primrec.eq.comp (primrec_compute.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)
  have hc : ComputablePred (fun p : Equation × ℕ =>
      ∃ w : List ℤ, Encodable.decode p.2 = some w ∧ compute p.1 w = 0) :=
    ComputablePred.exists_eq_some_and (Computable.decode.comp Computable.snd)
      h.computablePred
  apply (ComputablePred.rePred_exists (p := fun q n =>
    ∃ w : List ℤ, Encodable.decode n = some w ∧ compute q w = 0) hc).of_eq
  intro q
  rw [solvable_iff]
  exact ⟨fun ⟨_, w, _, hw⟩ => ⟨w, hw⟩,
    fun ⟨w, hw⟩ => ⟨Encodable.encode w, w, Encodable.encodek w, hw⟩⟩

theorem primrec_scale {f : ℕ → Equation} (hf : Primrec f) :
    Primrec fun n : ℕ => scale (n : ℤ) (f n) :=
  Primrec.list_map (g := fun (n : ℕ) (t : ℤ × List ℕ) => (t.1 * (n : ℤ), t.2)) hf
    (Primrec.pair (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_int_ofNat.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)).to₂

theorem primrec_times (i : ℕ) {f : ℕ → Equation} (hf : Primrec f) :
    Primrec fun n => times i (f n) :=
  Primrec.list_map (g := fun (_ : ℕ) (t : ℤ × List ℕ) => (t.1, i :: t.2)) hf
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.const i) (Primrec.snd.comp Primrec.snd))).to₂

theorem specialize {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    ∃ f : ℕ → Equation, Primrec f ∧ ∀ (e : ℕ) (x : ℕ → ℤ),
      eval x (polynomial (f e)) =
        eval (Sum.elim (fun _ => (e : ℤ)) (fun i : Fin m => x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨fun _ => [(c, [])], Primrec.const _, fun _ _ => by simp [polynomial_const]⟩
  | add P Q hp hq =>
    obtain ⟨f, hf, ef⟩ := hp
    obtain ⟨g, hg, eg⟩ := hq
    exact ⟨fun n => f n ++ g n, Primrec.list_append.comp hf hg,
      fun e x => by rw [polynomial_add, map_add, map_add, ef, eg]⟩
  | mul_X P i hp =>
    obtain ⟨f, hf, ef⟩ := hp
    cases i with
    | inl i =>
      exact ⟨fun n => scale n (f n), primrec_scale hf,
        fun e x => by simp only [polynomial_scale, map_mul, ef, eval_C, eval_X, Sum.elim_inl]⟩
    | inr i =>
      exact ⟨fun n => times i (f n), primrec_times _ hf,
        fun e x => by simp only [polynomial_times, map_mul, ef, eval_X, Sum.elim_inr]⟩

theorem solvable_hard {p : ℕ → Prop} (hp : REPred p) : p ≤₀ Solvable := by
  let T : Set (Fin 1 → ℤ) := {v | p (v 0).natAbs}
  have ht : REPred (· ∈ T) :=
    REPred.of_manyOneReducible ⟨fun v => (v 0).natAbs,
      (primrec_int_natAbs.comp (Primrec.fin_app.comp Primrec.id (Primrec.const 0))).to_comp,
      fun _ => Iff.rfl⟩ hp
  obtain ⟨m, P, hP⟩ := isIntDiophantine_iff.mp (rePred_iff_isIntDiophantine.mp ht)
  obtain ⟨f, hf, ef⟩ := specialize P
  refine ⟨f, hf.to_comp, fun e => ?_⟩
  have he : p e ↔ ∃ y : Fin m → ℤ, eval (Sum.elim (fun _ => (e : ℤ)) y) P = 0 := by
    simpa [T] using hP (fun _ => (e : ℤ))
  rw [he, Solvable]
  constructor
  · rintro ⟨w, hw⟩
    let x := fun i => if h : i < m then w ⟨i,h⟩ else 0
    refine ⟨x, ?_⟩
    rw [ef, show (fun i : Fin m => x i) = w by ext i; simp [x]]
    exact hw
  · rintro ⟨x, hx⟩
    rw [ef] at hx
    exact ⟨_, hx⟩

end HeineShephard.Hilbert
