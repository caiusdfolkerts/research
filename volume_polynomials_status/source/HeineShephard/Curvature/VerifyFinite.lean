module

public import HeineShephard.Curvature.Verify
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Finite systems and variable relabelling for the checker

Labelling the variables by distinct natural numbers preserves and
reflects certificates. On the reverse implication every extra symbol
in a witness can be sent to zero. A single semidecision procedure
works on the resulting sparse generator and target lists.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MixedVolume.Represented MvPolynomial Certificates

abbrev Input := List Poly × Poly

theorem verifier_primitive :
    PrimitivePred (fun x : Input × Witness => verify x.1.1 x.1.2 x.2 = true) := by
  simp only [verify_iff]
  fun_prop

theorem accepted_re :
    REPred (fun c : Code Input => ∃ w, verify (decode c).1 (decode c).2 w = true) :=
  effective_exists_re verifier_primitive.effective

noncomputable section

variable {ι τ J : Type} [Fintype J] {g : J → MvPolynomial ι ℚ} {p : MvPolynomial ι ℚ}

omit [Fintype J] in
theorem sumSq_map (f : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial τ ℚ) (h : IsSumSq p) :
    IsSumSq (f p) := by
  induction h with
  | zero => rw [map_zero]; exact IsSumSq.zero
  | sq_add a _ ih => rw [map_add, map_mul]; exact IsSumSq.sq_add _ ih

theorem certified_map (f : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial τ ℚ)
    (h : Certified g p) : Certified (fun j => f (g j)) (f p) := by
  obtain ⟨δ, hδ, σ₀, σ, h₀, hσ, he⟩ := h
  refine ⟨δ, hδ, f σ₀, fun i => f (σ i), sumSq_map f h₀, fun i => sumSq_map f (hσ i), ?_⟩
  simpa only [map_add, map_sub, map_sum, map_mul, algHom_C, MvPolynomial.algebraMap_eq] using congrArg f he

theorem certified_rename_iff {e : ι → τ} (he : Function.Injective e) :
    Certified (fun j => rename e (g j)) (rename e p) ↔ Certified g p := by
  refine ⟨fun h => ?_, certified_map (rename e)⟩
  let r := Function.extend e (X : ι → MvPolynomial ι ℚ) (fun _ => 0)
  have hr : r ∘ e = X := by
    funext i
    exact he.extend_apply (X : ι → MvPolynomial ι ℚ) (fun _ => 0) i
  simpa only [bind₁_rename, hr, bind₁_X_left, AlgHom.id_apply] using certified_map (bind₁ r) h

theorem certified_reindex_iff {I : Type} [Fintype I] (e : I ≃ J) :
    Certified (fun i => g (e i)) p ↔ Certified g p := by
  constructor
  · rintro ⟨δ, hδ, a, b, ha, hb, he⟩
    refine ⟨δ, hδ, a, fun j => b (e.symm j), ha, fun _ => hb _, ?_⟩
    rw [he, ← Equiv.sum_comp e (fun j => b (e.symm j) * g j)]
    simp only [Equiv.symm_apply_apply]
  · rintro ⟨δ, hδ, a, b, ha, hb, he⟩
    refine ⟨δ, hδ, a, fun i => b (e i), ha, fun _ => hb _, ?_⟩
    rw [he, Equiv.sum_comp e (fun j => b j * g j)]

def writePowers (m : ℕ →₀ ℕ) : Word :=
  m.support.toList.flatMap fun i => List.replicate (m i) i

theorem powers_writePowers (m : ℕ →₀ ℕ) : powers (writePowers m) = m := by
  have hr (i k : ℕ) : powers (List.replicate k i) = Finsupp.single i k := by
    induction k with
    | zero => simp [powers]
    | succ k ih =>
      rw [List.replicate_succ, show powers (i :: List.replicate k i) =
        Finsupp.single i 1 + powers (List.replicate k i) by simp [powers], ih,
        ← Finsupp.single_add, add_comm]
  have hl (l : List ℕ) : powers (l.flatMap fun i => List.replicate (m i) i) =
      (l.map fun i => Finsupp.single i (m i)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have ha (v w : Word) : powers (v ++ w) = powers v + powers w := by simp [powers]
      rw [List.flatMap_cons, ha, hr, ih, List.map_cons, List.sum_cons]
  rw [writePowers, hl, ← List.sum_toFinset _ m.support.nodup_toList, Finset.toList_toFinset]
  exact Finsupp.sum_single m

/-- A serialization. Any ordering of the finite supports is valid. -/
def write (p : MvPolynomial ℕ ℚ) : Poly :=
  p.support.toList.map fun m => (p.coeff m, writePowers m)

@[simp] theorem denote_write (p : MvPolynomial ℕ ℚ) : denote (write p) = p := by
  rw [write, denote, List.map_map]
  simp only [Function.comp_def, term, powers_writePowers]
  rw [← List.sum_toFinset _ p.support.nodup_toList, Finset.toList_toFinset,
    support_sum_monomial_coeff]

theorem system_iff {m : ℕ} (e : Fin m ≃ J) {f : ι → ℕ} (hf : Function.Injective f)
    {G : Fin m → Poly} {P : Poly} (hG : ∀ i, denote (G i) = rename f (g (e i)))
    (hP : denote P = rename f p) :
    (∃ w, verify (List.ofFn G) P w = true) ↔ Certified g p := by
  simp only [verify_iff, exists_accept_iff, hG, hP]
  exact (certified_rename_iff hf).trans (certified_reindex_iff e)

theorem write_iff {m : ℕ} (e : Fin m ≃ J) {f : ι → ℕ} (hf : Function.Injective f)
    (g : J → MvPolynomial ι ℚ) (p : MvPolynomial ι ℚ) :
    (∃ w, verify (List.ofFn fun i => write (rename f (g (e i)))) (write (rename f p)) w =
        true) ↔ Certified g p :=
  system_iff e hf (fun _ => denote_write _) (denote_write _)

variable [Fintype ι]

def number (ι : Type) [Fintype ι] (i : ι) : ℕ := (Fintype.equivFin ι i).val

theorem number_injective (ι : Type) [Fintype ι] : Function.Injective (number ι) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

def package (g : J → MvPolynomial ι ℚ) (p : MvPolynomial ι ℚ) : Input :=
  (List.ofFn fun i => write (rename (number ι) (g ((Fintype.equivFin J).symm i))),
    write (rename (number ι) p))

theorem package_iff (g : J → MvPolynomial ι ℚ) (p : MvPolynomial ι ℚ) :
    (∃ w, verify (package g p).1 (package g p).2 w = true) ↔ Certified g p :=
  write_iff (Fintype.equivFin J).symm (number_injective ι) g p

end

end HeineShephard.Curvature.Checker
