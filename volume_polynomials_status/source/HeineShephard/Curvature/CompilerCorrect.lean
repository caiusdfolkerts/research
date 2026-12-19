module

public import HeineShephard.Curvature.CompilerSystem
public import HeineShephard.Curvature.VerifyCurvature

/-!
# Correctness of uniform certificate generation

Any repeated list entries, for instance reordered principal minors,
can be combined by adding their sum-of-squares multipliers. This identifies
the executable lists with the exact quadratic modules, not only with
their real solution sets.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open Certificates MvPolynomial MixedVolume.Represented VolumePolynomials

variable {ι I J : Type} [Fintype I] [Fintype J]

theorem certified_mono {g : I → MvPolynomial ι ℚ} {h : J → MvPolynomial ι ℚ}
    {p : MvPolynomial ι ℚ} (hc : Certified g p)
    (hgh : ∀ i, ∃ j, h j = g i) : Certified h p := by
  classical
  obtain ⟨δ, hδ, a, b, ha, hb, he⟩ := hc
  choose f hf using hgh
  refine ⟨δ, hδ, a, fun j => ∑ i, if f i = j then b i else 0, ha, ?_, ?_⟩
  · intro j
    exact IsSumSq.sum fun i _ => by split; exact hb i; exact IsSumSq.zero
  · rw [he]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := J))]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, hf]

theorem verify_range_iff {g : J → MvPolynomial ι ℚ} {p : MvPolynomial ι ℚ}
    {l : List Poly} {P : Poly} {f : ι → ℕ} (hf : Function.Injective f)
    (hl : ∀ q, Has l q ↔ ∃ j, rename f (g j) = q) (hp : denote P = rename f p) :
    (∃ w, verify l P w = true) ↔ Certified g p := by
  have he : (∃ w, verify l P w = true) ↔ Certified (fun i => denote (l.get i)) (denote P) := by
    simpa only [verify_iff, List.ofFn_get] using exists_accept_iff l.get P
  rw [he, hp, ← certified_rename_iff hf]
  constructor
  · exact fun h => certified_mono h fun i => (hl _).mp ⟨_, List.get_mem l i, rfl⟩
  · exact fun h => certified_mono h fun j =>
      List.exists_mem_iff_get.mp ((hl _).mpr ⟨j,rfl⟩)

variable {n d : ℕ}

def linearGenerators (n : ℕ) : List Poly :=
  minus (const (((Data.indices n 1).map fun _ => (1 : ℚ)).sum + 1)) (squaresCoeff 1 n) ::
    simplex 1 n

theorem has_linearGenerators (n : ℕ) (q : Ring) :
    Has (linearGenerators n) q ↔
      ∃ j, rename cLabel (linearSystem n j) = q := by
  simp only [linearGenerators, simplex, has_cons, has_indices, denote_minus, denote_const,
    denote_squaresCoeff, denote_sumCoeff, map_one, denote_atom, Data.sum_indices,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hx (a : MultiIndex n 1) : rename cLabel (X a : MvPolynomial (MultiIndex n 1) ℚ) =
      coeffVar a := rename_X _ _
  have hb : rename cLabel (linearSystem n none) =
      C ((Fintype.card (MultiIndex n 1) : ℚ) + 1) -
        ∑ a : MultiIndex n 1, coeffVar a ^ 2 := by
    simp only [linearSystem, map_sub, rename_C, Nat.cast_add, Nat.cast_one, map_sum,
      map_pow, hx]
  have hl : rename cLabel (linearSystem n (some (.inr true))) =
      (∑ a : MultiIndex n 1, coeffVar a) - 1 := by
    simp only [linearSystem, map_sub, map_sum, map_one, hx]
  have hu : rename cLabel (linearSystem n (some (.inr false))) =
      1 - ∑ a : MultiIndex n 1, coeffVar a := by
    simp only [linearSystem, map_sub, map_sum, map_one, hx]
  constructor
  · rintro (h | h | h | ⟨a,h⟩)
    · exact ⟨none, hb.trans h⟩
    · exact ⟨some (.inr true), hl.trans h⟩
    · exact ⟨some (.inr false), hu.trans h⟩
    · exact ⟨some (.inl a), (hx a).trans h⟩
  · rintro ⟨_ | (a | (_ | _)), rfl⟩
    · exact Or.inl hb.symm
    · exact Or.inr (Or.inr (Or.inr ⟨a, (hx a).symm⟩))
    · exact Or.inr (Or.inr (Or.inl hu.symm))
    · exact Or.inr (Or.inl hl.symm)

def compile (n d s : ℕ) : List Poly :=
  if d = 1 then linearGenerators n else generators d n s

@[fun_prop] theorem effective_linearGenerators {α : Type} [Representation α]
    {n : α → ℕ} (hn : Effective n) :
    Effective (fun x => linearGenerators (n x)) := by unfold linearGenerators; fun_prop

@[fun_prop] theorem effective_compile {α : Type} [Representation α]
    {n d s : α → ℕ} (hn : Effective n) (hd : Effective d) (hs : Effective s) :
    Effective (fun x => compile (n x) (d x) (s x)) := by
  have h : Primitive (fun y : ℕ × List Poly × List Poly =>
      if y.1 = 1 then y.2.1 else y.2.2) := by fun_prop
  exact h.effective.comp (hd.pair ((effective_linearGenerators hn).pair
    (effective_generators hd hn hs)))

/-- A single total computable generator program, with all three arguments variable. -/
theorem compile_computable :
    ∃ program : ℕ × ℕ × ℕ → Code (List Poly), Computable program ∧
      ∀ x, decode (program x) = compile x.1 x.2.1 x.2.2 := by
  have h : Effective (fun x : ℕ × ℕ × ℕ => compile x.1 x.2.1 x.2.2) := by fun_prop
  exact h

theorem compiled_certificate_iff (hd : 0 < d)
    {p : MvPolynomial (MultiIndex n d) ℚ} {P : Poly} (hp : denote P = rename cLabel p) :
    (∃ s w, verify (compile n d s) P w = true) ↔ CurvatureCertificate p := by
  match d with
  | 0 => omega
  | 1 =>
    simp only [compile, ite_true, exists_const, CurvatureCertificate]
    exact verify_range_iff cLabel_injective (has_linearGenerators n) hp
  | k + 2 =>
    have hz : k + 2 ≠ 1 := by omega
    rw [any_valid_basis (Data.tables_valid (by omega : 2 ≤ k + 2))]
    apply exists_congr
    intro s
    rw [compile, ite_eq_right hz]
    refine verify_range_iff (label_injective _ _ _) (has_generators _ _ _) ?_
    rw [hp, rename_rename]
    rfl

end HeineShephard.Curvature.Checker
