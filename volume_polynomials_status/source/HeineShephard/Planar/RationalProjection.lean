module

public import HeineShephard.Planar.RationalCAD

/-! # Tarski–Seidenberg over ℚ on arbitrary finite coordinate sets -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MvPolynomial
namespace HeineShephard.Planar
namespace RationalSigns

variable {σ τ : Type} [Finite σ]

theorem Controlled.projectOne {P : (σ → ℝ) → ℝ → Prop}
    (h : Controlled (fun z : Option σ → ℝ => P (z ∘ some) (z none))) :
    Controlled (fun x => ∃ t, P x t) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let j : Option σ → Fin (n+1) := fun a => a.elim 0 fun i => (e i).succ
  let S := {z : Fin (n+1) → ℝ | P (fun i => z (e i).succ) (z 0)}
  have hS : Controlled (fun z => z ∈ S) := h.reindex j
  convert hS.tail.reindex e.symm using 1
  funext x
  apply propext
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Fin.cons t (x ∘ e.symm), ?_, by simp⟩
    simpa [S] using ht
  · rintro ⟨z, hz, he⟩
    have eqn : (fun i => z (e i).succ) = x := by
      funext i
      simpa [Fin.tail_def] using congrFun he (e i)
    exact ⟨z 0, eqn ▸ (show P (fun i => z (e i).succ) (z 0) from hz)⟩

theorem Controlled.project [Finite τ] {P : (σ → ℝ) → (τ → ℝ) → Prop}
    (h : Controlled (fun z : σ ⊕ τ → ℝ => P (z ∘ Sum.inl) (z ∘ Sum.inr))) :
    Controlled (fun x => ∃ t, P x t) := by
  revert P
  refine Finite.induction_empty_option
    (P := fun τ => ∀ {P : (σ → ℝ) → (τ → ℝ) → Prop},
      Controlled (fun z : σ ⊕ τ → ℝ => P (z ∘ Sum.inl) (z ∘ Sum.inr)) →
      Controlled (fun x => ∃ t, P x t))
    (fun {α β} e ih {P} h => ?_) (fun {P} h => ?_) (fun {α} _ ih {P} h => ?_) τ
  · have he := ih (P := fun x y => P x (y ∘ e.symm))
      (h.reindex (Sum.map id e.symm))
    convert he using 1
    funext x
    exact propext ⟨fun ⟨y, hy⟩ => ⟨y ∘ e, by simpa [Function.comp_def] using hy⟩,
      fun ⟨y, hy⟩ => ⟨_, hy⟩⟩
  · have hp : Controlled (fun x => P x PEmpty.elim) := by
      convert h.reindex (Sum.elim id PEmpty.elim) using 1
      funext x
      exact congrArg (P x) (Subsingleton.elim _ _)
    convert hp using 1
    funext x
    exact propext ⟨fun ⟨y, hy⟩ => (Subsingleton.elim y PEmpty.elim) ▸ hy, fun hy => ⟨_, hy⟩⟩
  · let j : σ ⊕ Option α → Option (σ ⊕ α) :=
      Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
    let Q (x : σ → ℝ) (y : α → ℝ) (t : ℝ) := P x (fun i => i.elim t y)
    have he : Controlled (fun z : σ ⊕ α → ℝ => ∃ t, Q (z ∘ Sum.inl) (z ∘ Sum.inr) t) := by
      apply Controlled.projectOne
      convert h.reindex j using 1
      funext z
      apply congrArg (P _)
      funext i
      cases i <;> rfl
    convert ih (P := fun x y => ∃ t, Q x y t) he using 1
    funext x
    apply propext
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ some, y none, ?_⟩
      convert hy using 1
      funext i
      cases i <;> rfl
    · rintro ⟨y, t, ht⟩
      exact ⟨_, ht⟩

end RationalSigns

/-- Projection with rational coefficients, variables ranging over ℝ. -/
theorem IsSemialgebraicOverQ.image_comp_inl {σ τ : Type} [Finite σ] [Finite τ]
    {s : Set (σ ⊕ τ → ℝ)} (h : IsSemialgebraicOverQ s) :
    IsSemialgebraicOverQ ((fun z : σ ⊕ τ → ℝ => z ∘ Sum.inl) '' s) := by
  apply RationalSigns.controlled_iff.mp
  have hp := RationalSigns.controlled_iff.mpr h
  let P (x : σ → ℝ) (y : τ → ℝ) := Sum.elim x y ∈ s
  have hc : RationalSigns.Controlled (fun z : σ ⊕ τ → ℝ => P (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
    convert hp using 1
    funext z
    exact congrArg (· ∈ s) (funext fun i => by cases i <;> rfl)
  convert RationalSigns.Controlled.project hc using 1
  funext x
  apply propext
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    convert hz using 1
    funext i
    cases i <;> rfl
  · rintro ⟨y, hy⟩
    exact ⟨Sum.elim x y, hy, rfl⟩

end HeineShephard.Planar
