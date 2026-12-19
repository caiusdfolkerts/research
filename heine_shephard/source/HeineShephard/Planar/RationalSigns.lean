module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-! # Sign tests over the rationals

A set is semialgebraic over ℚ when it is given by a Boolean condition on
the signs of finitely many rational-coefficient polynomials, evaluated at
**real** arguments. We keep this distinction even during projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MvPolynomial TauCeti
namespace HeineShephard.Planar

variable {σ τ α β ι : Type}

def IsSemialgebraicOverQ (s : Set (σ → ℝ)) : Prop :=
  ∃ F : Finset (MvPolynomial σ ℚ), ∃ Φ : (F → SignType) → Prop,
    s = {x | Φ fun p => SignType.sign (eval₂Hom (algebraMap ℚ ℝ) x p.val)}

namespace RationalSigns

abbrev ev (x : σ → ℝ) := eval₂Hom (algebraMap ℚ ℝ) x

def Agree (F : Finset (MvPolynomial σ ℚ)) (x y : σ → ℝ) : Prop :=
  ∀ p ∈ F, SignType.sign (ev x p) = SignType.sign (ev y p)

/-- A statistic determined by finitely many polynomial signs. -/
def Controlled (f : (σ → ℝ) → α) : Prop :=
  ∃ F : Finset (MvPolynomial σ ℚ), ∀ x y, Agree F x y → f x = f y

variable {x y : σ → ℝ} {f : (σ → ℝ) → α} {g : (σ → ℝ) → β}

theorem Agree.mono {F G : Finset (MvPolynomial σ ℚ)} (h : Agree G x y) (hs : F ⊆ G) :
    Agree F x y := fun p hp => h p (hs hp)

theorem Controlled.const (a : α) : Controlled (fun _ : σ → ℝ => a) :=
  ⟨∅, fun _ _ _ => rfl⟩

theorem Controlled.map (h : Controlled f) {u : (σ → ℝ) → β}
    (hu : ∀ x y, f x = f y → u x = u y) : Controlled u := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun x y ha => hu x y (hF x y ha)⟩

theorem Controlled.join (hf : Controlled f) (hg : Controlled g)
    {γ : Type} {u : (σ → ℝ) → γ}
    (hu : ∀ x y, f x = f y → g x = g y → u x = u y) : Controlled u := by
  classical
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨F ∪ G, fun x y ha => hu x y (hF _ _ (ha.mono Finset.subset_union_left))
    (hG _ _ (ha.mono Finset.subset_union_right))⟩

theorem Controlled.pair (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun x => (f x, g x)) := hf.join hg fun _ _ h k => Prod.ext h k

theorem Controlled.finite [Finite ι] {u : (σ → ℝ) → ι → α}
    (hu : ∀ i, Controlled (fun x => u x i)) : Controlled u := by
  classical
  let := Fintype.ofFinite ι
  choose F hF using hu
  refine ⟨Finset.univ.biUnion F, fun x y ha => funext fun i => hF i x y (ha.mono ?_)⟩
  exact fun p hp => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩

theorem Controlled.reindex (hf : Controlled f) (j : σ → τ) :
    Controlled (fun z : τ → ℝ => f (z ∘ j)) := by
  classical
  obtain ⟨F, hF⟩ := hf
  refine ⟨F.image (rename j), fun x y ha => hF _ _ ?_⟩
  intro p hp
  simpa only [ev, eval₂Hom_rename] using ha _ (Finset.mem_image_of_mem (rename j) hp)

theorem agree_iff (F : Finset (MvPolynomial σ ℚ)) :
    Agree F x y ↔ (fun p : F => SignType.sign (ev x p.val)) =
      (fun p : F => SignType.sign (ev y p.val)) :=
  ⟨fun h => funext fun p => h _ p.property, fun h p hp => congrFun h ⟨p, hp⟩⟩

theorem controlled_iff {s : Set (σ → ℝ)} :
    Controlled (fun x => x ∈ s) ↔ IsSemialgebraicOverQ s := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F, fun v => ∃ x ∈ s, (fun p : F => SignType.sign (ev x p.val)) = v, ?_⟩
    ext x
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ =>
      (hF y x ((agree_iff _).mpr he)).mp hy⟩
  · rintro ⟨F, Φ, rfl⟩
    exact ⟨F, fun x y ha => congrArg Φ ((agree_iff F).mp ha)⟩

theorem semialgebraic {s : Set (σ → ℝ)} (h : IsSemialgebraicOverQ s) :
    IsSemialgebraic s := by
  obtain ⟨F, Φ, rfl⟩ := h
  simpa only [eval_map, coe_eval₂Hom] using
    isSemialgebraic_setOf_sign_eval (fun p : F => MvPolynomial.map (algebraMap ℚ ℝ) p.val) Φ

theorem Controlled.sign (p : MvPolynomial σ ℚ) :
    Controlled (fun x => SignType.sign (ev x p)) := by
  classical
  exact ⟨{p}, fun x y ha => ha p (Finset.mem_singleton_self _)⟩

theorem Controlled.zero (p : MvPolynomial σ ℚ) :
    Controlled (fun x => ev x p = 0) := by
  apply (Controlled.sign p).map
  intro x y h
  rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]

theorem Controlled.nonneg (p : MvPolynomial σ ℚ) :
    Controlled (fun x => 0 ≤ ev x p) := by
  apply (Controlled.sign p).map
  intro x y h
  rw [← not_lt, ← not_lt, ← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, h]

end RationalSigns
end HeineShephard.Planar
