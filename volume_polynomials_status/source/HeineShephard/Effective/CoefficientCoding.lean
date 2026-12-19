/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import VolumePolynomials.VolumePolynomialExistence
public import mixed_volume.computability.rational_primrec
public import HeineShephard.Effective.EffectiveSigns

/-!
# Exact rational inputs

A coefficient array is encoded by a fixed finite vector of triples of natural
numbers. A triple `(a,b,c)` denotes `(a-b)/(c+1)`. Every rational coefficient
array has such a code, and membership depends only on the decoded array.
This is the input representation for the computability statements.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace MixedVolume.CoefficientCoding

open VolumePolynomials RationalCode

/-- The array contains every ordinary monomial of total degree `d`. -/
def coordinateCount (n d : ℕ) : ℕ := Fintype.card (MultiIndex n d)

def coordinateEquiv (n d : ℕ) : MultiIndex n d ≃ Fin (coordinateCount n d) :=
  Fintype.equivFin _

abbrev ArrayCode (n d : ℕ) := Fin (coordinateCount n d) → RationalCode.Code
abbrev RationalArray (n d : ℕ) := MultiIndex n d → ℚ

def rationalDecode {n d : ℕ} (c : ArrayCode n d) : RationalArray n d :=
  fun a => RationalCode.eval (c (coordinateEquiv n d a))

def realDecode {n d : ℕ} (c : ArrayCode n d) : Coefficients n d :=
  fun a => (rationalDecode c a : ℝ)

def Realizable {n d : ℕ} (c : ArrayCode n d) : Prop :=
  realDecode c ∈ VolumeLocus n d

def Nonnegative {n d : ℕ} (c : ArrayCode n d) : Prop :=
  EffectiveSigns.AllNonnegative c

instance {n d : ℕ} : DecidablePred (Nonnegative (n := n) (d := d)) :=
  fun c => inferInstanceAs (Decidable (EffectiveSigns.AllNonnegative c))

theorem nonnegative_primrec (n d : ℕ) :
    PrimrecPred (Nonnegative (n := n) (d := d)) :=
  EffectiveSigns.allNonnegative_primrec (coordinateCount n d)

/-- The restricted decision problem genuinely has only nonnegative inputs. -/
abbrev NonnegativeArray (n d : ℕ) := {c : ArrayCode n d // Nonnegative c}

instance (n d : ℕ) : Primcodable (NonnegativeArray n d) :=
  Primcodable.subtype (nonnegative_primrec n d)

theorem nonnegative_val_primrec (n d : ℕ) :
    Primrec (Subtype.val : NonnegativeArray n d → ArrayCode n d) :=
  Primrec.subtype_val (hp := nonnegative_primrec n d)

/-- There is no restriction on the rational arrays represented by the input. -/
theorem rationalDecode_surjective (n d : ℕ) :
    Function.Surjective (rationalDecode (n := n) (d := d)) := by
  intro a
  choose c hc using (fun i => RationalCode.eval_surjective (a i))
  refine ⟨fun i => c ((coordinateEquiv n d).symm i),?_⟩
  funext i
  simpa only [rationalDecode,Equiv.symm_apply_apply] using hc i

theorem nonnegative_iff {n d : ℕ} (c : ArrayCode n d) :
    Nonnegative c ↔ ∀ a, 0 ≤ rationalDecode c a := by
  rw [Nonnegative,EffectiveSigns.allNonnegative_iff]
  constructor
  · intro h a; exact h _
  · intro h i
    simpa only [rationalDecode,Equiv.apply_symm_apply] using h ((coordinateEquiv n d).symm i)

/-- The restricted input type represents every coefficientwise nonnegative
rational array, without a bound on entries or denominators. -/
theorem nonnegative_input_coverage {n d : ℕ} (a : RationalArray n d)
    (ha : ∀ i, 0 ≤ a i) :
    ∃ c : NonnegativeArray n d, rationalDecode c.val = a := by
  obtain ⟨c,hc⟩ := rationalDecode_surjective n d a
  refine ⟨⟨c,(nonnegative_iff c).mpr ?_⟩,hc⟩
  simpa only [hc] using ha

theorem realizable_nonnegative {n d : ℕ} {c : ArrayCode n d}
    (hc : Realizable c) : Nonnegative c := by
  rw [nonnegative_iff]
  intro a
  have h := volumeLocus_coefficients_nonnegative hc a
  change (0 : ℝ) ≤ (rationalDecode c a : ℝ) at h
  exact_mod_cast h

theorem membership_ext {n d : ℕ} {c e : ArrayCode n d}
    (h : rationalDecode c = rationalDecode e) : Realizable c ↔ Realizable e := by
  have hh : realDecode c = realDecode e := by ext i; simp [realDecode,h]
  simp only [Realizable,hh]

/-- Pointwise effective rational values assemble into one program emitting the
entire ordinary coefficient array, with its full decoding theorem. -/
theorem output_program {α : Type*} [Primcodable α] {n d : ℕ}
    {f : α → RationalArray n d}
    (hf : ∀ i, RationalPrimrec (fun x => f x i)) :
    ∃ emit : α → ArrayCode n d, Primrec emit ∧ ∀ x, rationalDecode (emit x) = f x := by
  obtain ⟨emit,he,hd⟩ := RationalPrimrec.finite_output
    (fun i : Fin (coordinateCount n d) => hf ((coordinateEquiv n d).symm i))
  refine ⟨emit,he,?_⟩
  intro x
  funext i
  simpa only [rationalDecode,Equiv.symm_apply_apply] using hd x (coordinateEquiv n d i)

end MixedVolume.CoefficientCoding

end
