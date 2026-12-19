module

public import HeineShephard.Certificates.Putinar
public import HeineShephard.Curvature.Completion
public import HeineShephard.Foundations.Elementary
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# From a rational identity to a curvature certificate

The coefficient variables in a finite level are the left summand of its
variable type. Thus the polynomial being certified must be renamed into
the larger ring. The identity is in that whole polynomial ring, including
the moment variables. The one-dimensional case has no moments.
-/

@[expose] public section

noncomputable section

namespace HeineShephard

open VolumePolynomials MvPolynomial Curvature Certificates

variable {n d : ℕ}

/-- The normalized locus C of the paper. -/
def Normalized (n d : ℕ) : Set (Coefficients n d) :=
  {c | c ∈ VolumeLocus n d ∧ ∑ i, c i = 1}

theorem mem_normalized {c : Coefficients n d} :
    c ∈ Normalized n d ↔ InSimplex c ∧ c ∈ VolumeLocus n d := by
  constructor
  · rintro ⟨⟨K, h⟩, hs⟩
    exact ⟨⟨h.coefficients_nonnegative, hs⟩, K, h⟩
  · exact fun h => ⟨h.2, h.1.2⟩

namespace Curvature.Tables

variable (B : Tables d)

/-- A witness of (4.9) at some finite level for the given moment tables. -/
def HasCertificate (p : MvPolynomial (MultiIndex n d) ℚ) : Prop :=
  ∃ s, Certified (B.system n s) (rename Sum.inl p)

theorem system_hasBall (n s : ℕ) : HasBall (B.system n s) :=
  ⟨none, B.cap n s, rfl⟩

theorem certificate_at_level (s : ℕ) (p : MvPolynomial (MultiIndex n d) ℚ) :
    Certified (B.system n s) (rename Sum.inl p) ↔
      ∀ c, B.Feasible c s → 0 < eval₂ (algebraMap ℚ ℝ) c p := by
  rw [certified_iff (B.system_hasBall n s)]
  constructor
  · intro h c hc
    obtain ⟨w, rfl, hw⟩ := (B.feasible_iff_finite c s).mp hc
    have he := h w hw
    rw [eval₂_rename] at he
    exact he
  · intro h w hw
    rw [eval₂_rename]
    exact h (B.coeffPart w) ((B.feasible_iff_finite _ _).mpr ⟨w, rfl, hw⟩)

/-- Positivity on the intersection of all projected systems has a witness
in a single rational polynomial ring. -/
theorem certificate_iff_positive (p : MvPolynomial (MultiIndex n d) ℚ) :
    B.HasCertificate p ↔
      ∀ c, (∀ s, B.Feasible c s) → 0 < eval₂ (algebraMap ℚ ℝ) c p := by
  have hp : Continuous (fun c => eval₂ (algebraMap ℚ ℝ) c p) := by
    simp only [eval₂_eq_eval_map]
    exact MvPolynomial.continuous_eval _
  rw [B.positive_iff_finite hp]
  exact exists_congr fun s => B.certificate_at_level s p

end Curvature.Tables

namespace Certificates

/-- For d = 1 each finite level is just the coefficient simplex plus
the redundant ball. The last two constraints encode the affine equality. -/
def linearSystem (n : ℕ) : Option (MultiIndex n 1 ⊕ Bool) → MvPolynomial (MultiIndex n 1) ℚ
  | none => C ((Fintype.card (MultiIndex n 1) + 1 : ℕ) : ℚ) - ∑ i, (X i) ^ 2
  | some (.inl i) => X i
  | some (.inr true) => (∑ i, X i) - 1
  | some (.inr false) => 1 - ∑ i, X i

theorem linearSystem_hasBall (n : ℕ) : HasBall (linearSystem n) :=
  ⟨none, Fintype.card (MultiIndex n 1) + 1, rfl⟩

theorem linearSystem_iff (c : Coefficients n 1) :
    (∀ j, 0 ≤ eval₂ (algebraMap ℚ ℝ) c (linearSystem n j)) ↔ c ∈ Normalized n 1 := by
  change (∀ j, 0 ≤ eval₂Hom (algebraMap ℚ ℝ) c (linearSystem n j)) ↔ _
  rw [mem_normalized, one_dimension]
  constructor
  · intro h
    have hn (i : MultiIndex n 1) : 0 ≤ c i := by
      simpa only [linearSystem, eval₂Hom_X'] using h (some (.inl i))
    refine ⟨⟨hn, le_antisymm ?_ ?_⟩, hn⟩
    · simpa only [linearSystem, map_sub, map_sum, map_one, eval₂Hom_X', sub_nonneg]
        using h (some (.inr false))
    · simpa only [linearSystem, map_sub, map_sum, map_one, eval₂Hom_X', sub_nonneg]
        using h (some (.inr true))
  · rintro ⟨hc, hn⟩ (_ | (i | (_ | _)))
    · simp only [linearSystem, map_sub, map_sum, map_pow, eval₂Hom_X',
        map_natCast, sub_nonneg]
      calc
        _ ≤ ∑ _i : MultiIndex n 1, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            simpa using pow_le_pow_left₀ (hn i) (hc.coord_le_one i) 2
        _ ≤ _ := by simp
    · simpa only [linearSystem, eval₂Hom_X'] using hn i
    · simp only [linearSystem, map_sub, map_sum, eval₂Hom_X', map_one, hc.2, sub_self, le_refl]
    · simp only [linearSystem, map_sub, map_sum, eval₂Hom_X', map_one, hc.2, sub_self, le_refl]

/-- The d = 1 case of Lemma 4.3. -/
theorem linear_certificate_iff (p : MvPolynomial (MultiIndex n 1) ℚ) :
    Certified (linearSystem n) p ↔
      ∀ c ∈ Normalized n 1, 0 < eval₂ (algebraMap ℚ ℝ) c p := by
  rw [certified_iff (linearSystem_hasBall n)]
  simp only [linearSystem_iff]

end Certificates

end HeineShephard
