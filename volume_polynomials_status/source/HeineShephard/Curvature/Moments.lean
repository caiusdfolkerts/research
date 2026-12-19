module

public import HeineShephard.Curvature.Validity
public import HeineShephard.Curvature.Smoothing

/-!
# Harmonic moments and the polynomial support candidates

For an arbitrary body we keep the first harmonic in the rotation average.
After centering, this term vanishes. The remaining expansion is exactly
(4.6), including the factors γ and ν−eₗ. The functional in (4.2) is
defined here and represented by a positive measure below.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial MeasureTheory

variable {d l N : ℕ} {F : ℕ → Poly d}

def pairing (p : Poly d) (h : Sphere d → ℝ) : ℝ := ∫ u, value p u * h u ∂σ d

def moment (l : ℕ) (p : Poly d) (K : EBody d) : ℝ :=
  (traceFactor d l : ℝ) * pairing p (support K)

def Centered (K : EBody d) : Prop := ∀ u : Sphere d, projection 1 (support K) u = 0

theorem RationalBasis.projection_eq (R : RationalBasis d l N F) (hd : 0 < d)
    {h : Sphere d → ℝ} (hc : Continuous h) (u : Sphere d) :
    projection l h u = ∑ b : Fin N, pairing (F b) h / (energy (F b) : ℝ) * value (F b) u := by
  unfold projection
  simp_rw [R.zonal_eq_sum hd, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun _ _ =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_const_mul, pairing]
  ring

namespace Tables

variable (B : Tables d)

/-- The array defined by (4.2) outside the translation modes. -/
def bodyMoments (K : EBody d) (a : B.Mode) : ℝ :=
  moment a.val.1 (B.basisPoly a) K

def amplitude (K : EBody d) (k l b : ℕ) : ℝ :=
  Curvature.multiplier d k l * pairing (B.H l b) (support K) / (energy (B.H l b) : ℝ)

def piece (K : EBody d) (k l b : ℕ) : MvPolynomial (Fin d) ℝ :=
  C (B.amplitude K k l b) * castPoly (B.H l b)

def fullCandidate (K : EBody d) (k : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ l ∈ Finset.range (k + 1), ∑ b : Fin (B.count l), B.piece K k l b

variable {B : Tables d}

theorem Valid.sum_piece (hB : B.Valid) (K : EBody d) (k l : ℕ) (u : Sphere d) :
    ∑ b : Fin (B.count l), eval u.val (B.piece K k l b) =
      Curvature.multiplier d k l * projection l (support K) u := by
  rw [(hB.basis l).projection_eq hB.pos (continuous_spherical_support K), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [piece, amplitude, value, map_mul, eval_C]
  ring

theorem Valid.fullCandidate_supports (hB : B.Valid) (K : EBody d) (k : ℕ) :
    Supports (smooth hB.pos k K) (B.fullCandidate K k) := by
  intro u
  rw [smooth_support, average_expansion hB.dimension k _ (continuous_spherical_support K),
    fullCandidate, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum, hB.sum_piece]

theorem Valid.piece_eq (hB : B.Valid) (K : EBody d) (k : ℕ) (a : B.Mode) :
    C (algebraMap ℚ ℝ (B.weight k a) * B.bodyMoments K a) * castPoly (B.basisPoly a) =
      B.piece K k a.val.1 a.val.2 := by
  have hγ : (energy (B.basisPoly a) : ℝ) ≠ 0 := (hB.gamma a).ne'
  have ht := hB.factor a
  change C ((B.weight k a : ℝ) * ((traceFactor d a.val.1 : ℝ) *
      pairing (B.basisPoly a) (support K))) * castPoly (B.basisPoly a) =
    C (Curvature.multiplier d k a.val.1 * pairing (B.basisPoly a) (support K) /
      (energy (B.basisPoly a) : ℝ)) * castPoly (B.basisPoly a)
  rw [hB.weight, show B.gamma a = energy (B.basisPoly a) from rfl]
  congr 2
  field_simp

theorem Valid.candidate_eval (hB : B.Valid) (K : EBody d) (k : ℕ) (u : Sphere d) :
    eval u.val (B.candidate (B.bodyMoments K) k) =
      ∑ l ∈ Finset.range (k + 1), if l = 1 then 0 else
        Curvature.multiplier d k l * projection l (support K) u := by
  rw [candidate, map_sum]
  calc
    _ = ∑ a ∈ B.active k, eval u.val (B.piece K k a.val.1 a.val.2) :=
      Finset.sum_congr rfl fun a _ => congrArg (eval u.val) (hB.piece_eq K k a)
    _ = _ := by
      rw [B.sum_active k (fun l b => eval u.val (B.piece K k l b))]
      simp only [hB.sum_piece]

theorem Valid.candidate_supports (hB : B.Valid) {K : EBody d} (hK : Centered K) (k : ℕ) :
    Supports (smooth hB.pos k K) (B.candidate (B.bodyMoments K) k) := by
  intro u
  rw [smooth_support, average_expansion hB.dimension k _ (continuous_spherical_support K),
    hB.candidate_eval]
  apply Finset.sum_congr rfl
  intro l _
  split
  next h => rw [h, hK u, mul_zero]
  next => rfl

end Tables

end HeineShephard.Curvature
