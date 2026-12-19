module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The finite harmonic tests for mixed volumes

All the formulas in §4.2 are evaluated over a commutative ℚ-algebra. In
particular they can be evaluated in the polynomial ring in the moments;
evaluating in ℝ instead gives the numerical tests. No oracle for convex
bodies or for positivity is involved in forming these polynomials.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial

/-- The radius used in the normalization preceding (4.3). -/
def radius (d : ℕ) : ℚ := 4 * d ^ 2

/-- The constant in (4.8). -/
def tolerance (d : ℕ) : ℚ :=
  2 ^ d * d * (d * radius d) ^ d * (1 + 2 * d) ^ (d - 1)

/-- The trace eigenvalue ν - eₗ. -/
def traceFactor (d ℓ : ℕ) : ℚ := (d : ℚ) - 1 - ℓ * ((ℓ : ℚ) + d - 2)

/-- (4.4), with the odd moments set to zero. The empty product gives 1. -/
def sphereMonomial {d : ℕ} (a : Fin d →₀ ℕ) : ℚ :=
  if ∀ j, Even (a j) then
    (∏ j, ∏ l ∈ Finset.range (a j / 2), (2 * (l : ℚ) + 1)) /
      ∏ l ∈ Finset.range (∑ j, a j / 2), ((d : ℚ) + 2 * l)
  else 0

variable {d n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A]

/-- Integration of a polynomial in u by the monomial formula (4.4). -/
def sphereMean (p : MvPolynomial (Fin d) A) : A :=
  ∑ m ∈ p.support, p.coeff m * algebraMap ℚ A (sphereMonomial m)

/-- Absolute sum of monomial coefficients in (4.5). -/
def coeffNorm (p : MvPolynomial (Fin d) ℚ) : ℚ :=
  ∑ m ∈ p.support, |p.coeff m|

/-- Rational tables for the orthogonal basis, the Haar masses bₖ, the
multipliers λₖₗ and the sequence of probes. The algebraic construction of
the inequalities makes sense for any tables. Their correctness as spherical
data is dealt with separately. Harmonics are numbered starting at zero. -/
structure Tables (d : ℕ) where
  count : ℕ → ℕ
  H : ℕ → ℕ → MvPolynomial (Fin d) ℚ
  mass : ℕ → ℚ
  multiplier : ℕ → ℕ → ℚ
  probe : ℕ → Fin d → ℚ

namespace Tables

variable (B : Tables d)

/-- Moment indices. The translation modes (degree one) are omitted. -/
abbrev Mode := {a : ℕ × ℕ // a.1 ≠ 1 ∧ a.2 < B.count a.1}

/-- Exactly the modes used at order s. -/
def active (s : ℕ) : Finset B.Mode :=
  ((Finset.range (s + 1)).biUnion fun ℓ =>
    (Finset.range (B.count ℓ)).image fun b => (ℓ, b)).subtype
      (fun a => a.1 ≠ 1 ∧ a.2 < B.count a.1)

@[simp]
theorem mem_active {s : ℕ} {a : B.Mode} : a ∈ B.active s ↔ a.1.1 ≤ s := by
  rcases a with ⟨⟨ℓ, b⟩, h1, h2⟩
  simp [active, show b < B.count ℓ from h2]

theorem active_mono : Monotone B.active := by
  intro k s h a ha
  exact B.mem_active.mpr ((B.mem_active.mp ha).trans h)

def basisPoly (a : B.Mode) := B.H a.1.1 a.1.2

def gamma (a : B.Mode) : ℚ := sphereMean (B.basisPoly a ^ 2)

def bound (a : B.Mode) : ℚ :=
  ((d : ℚ) - 1) * radius d * coeffNorm (B.basisPoly a)

/-- The squared error εₖ². -/
def errorSq (k : ℕ) : ℚ := 2 * (d : ℚ) * (2 - B.mass (k + 1) / B.mass k)

def weight (k : ℕ) (a : B.Mode) : ℚ :=
  B.multiplier k a.1.1 / (B.gamma a * traceFactor d a.1.1)

/-- (4.6), regarded as a polynomial in the sphere variable. -/
def candidate (y : B.Mode → A) (k : ℕ) : MvPolynomial (Fin d) A :=
  ∑ a ∈ B.active k, C (algebraMap ℚ A (B.weight k a) * y a) *
    MvPolynomial.map (algebraMap ℚ A) (B.basisPoly a)

theorem candidate_congr {y z : B.Mode → A} {k : ℕ}
    (h : ∀ a ∈ B.active k, y a = z a) :
    B.candidate y k = B.candidate z k := by
  apply Finset.sum_congr rfl
  intro a ha
  rw [h a ha]

end Tables

/-- The matrix uuᵀ in the ambient space. -/
def radial (d : ℕ) (A : Type) [CommRing A] :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) A) :=
  Matrix.of fun i j => X i * X j

/-- The radial derivative u · ∇p. -/
def radialDeriv (p : MvPolynomial (Fin d) A) : MvPolynomial (Fin d) A :=
  ∑ i, X i * pderiv i p

def hessian (p : MvPolynomial (Fin d) A) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) A) :=
  Matrix.of fun i j => pderiv i (pderiv j p)

/-- Ambient matrix in (4.7), zero on the radial line at every unit vector. -/
def curvature (p : MvPolynomial (Fin d) A) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) A) :=
  let P := 1 - radial d A
  P * hessian p * P + (p - radialDeriv p) • P

/-- Matrix tested at a probe. -/
def curvatureAt (p : MvPolynomial (Fin d) A) (u : Fin d → A) :
    Matrix (Fin d) (Fin d) A :=
  (eval u).mapMatrix (curvature p)

/-- Right side of (4.1). The radial eigenvalue is replaced by 1 before
forming the determinant. -/
def determinantIntegral (p : MvPolynomial (Fin d) A) : A :=
  sphereMean (p * (curvature p + radial d A).det)

/-- The polynomial Hₖ(t,u) built from a tuple of candidates. -/
def combine (p : Fin n → MvPolynomial (Fin d) A) :
    MvPolynomial (Fin d) (MvPolynomial (Fin n) A) :=
  ∑ i, C (X i) * MvPolynomial.map (C : A →+* MvPolynomial (Fin n) A) (p i)

/-- Pₖ,α, with the monomial index written as a finitely supported exponent. -/
def predicted (p : Fin n → MvPolynomial (Fin d) A) (a : Fin n →₀ ℕ) : A :=
  (determinantIntegral (combine p)).coeff a

end HeineShephard.Curvature
