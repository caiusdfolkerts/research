module

public import HeineShephard.Curvature.Concentration
public import PaperLib.Probability.RandomMatrix.OrthogonalWeingarten
public import Mathlib.Algebra.Order.Star.Rat

/-!
# Rational Haar moments in every degree

We use the unconditional orthogonal Weingarten formula of DeepMind,
including singular pairing Gram matrices. The four Moore–Penrose equations
are finite rational equations. Solving them over ℚ and mapping to ℝ gives
the real pseudoinverse by uniqueness. No rank or stable-range assumption
is imposed.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MeasureTheory Matrix Matrix.OrthogonalGroup
open scoped Matrix

variable {d k m : ℕ}

theorem haar_eq (d : ℕ) : orthogonalHaarProbMeasure d = haar d :=
  eq_haarProbMeasure_of_isMulLeftInvariant d _

private theorem hermitian_cast {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℚ} (hA : A.IsHermitian) :
    ((algebraMap ℚ ℝ).mapMatrix A).IsHermitian := by
  change _ᴴ = _
  have he := hA.eq
  rw [conjTranspose_eq_transpose_of_trivial] at he ⊢
  exact congrArg (fun M => (algebraMap ℚ ℝ).mapMatrix M) he

theorem cast_pinv {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) :
    (algebraMap ℚ ℝ).mapMatrix A.pinv = ((algebraMap ℚ ℝ).mapMatrix A).pinv := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isMoorePenroseInverse_iff.mp (isMoorePenroseInverse_pinv A)
  apply IsMoorePenroseInverse.eq_pinv
  rw [isMoorePenroseInverse_iff, ← map_mul, ← map_mul, h₁, ← map_mul, ← map_mul, h₂]
  exact ⟨rfl, rfl, hermitian_cast h₃, hermitian_cast h₄⟩

abbrev Pairing (k : ℕ) := TauCeti.PerfectMatching (Fin (2 * k))

def deltaQ (p : Pairing k) (i : Fin (2 * k) → Fin d) : ℚ :=
  if ∀ r, i (p.val r) = i r then 1 else 0

def deltaMatrix (d k : ℕ) : Matrix (Fin (2 * k) → Fin d) (Pairing k) ℚ :=
  Matrix.of fun i p => deltaQ p i

def pairingGramQ (d k : ℕ) : Matrix (Pairing k) (Pairing k) ℚ :=
  (deltaMatrix d k)ᵀ * deltaMatrix d k

theorem delta_cast (p : Pairing k) (i : Fin (2 * k) → Fin d) :
    (deltaQ p i : ℝ) = pairingDelta p i := by
  simp only [deltaQ, pairingDelta_def]
  split <;> simp

theorem pairingGramQ_cast (d k : ℕ) :
    (algebraMap ℚ ℝ).mapMatrix (pairingGramQ d k) = pairingGram d k := by
  rw [pairingGramQ, pairingGram_eq_delta_transpose_mul]
  ext p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, deltaMatrix,
    transpose_apply, of_apply, eq_ratCast, Rat.cast_sum, Rat.cast_mul, delta_cast]

theorem pinv_cast (d k : ℕ) (p q : Pairing k) :
    ((pairingGramQ d k).pinv p q : ℝ) = orthWeingartenPinv d k p q := by
  rw [orthWeingartenPinv_def, ← pairingGramQ_cast, ← cast_pinv]
  rfl

def evenHaarMoment (i j : Fin (2 * k) → Fin d) : ℚ :=
  ∑ p : Pairing k, ∑ q : Pairing k,
    (pairingGramQ d k).pinv p q * deltaQ p i * deltaQ q j

theorem evenHaarMoment_eq (i j : Fin (2 * k) → Fin d) :
    (∫ U : Rotation d, (∏ r, U.val (i r) (j r)) ∂haar d) = (evenHaarMoment i j : ℝ) := by
  rw [← haar_eq, integral_prod_orthogonalHaarProbMeasure_pinv]
  simp only [evenHaarMoment, Rat.cast_sum, Rat.cast_mul, pinv_cast, delta_cast]

def haarMoment (i j : Fin m → Fin d) : ℚ :=
  if h : 2 * (m / 2) = m then
    evenHaarMoment (fun r => i (Fin.cast h r)) (fun r => j (Fin.cast h r))
  else 0

theorem haarMoment_eq (i j : Fin m → Fin d) :
    (∫ U : Rotation d, (∏ r, U.val (i r) (j r)) ∂haar d) = (haarMoment i j : ℝ) := by
  unfold haarMoment
  split
  next h =>
    rw [← evenHaarMoment_eq]
    exact integral_congr_ae (ae_of_all _ fun U =>
      (Fintype.prod_equiv (finCongr h) _ _ (fun _ => rfl)).symm)
  next h =>
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    rw [← haar_eq, integral_prod_odd_orthogonalHaarProbMeasure, Rat.cast_zero]

end HeineShephard.Curvature
