module

public import HeineShephard.Curvature.UniformHaar
public import HeineShephard.Curvature.ComputableArithmetic
public import HeineShephard.Curvature.HaarPolynomial

/-!
# Weighted Haar moments and the normalization constants

Binomial expansion of the peak weights reduces every weighted matrix
monomial to sums of the unweighted moments. This also covers the
constant monomial in every dimension and at every level.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume.Represented MeasureTheory HeineShephard.Uniform Matrix.OrthogonalGroup

variable {n m d : ℕ}

theorem pack_append (i : Fin n → Fin d) (j : Fin m → Fin d) :
    pack (Fin.append i j) = pack i ++ pack j := by
  simp [pack, List.ofFn_add, Fin.append_left', Fin.append_right]

def traceWords (d r : ℕ) (i j : Word) : ℚ :=
  ((words r d).map fun v => haarWord d (v ++ i) (v ++ j)).sum

theorem traceWords_eq (r : ℕ) (i j : Fin m → Fin d) :
    (∫ U : Rotation d, U.val.trace ^ r * (∏ a, U.val (i a) (j a)) ∂haar d) =
      (traceWords d r (pack i) (pack j) : ℝ) := by
  simp_rw [Matrix.trace, Matrix.diag_apply, Fintype.sum_pow, Finset.sum_mul]
  rw [integral_finsetSum _ (fun _ _ => integrable_haar (by fun_prop)),
    traceWords, sum_words, Rat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← pack_append, ← pack_append, ← integral_haarWord]
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  simp [Fin.prod_univ_add, Fin.append_right]

def weightedWords (d k : ℕ) (i j : Word) : ℚ :=
  ((List.range (k + 1)).map fun r =>
    ((k.choose r : ℚ) / (d : ℚ) ^ r) * traceWords d r i j).sum

theorem weightedWords_eq (k : ℕ) (i j : Fin m → Fin d) :
    (∫ U : Rotation d, peak U ^ k * (∏ a, U.val (i a) (j a)) ∂haar d) =
      (weightedWords d k (pack i) (pack j) : ℝ) := by
  have he (U : Rotation d) : peak U ^ k * (∏ a, U.val (i a) (j a)) =
      ∑ r ∈ Finset.range (k + 1),
        ((k.choose r : ℝ) / (d : ℝ) ^ r) * (U.val.trace ^ r * ∏ a, U.val (i a) (j a)) := by
    rw [peak, add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [div_pow, one_pow]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => integrable_haar (by fun_prop)),
    weightedWords, range_sum, ← Fin.sum_univ_eq_sum_range, Rat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_const_mul, traceWords_eq]
  push_cast
  rfl

def massData (d k : ℕ) : ℚ := weightedWords d k [] []

theorem massData_eq (d k : ℕ) : massData d k = massQ d k := by
  apply Rat.cast_injective (α := ℝ)
  rw [massQ_eq]
  simpa [massData, mass, pack] using
    (weightedWords_eq k (Fin.elim0 : Fin 0 → Fin d) Fin.elim0).symm

variable {α : Type} [Representation α]

@[fun_prop] theorem effective_traceWords {d r : α → ℕ} {i j : α → Word}
    (hd : Effective d) (hr : Effective r) (hi : Effective i) (hj : Effective j) :
    Effective (fun x => traceWords (d x) (r x) (i x) (j x)) := by
  unfold traceWords
  fun_prop

@[fun_prop] theorem effective_weightedWords {d k : α → ℕ} {i j : α → Word}
    (hd : Effective d) (hk : Effective k) (hi : Effective i) (hj : Effective j) :
    Effective (fun x => weightedWords (d x) (k x) (i x) (j x)) := by
  unfold weightedWords
  fun_prop

@[fun_prop] theorem effective_massData {d k : α → ℕ} (hd : Effective d) (hk : Effective k) :
    Effective (fun x => massData (d x) (k x)) := by
  unfold massData
  fun_prop

end HeineShephard.Curvature.Data
