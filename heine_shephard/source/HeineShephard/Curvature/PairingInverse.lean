module

public import HeineShephard.Curvature.MatchingWords

/-!
# A uniform computable pseudoinverse for the matching Gram matrices

The verification procedure consists of four finite tests of rational
matrices. Even in singular dimensions, a rational witness exists and
its values at all the used addresses are uniquely determined.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume.Represented Matrix

variable {k : ℕ}

abbrev ArrayQ := List (List ℚ)

def entry (a : ArrayQ) (v w : Word) : ℚ :=
  (a.getD (key v) []).getD (key w) 0

def matrix (a : ArrayQ) (k : ℕ) : Matrix (Pairing k) (Pairing k) ℚ :=
  Matrix.of fun p q => entry a (partnerList p) (partnerList q)

theorem matrix_surjective (k : ℕ) : Function.Surjective (fun a => matrix a k) := by
  intro M
  let index := fun p : Pairing k => key (partnerList p)
  have hi : Function.Injective index := key_injective.comp partnerList_injective
  choose row hr using fun p => exists_table index hi 0 (M p)
  obtain ⟨a, ha⟩ := exists_table index hi [] row
  refine ⟨a, ?_⟩
  ext p q
  change (a.getD (index p) []).getD (index q) 0 = M p q
  rw [ha, hr]

def leftProduct (d k : ℕ) (a : ArrayQ) (v w : Word) : ℚ :=
  ((matchings k).map fun i => gram d k v i * entry a i w).sum

def rightProduct (d k : ℕ) (a : ArrayQ) (v w : Word) : ℚ :=
  ((matchings k).map fun i => entry a v i * gram d k i w).sum

theorem leftProduct_eq (d : ℕ) (a : ArrayQ) (p q : Pairing k) :
    leftProduct d k a (partnerList p) (partnerList q) =
      (pairingGramQ d k * matrix a k) p q := by
  rw [leftProduct, sum_matchings, Matrix.mul_apply]
  simp only [gram_eq, matrix, Matrix.of_apply]

theorem rightProduct_eq (d : ℕ) (a : ArrayQ) (p q : Pairing k) :
    rightProduct d k a (partnerList p) (partnerList q) =
      (matrix a k * pairingGramQ d k) p q := by
  rw [rightProduct, sum_matchings, Matrix.mul_apply]
  simp only [gram_eq, matrix, Matrix.of_apply]

def InverseAt (d k : ℕ) (a : ArrayQ) (v w : Word) : Prop :=
  ((matchings k).map (fun i => leftProduct d k a v i * gram d k i w)).sum = gram d k v w ∧
  ((matchings k).map (fun i => rightProduct d k a v i * entry a i w)).sum = entry a v w ∧
  leftProduct d k a w v = leftProduct d k a v w ∧
  rightProduct d k a w v = rightProduct d k a v w

instance (d k : ℕ) (a : ArrayQ) (v w : Word) : Decidable (InverseAt d k a v w) := by
  unfold InverseAt
  infer_instance

def InverseTest (x : (ℕ × ℕ) × ArrayQ) : Prop :=
  AllMem (matchings x.1.2) fun v => AllMem (matchings x.1.2) fun w =>
    InverseAt x.1.1 x.1.2 x.2 v w

instance : DecidablePred InverseTest := by
  intro x
  unfold InverseTest
  infer_instance

theorem inverseAt_iff (d : ℕ) (a : ArrayQ) (p q : Pairing k) :
    InverseAt d k a (partnerList p) (partnerList q) ↔
      let A := pairingGramQ d k
      let G := matrix a k
      (A * G * A) p q = A p q ∧ (G * A * G) p q = G p q ∧
      (A * G) q p = (A * G) p q ∧ (G * A) q p = (G * A) p q := by
  simp only [InverseAt, sum_matchings, leftProduct_eq, rightProduct_eq, gram_eq]
  simp only [Matrix.mul_apply, matrix, Matrix.of_apply]

theorem inverseTest_iff (d k : ℕ) (a : ArrayQ) :
    InverseTest ((d, k), a) ↔ IsMoorePenroseInverse (pairingGramQ d k) (matrix a k) := by
  simp only [InverseTest, AllMem, mem_matchings, forall_exists_index, forall_apply_eq_imp_iff,
    inverseAt_iff, isMoorePenroseInverse_iff, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
    ← Matrix.ext_iff, Matrix.transpose_apply, forall_and]

theorem inverseTest_total (x : ℕ × ℕ) : ∃ a, InverseTest (x, a) := by
  obtain ⟨a, ha⟩ := matrix_surjective x.2 (pairingGramQ x.1 x.2).pinv
  refine ⟨a, (inverseTest_iff _ _ a).mpr ?_⟩
  dsimp only at ha
  rw [ha]
  exact isMoorePenroseInverse_pinv _

def inverseArray (d k : ℕ) := search InverseTest inverseTest_total (d, k)

theorem inverseArray_eq (d k : ℕ) :
    matrix (inverseArray d k) k = (pairingGramQ d k).pinv :=
  ((inverseTest_iff _ _ _).mp (search_spec InverseTest inverseTest_total (d, k))).eq_pinv

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_entry {a : α → ArrayQ} {v w : α → Word}
    (ha : Primitive a) (hv : Primitive v) (hw : Primitive w) :
    Primitive (fun x => entry (a x) (v x) (w x)) := by
  unfold entry
  fun_prop

@[fun_prop] theorem primitive_leftProduct {d k : α → ℕ} {a : α → ArrayQ} {v w : α → Word}
    (hd : Primitive d) (hk : Primitive k) (ha : Primitive a) (hv : Primitive v) (hw : Primitive w) :
    Primitive (fun x => leftProduct (d x) (k x) (a x) (v x) (w x)) := by
  unfold leftProduct
  fun_prop

@[fun_prop] theorem primitive_rightProduct {d k : α → ℕ} {a : α → ArrayQ} {v w : α → Word}
    (hd : Primitive d) (hk : Primitive k) (ha : Primitive a) (hv : Primitive v) (hw : Primitive w) :
    Primitive (fun x => rightProduct (d x) (k x) (a x) (v x) (w x)) := by
  unfold rightProduct
  fun_prop

@[fun_prop] theorem primitive_inverseAt {d k : α → ℕ} {a : α → ArrayQ} {v w : α → Word}
    (hd : Primitive d) (hk : Primitive k) (ha : Primitive a) (hv : Primitive v) (hw : Primitive w) :
    PrimitivePred (fun x => InverseAt (d x) (k x) (a x) (v x) (w x)) := by
  unfold InverseAt
  fun_prop

theorem primitive_inverseTest : PrimitivePred InverseTest := by
  unfold InverseTest
  fun_prop

@[fun_prop] theorem effective_inverseArray {d k : α → ℕ} (hd : Effective d) (hk : Effective k) :
    Effective (fun x => inverseArray (d x) (k x)) :=
  (effective_search InverseTest inverseTest_total primitive_inverseTest.effective).comp (hd.pair hk)

end HeineShephard.Curvature.Data
