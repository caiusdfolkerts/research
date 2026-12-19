module

public import HeineShephard.Curvature.PairingInverse

/-!
# A computable rational program for all orthogonal Haar monomials

Both words and the dimension are inputs. The program uses the
pseudoinverse in even length and returns zero in odd length.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume.Represented MeasureTheory

variable {m n d k : ℕ}

def evenWith (a : ArrayQ) (k : ℕ) (i j : Word) : ℚ :=
  ((matchings k).map fun p =>
    ((matchings k).map fun q => entry a p q * delta p i * delta q j).sum).sum

theorem evenWith_eq (i j : Fin (2 * k) → Fin d) :
    evenWith (inverseArray d k) k (pack i) (pack j) = evenHaarMoment i j := by
  have he (p q : Pairing k) :
      entry (inverseArray d k) (partnerList p) (partnerList q) = (pairingGramQ d k).pinv p q := by
    rw [← inverseArray_eq]
    rfl
  simp only [evenWith, sum_matchings, he, delta_eq, evenHaarMoment]

def withParity (a : ArrayQ) (i j : Word) : ℚ :=
  if 2 * (i.length / 2) = i.length then evenWith a (i.length / 2) i j else 0

def haarWord (d : ℕ) (i j : Word) : ℚ :=
  withParity (inverseArray d (i.length / 2)) i j

theorem pack_cast (h : m = n) (v : Fin n → Fin d) :
    pack (fun r => v (Fin.cast h r)) = pack v := by
  subst m
  rfl

theorem haarWord_eq (i j : Fin m → Fin d) :
    haarWord d (pack i) (pack j) = haarMoment i j := by
  rw [haarWord, withParity, pack_length, haarMoment]
  split
  · rw [← evenWith_eq, pack_cast, pack_cast]
  · rfl

theorem integral_haarWord (i j : Fin m → Fin d) :
    (∫ U : Rotation d, (∏ r, U.val (i r) (j r)) ∂haar d) =
      (haarWord d (pack i) (pack j) : ℝ) := by
  rw [haarWord_eq, haarMoment_eq]

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_evenWith {a : α → ArrayQ} {k : α → ℕ} {i j : α → Word}
    (ha : Primitive a) (hk : Primitive k) (hi : Primitive i) (hj : Primitive j) :
    Primitive (fun x => evenWith (a x) (k x) (i x) (j x)) := by
  unfold evenWith
  fun_prop

@[fun_prop] theorem primitive_withParity {a : α → ArrayQ} {i j : α → Word}
    (ha : Primitive a) (hi : Primitive i) (hj : Primitive j) :
    Primitive (fun x => withParity (a x) (i x) (j x)) := by
  unfold withParity
  fun_prop

@[fun_prop] theorem effective_haarWord {d : α → ℕ} {i j : α → Word}
    (hd : Effective d) (hi : Effective i) (hj : Effective j) :
    Effective (fun x => haarWord (d x) (i x) (j x)) := by
  have h : Primitive (fun p : ArrayQ × Word × Word => withParity p.1 p.2.1 p.2.2) := by
    fun_prop
  have half : Effective (fun x => (i x).length / 2) :=
    (Primitive.nat_div Primitive.id (Primitive.const 2)).effective.comp hi.list_length
  exact h.effective.comp ((effective_inverseArray hd half).pair (hi.pair hj))

end HeineShephard.Curvature.Data
