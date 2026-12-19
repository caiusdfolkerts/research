module

public import HeineShephard.Arithmetic.General.AreaValues

/-! # Exact sign and identity checks for the finite rational output -/

@[expose] public section
noncomputable section
open MixedVolume MixedVolume.RationalPrimrec
open HeineShephard.Arithmetic.Six (rational_pos rational_eq finite_all)

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

def anchor (e : Program s m) : State m := if pivot e = 0 then 1 else 0

theorem anchor_ne (e : Program s m) : anchor e ≠ pivot e := by
  unfold anchor
  split
  · rename_i h
    simp [h]
  · exact Ne.symm (by assumption)

theorem at_anchor {F : Program s m → State m → ℚ}
    (h : ∀ i, RationalPrimrec (fun e => F e i)) :
    RationalPrimrec (fun e => F e (anchor e)) := by
  apply (Six.rational_ite (Primrec.eq.comp pivot_primrec (Primrec.const 0))
    (h 1) (h 0)).of_eq
  intro e
  unfold anchor
  split <;> rfl

def Valid (e : Program s m) : Prop :=
  0 < areaQ e (anchor e) (anchor e) ∧ 0 < heightQ e (anchor e) ∧
  (∀ i, widthQ e 0 i + widthQ e (last s) i = (rQ s-1) * heightQ e i) ∧
  (∀ i, momentQ e i = (widthQ e 0 i + heightQ e i) / rQ s) ∧
  (∀ i j, areaQ e i j = areaQ e j i) ∧
  (∀ i, seedQ e i = source e i * 0 +
    ∑ a, ∑ k, coeff e a i k * seedImageQ e a k) ∧
  (∀ i b j, crossQ e i b j = source e i * seedImageQ e b j +
    ∑ a, ∑ k, coeff e a i k * doubleQ e a k b j) ∧
  (∀ i j, areaQ e i j = source e i * seedQ e j +
    ∑ a, ∑ k, coeff e a i k * crossQ e j a k)

instance valid_decidable : DecidablePred (Valid (s := s) (m := m)) := by
  intro e
  unfold Valid
  infer_instance

theorem valid_primrec : PrimrecPred (Valid (s := s) (m := m)) := by
  unfold Valid
  refine (rational_pos (at_anchor (F := fun e i => areaQ e i i)
    (fun i => areaQ_primrec i i))).and ((rational_pos
      (at_anchor (F := heightQ) heightQ_primrec)).and ?_)
  refine (finite_all fun i => rational_eq
    ((widthQ_primrec _ i).add (widthQ_primrec _ i)) ((const _).mul (heightQ_primrec i))).and ?_
  refine (finite_all fun i => rational_eq (momentQ_primrec i)
    (((widthQ_primrec _ i).add (heightQ_primrec i)).div (const _))).and ?_
  refine (finite_all fun i => finite_all fun j => rational_eq (areaQ_primrec i j)
    (areaQ_primrec j i)).and ?_
  refine (finite_all fun i => rational_eq (seedQ_primrec i) (((source_primrec i).mul
    (const _)).add (finite_sum fun a => finite_sum fun k =>
      (coeff_primrec a i k).mul (seedImageQ_primrec a k)))).and ?_
  refine (finite_all fun i => finite_all fun b => finite_all fun j =>
    rational_eq (crossQ_primrec i b j) (((source_primrec i).mul (seedImageQ_primrec b j)).add
      (finite_sum fun a => finite_sum fun k =>
        (coeff_primrec a i k).mul (doubleQ_primrec a k b j)))).and ?_
  exact finite_all fun i => finite_all fun j =>
    rational_eq (areaQ_primrec i j) (((source_primrec i).mul (seedQ_primrec j)).add
      (finite_sum fun a => finite_sum fun k =>
        (coeff_primrec a i k).mul (crossQ_primrec j a k)))

end HeineShephard.Arithmetic.General
