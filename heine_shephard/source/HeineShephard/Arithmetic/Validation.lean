module

public import HeineShephard.Arithmetic.AreaValues

/-!
# Finite exact sign and equality tests

In a nonhalting instance all the following identities hold for actual
convex bodies. A failure can therefore be sent to a fixed impossible
cubic. The tests use exact arithmetic on the rational outputs of the four
finite linear systems.
-/

@[expose] public section
noncomputable section
open MatrixMortality.Undecidability MixedVolume MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.Six

section Primitive
variable {α : Type*} [Primcodable α] {f g : α → ℚ}

theorem rational_pos (hf : RationalPrimrec f) :
    PrimrecPred (fun e => 0 < f e) := by
  obtain ⟨c,hc,he⟩ := hf
  apply (Primrec.nat_lt.comp ((Primrec.fst.comp Primrec.snd).comp hc)
    (Primrec.fst.comp hc)).of_eq
  intro e
  rw [← he, RationalCode.eval]
  have hd : (0:ℚ) < RationalCode.denominator (c e) := by
    exact_mod_cast RationalCode.denominator_pos (c e)
  rw [lt_div_iff₀ hd, zero_mul, sub_pos, Nat.cast_lt]

theorem rational_eq (hf : RationalPrimrec f) (hg : RationalPrimrec g) :
    PrimrecPred (fun e => f e = g e) := by
  apply (rational_pos (hf.sub hg).abs).not.of_eq
  intro e
  simp only [abs_pos, not_not, sub_eq_zero]

theorem finite_all {ι : Type*} [Fintype ι] {p : α → ι → Prop}
    (h : ∀ i, PrimrecPred (fun e => p e i)) :
    PrimrecPred (fun e => ∀ i, p e i) := by
  classical
  have h' (s : Finset ι) : PrimrecPred (fun e => ∀ i ∈ s, p e i) := by
    induction s using Finset.induction_on with
    | empty =>
      apply (Primrec.eq.comp (Primrec.const (0:ℕ)) (Primrec.const 0)).of_eq
      intro e
      simp
    | insert a s ha ih =>
      exact ((h a).and ih).of_eq (fun e => by simp)
  exact (h' Finset.univ).of_eq (fun e => by simp)

theorem rational_ite {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) (hf : RationalPrimrec f) (hg : RationalPrimrec g) :
    RationalPrimrec (fun e => if p e then f e else g e) := by
  obtain ⟨c,hc,he⟩ := hf
  obtain ⟨d,hd,hf'⟩ := hg
  refine ⟨_,Primrec.ite hp hc hd,?_⟩
  intro e
  split <;> simp [*]

end Primitive

def anchor : State := if pivot = 0 then 1 else 0

theorem anchor_ne : anchor ≠ pivot := by
  unfold anchor
  split
  · rename_i h
    simp [h]
  · exact Ne.symm (by assumption)

def Valid (e : Program) : Prop :=
  0 < areaQ e anchor anchor ∧ 0 < heightQ e anchor ∧
  (∀ i, widthQ e 0 i + widthQ e 3 i = 3 * heightQ e i) ∧
  (∀ i, momentQ e i = (widthQ e 0 i + heightQ e i) / 4) ∧
  (∀ i j, areaQ e i j = areaQ e j i) ∧
  (∀ i, seedQ e i = source e i * 0 +
    ∑ a, ∑ k, coeff e a i k * seedImageQ e a k) ∧
  (∀ i b j, crossQ e i b j = source e i * seedImageQ e b j +
    ∑ a, ∑ k, coeff e a i k * doubleQ e a k b j) ∧
  (∀ i j, areaQ e i j = source e i * seedQ e j +
    ∑ a, ∑ k, coeff e a i k * crossQ e j a k)

instance valid_decidable : DecidablePred Valid := by
  intro e
  unfold Valid
  infer_instance

theorem valid_primrec : PrimrecPred Valid := by
  unfold Valid
  refine (rational_pos (areaQ_primrec _ _)).and ((rational_pos (heightQ_primrec _)).and ?_)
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

end HeineShephard.Arithmetic.Six
