module

public import HeineShephard.Formal.Languages
public import HeineShephard.Analysis.LateZeros

/-! # Removing the period from the parameter list

A formula for a lattice gives a formula for its least positive element.
Both that element and the two late zeros are bound variables. In particular
neither π nor the frequency of the sinusoid is a named parameter.
-/

@[expose] public section

open FirstOrder
namespace HeineShephard

variable {L : Language} [L.Structure ℝ] {A : Set ℝ} {ι : Type}

theorem _root_.Set.Definable₁.pull {S : Set ℝ} (h : A.Definable₁ L S)
    {f : (ι → ℝ) → ℝ} (hf : A.DefinableFun L f) :
    A.Definable L {x | f x ∈ S} :=
  Set.Definable.preimage_map (F := fun x _ => f x) (fun _ => hf) h

theorem _root_.Set.Definable.both {p q : (ι → ℝ) → Prop} (hp : A.Definable L {x | p x})
    (hq : A.Definable L {x | q x}) : A.Definable L {x | p x ∧ q x} :=
  hp.inter hq

variable [FieldDefs L A]

theorem abs_lt_definable {f g : (ι → ℝ) → ℝ}
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {x | |f x| < g x} := by
  simpa only [abs_lt] using (hg.neg.lt hf).both (hf.lt hg)

theorem late_definable {Z : Set ℝ} (h : A.Definable₁ L Z) :
    A.Definable₁ L (LateDifferences Z) := by
  unfold Set.Definable₁ LateDifferences
  simp only [Set.mem_ofPred_eq]
  apply Set.Definable.forall_real
  apply Set.Definable.imp (Set.DefinableFun.zero.lt (Set.DefinableFun.proj L))
  apply Set.Definable.forall_real
  apply Set.Definable.imp (Set.DefinableFun.zero.lt (Set.DefinableFun.proj L))
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Set.Definable.both (h.pull (Set.DefinableFun.proj L))
  apply Set.Definable.both (h.pull (Set.DefinableFun.proj L))
  apply Set.Definable.both (Set.DefinableFun.lt (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  apply Set.Definable.both (Set.DefinableFun.lt (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  apply abs_lt_definable
  · simp only [Function.comp_apply]
    fun_prop
  · exact Set.DefinableFun.proj L

def QuotientLattice (D : Set ℝ) : Set ℝ :=
  {u | ∃ q : ℝ, 0 < q ∧ q ∈ D ∧ (∀ v : ℝ, 0 < v → v ∈ D → q ≤ v) ∧ q * u ∈ D}

theorem quotient_definable {D : Set ℝ} (h : A.Definable₁ L D) :
    A.Definable₁ L (QuotientLattice D) := by
  unfold Set.Definable₁ QuotientLattice
  simp only [Set.mem_ofPred_eq]
  apply Set.Definable.exists_real
  apply Set.Definable.both (Set.DefinableFun.zero.lt (Set.DefinableFun.proj L))
  apply Set.Definable.both (h.pull (Set.DefinableFun.proj L))
  apply Set.Definable.both
  · apply Set.Definable.forall_real
    apply Set.Definable.imp (Set.DefinableFun.zero.lt (Set.DefinableFun.proj L))
    apply Set.Definable.imp (h.pull (Set.DefinableFun.proj L))
    exact (Set.DefinableFun.proj L).le (Set.DefinableFun.proj L)
  · exact h.pull ((Set.DefinableFun.proj L).mul (Set.DefinableFun.proj L))

theorem quotient_lattice_eq {p : ℝ} (hp : 0 < p) :
    QuotientLattice (Set.range (fun k : ℤ => p * k)) = Set.range (Int.cast : ℤ → ℝ) := by
  let D := Set.range (fun k : ℤ => p * k)
  have hm : p ∈ D := ⟨1, by simp⟩
  have hleast : ∀ x : ℝ, 0 < x → x ∈ D → p ≤ x := by
    rintro _ hx ⟨k, rfl⟩
    have hk : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_right hx hp.le)
    exact le_mul_of_one_le_right hp.le (by exact_mod_cast (Int.add_one_le_iff.mpr hk))
  ext u
  constructor
  · rintro ⟨q, hq, hmem, hmin, hqu⟩
    obtain rfl := le_antisymm (hmin p hp hm) (hleast q hq hmem)
    obtain ⟨k, hk⟩ := hqu
    exact ⟨k, mul_left_cancel₀ hq.ne' hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨p, hp, hm, hleast, k, rfl⟩

theorem integers_of_late_lattice {Z : Set ℝ} {p : ℝ}
    (hd : A.Definable₁ L Z) (hp : 0 < p)
    (he : LateDifferences Z = Set.range (fun k : ℤ => p * k)) :
    A.Definable₁ L (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← quotient_lattice_eq hp, ← he]
  exact quotient_definable (late_definable hd)

end HeineShephard
