module

public import HeineShephard.Arithmetic.SectionDef

/-! # Proposition 6.1

An actual first-order definition of the integer lattice, over the same
parameter set as the volume locus. In particular the definition can be
made without parameters. -/

@[expose] public section
noncomputable section
open VolumePolynomials FirstOrder

namespace HeineShephard.Arithmetic

variable {L : Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {ι : Type} {l a v : (ι → ℝ) → ℝ} {m k : ℕ}

namespace Shear

omit [FieldDefs L A] in
theorem def_and {P Q : (ι → ℝ) → Prop}
    (hp : A.Definable L {x | P x}) (hq : A.Definable L {x | Q x}) :
    A.Definable L {x | P x ∧ Q x} := hp.inter hq

theorem def_attains (h : A.Definable L (VolumeLocus (4+m) (3+k)))
    (hl : A.DefinableFun L l) (ha : A.DefinableFun L a) (hv : A.DefinableFun L v) :
    A.Definable L {x | attains m k (l x) (a x) (v x)} := by
  unfold attains
  apply def_and (def_eligible h ha hv)
  apply Set.Definable.forall_real
  apply Set.Definable.forall_real
  apply Set.Definable.imp (def_eligible h (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  have hl' := (hl.reindex some).reindex some
  have ha' := (ha.reindex some).reindex some
  have hv' := (hv.reindex some).reindex some
  exact ((hv'.sub ha').add (hl'.mul ha')).le
    (((Set.DefinableFun.proj L).sub (Set.DefinableFun.proj L)).add
      (hl'.mul (Set.DefinableFun.proj L)))

theorem def_detected (h : A.Definable L (VolumeLocus (4+m) (3+k)))
    (ha : A.DefinableFun L a) : A.Definable L {x | detected m k (a x)} := by
  unfold detected
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply def_and (Set.DefinableFun.zero.lt (Set.DefinableFun.proj L))
  apply def_and ((Set.DefinableFun.proj L).lt (Set.DefinableFun.one.div def_four))
  apply def_and (def_attains h (Set.DefinableFun.proj L)
    (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  apply def_and (def_attains h (Set.DefinableFun.proj L)
    (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  apply def_and
  · exact ((Set.DefinableFun.proj L).ofPred_eq (Set.DefinableFun.proj L)).compl
  · have hx := ((((ha.reindex some).reindex some).reindex some).reindex some).reindex some
    exact ((Set.DefinableFun.proj L).mul hx).ofPred_eq
      (def_four.mul (((Set.DefinableFun.proj L).sub (Set.DefinableFun.proj L)).add
        ((Set.DefinableFun.proj L).mul (Set.DefinableFun.proj L))))

end Shear

/-- Proposition 6.1. The parameter set A may be empty. -/
theorem defines_integers {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d)
    (h : A.Definable L (VolumeLocus n d)) :
    A.Definable₁ L (Set.range ((↑) : ℤ → ℝ)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  unfold Set.Definable₁
  simp only [Shear.integers_iff m k]
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Shear.def_and (Shear.def_detected h (Set.DefinableFun.proj L))
  apply Shear.def_and (Shear.def_detected h (Set.DefinableFun.proj L))
  exact (Set.DefinableFun.proj L).ofPred_eq
    ((Set.DefinableFun.proj L).sub (Set.DefinableFun.proj L))

end HeineShephard.Arithmetic
