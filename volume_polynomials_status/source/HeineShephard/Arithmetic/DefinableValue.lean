module

public import HeineShephard.Arithmetic.Integers
public import HeineShephard.Arithmetic.Zonoid
public import HeineShephard.Arithmetic.Potential

/-! First-order definability of the graph and of the set of
nondifferentiability points in the interval used in §6. -/

@[expose] public section
noncomputable section
open VolumePolynomials FirstOrder

namespace HeineShephard.Arithmetic.Shear

variable {L : Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {m k : ℕ}

theorem def_g_graph (h : A.Definable L (VolumeLocus (4+m) (3+k))) :
    A.Definable₂ L {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1/4 ∧ p.2 = g p.1} := by
  have he : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1/4 ∧ p.2 = g p.1} =
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1/4 ∧
        ∃ a v, attains m k p.1 a v ∧ p.2 = v - a + p.1*a} := by
    ext p
    constructor
    · rintro ⟨hp,hq,hy⟩
      obtain ⟨a,v,hv,he⟩ := g_attained hp hq m k
      exact ⟨hp,hq,a,v,hv,hy.trans he.symm⟩
    · rintro ⟨hp,hq,a,v,hv,hy⟩
      exact ⟨hp,hq,hy.trans (attains_g hp hq hv)⟩
  rw [he]
  unfold Set.Definable₂
  simp only [Set.mem_ofPred_eq]
  apply def_and (Set.DefinableFun.zero.lt (Set.DefinableFun.proj L))
  apply def_and ((Set.DefinableFun.proj L).lt (Set.DefinableFun.one.div def_four))
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply def_and (def_attains h (Set.DefinableFun.proj L)
    (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  exact (Set.DefinableFun.proj L).ofPred_eq
    (((Set.DefinableFun.proj L).sub (Set.DefinableFun.proj L)).add
      ((Set.DefinableFun.proj L).mul (Set.DefinableFun.proj L)))

theorem def_g_corners (h : A.Definable L (VolumeLocus (4+m) (3+k))) :
    A.Definable₁ L {l : ℝ | 0 < l ∧ l < 1/4 ∧ ¬ DifferentiableAt ℝ g l} := by
  have he : {l : ℝ | 0 < l ∧ l < 1/4 ∧ ¬ DifferentiableAt ℝ g l} =
      {l : ℝ | 0 < l ∧ l < 1/4 ∧
        ∃ a v b w, attains m k l a v ∧ attains m k l b w ∧ a ≠ b} := by
    ext l
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hl => and_congr_right fun hu => nondifferentiable_optima hl hu m k
  rw [he]
  unfold Set.Definable₁
  simp only [Set.mem_ofPred_eq]
  apply def_and (Set.DefinableFun.zero.lt (Set.DefinableFun.proj L))
  apply def_and ((Set.DefinableFun.proj L).lt (Set.DefinableFun.one.div def_four))
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply Set.Definable.exists_real
  apply def_and (def_attains h (Set.DefinableFun.proj L)
    (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  apply def_and (def_attains h (Set.DefinableFun.proj L)
    (Set.DefinableFun.proj L) (Set.DefinableFun.proj L))
  exact ((Set.DefinableFun.proj L).ofPred_eq (Set.DefinableFun.proj L)).compl

end HeineShephard.Arithmetic.Shear
