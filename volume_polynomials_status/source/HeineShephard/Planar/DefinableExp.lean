module

public import HeineShephard.Planar.DefinableDerivative

/-! Exponentiation without auxiliary parameters from the volume coefficient predicate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real
namespace FO

def PositiveExp (x y : ℝ) : Prop :=
  0 < x ∧ ∃ q u v, DGraph q u ∧ BGraph q v ∧ 2 * u = x ∧
    y * (2 * v * (1-x) + q*x^2) = 2 * v

theorem positive_exp_iff (x y : ℝ) : PositiveExp x y ↔ 0 < x ∧ exp x = y := by
  apply and_congr_right
  intro hx
  rw [exp_iff hx]
  constructor
  · rintro ⟨q,u,v,⟨hq,rfl⟩,⟨_,rfl⟩,he,hh⟩
    exact ⟨q,hq,he,hh⟩
  · rintro ⟨q,hq,he,hh⟩
    exact ⟨q,deriv B q,B q,⟨hq,rfl⟩,⟨hq,rfl⟩,he,hh⟩

theorem graph_exp_iff (x y : ℝ) : exp x = y ↔
    PositiveExp x y ∨ PositiveExp (-x) y⁻¹ ∨ (x = 0 ∧ y = 1) := by
  rw [positive_exp_iff,positive_exp_iff,exp_neg,inv_inj]
  constructor
  · rintro rfl
    rcases lt_trichotomy 0 x with h|h|h
    · exact Or.inl ⟨h,rfl⟩
    · exact Or.inr (Or.inr ⟨h.symm,by rw [← h,exp_zero]⟩)
    · exact Or.inr (Or.inl ⟨neg_pos.mpr h,rfl⟩)
  · rintro (h|h|⟨rfl,rfl⟩)
    · exact h.2
    · exact h.2
    · exact exp_zero

variable {L : FirstOrder.Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {ι : Type} {x y : (ι → ℝ) → ℝ}

theorem positive_exp_def (hj : HasJ L A) (hx : A.DefinableFun L x) (hy : A.DefinableFun L y) :
    A.Definable L {s | PositiveExp (x s) (y s)} := by
  unfold PositiveExp
  apply both (DefinableFun.zero.lt hx)
  apply Definable.exists_real
  apply Definable.exists_real
  apply Definable.exists_real
  have hx' := hx.reindex (fun i => some (some (some i)))
  have hy' := hy.reindex (fun i => some (some (some i)))
  apply both (D_def hj (DefinableFun.proj L) (DefinableFun.proj L))
  apply both (B_def hj (DefinableFun.proj L) (DefinableFun.proj L))
  apply both ((two.mul (DefinableFun.proj L)).ofPred_eq hx')
  exact (hy'.mul (((two.mul (DefinableFun.proj L)).mul (DefinableFun.one.sub hx')).add
    ((DefinableFun.proj L).mul (hx'.pow 2)))).ofPred_eq (two.mul (DefinableFun.proj L))

omit [FieldDefs L A] in
theorem either {P Q : (ι → ℝ) → Prop}
    (hP : A.Definable L {x | P x}) (hQ : A.Definable L {x | Q x}) :
    A.Definable L {x | P x ∨ Q x} := hP.union hQ

theorem exp_def (hj : HasJ L A) (hx : A.DefinableFun L x) (hy : A.DefinableFun L y) :
    A.Definable L {s | exp (x s) = y s} := by
  simp_rw [graph_exp_iff]
  exact either (positive_exp_def hj hx hy) (either (positive_exp_def hj hx.neg hy.inv)
    (both (hx.ofPred_eq DefinableFun.zero) (hy.ofPred_eq DefinableFun.one)))

theorem exp_fun (hj : HasJ L A) (hx : A.DefinableFun L x) :
    A.DefinableFun L (fun s => exp (x s)) :=
  exp_def hj (hx.reindex some) (DefinableFun.proj L)

end FO

/-- The exponential assertion of Proposition 5.4. In particular A may be empty. -/
theorem exp_definable {L : FirstOrder.Language} [L.Structure ℝ] {A : Set ℝ}
    [FieldDefs L A] {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d)
    (hv : A.Definable L (VolumeLocus n d)) :
    A.Definable L {x : Fin 2 → ℝ | exp (x 0) = x 1} :=
  FO.exp_def (J_definable hn hd hv) (DefinableFun.proj L) (DefinableFun.proj L)

end HeineShephard.Interaction
