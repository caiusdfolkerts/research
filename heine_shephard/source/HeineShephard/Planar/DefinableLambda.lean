module

public import HeineShephard.Planar.ScalingLimit
public import HeineShephard.Planar.DefinableExp

/-! The two-variable convolution value and its specialization λ are definable without extra parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

open Real

namespace FO

def ScalingGraph (a b t z : ℝ) : Prop :=
  ∃ u, JGraph (exp (-a*t⁻¹)) (exp (-b*t⁻¹)) u ∧
    u / (exp (-a*t⁻¹) * exp (-b*t⁻¹) * t⁻¹) = z

theorem Λ_iff (a b y : ℝ) :
    (0 < a ∧ 0 < b ∧ Λ a b = y) ↔
    (0 < a ∧ 0 < b ∧ Near (ScalingGraph a b) (y / 4)) := by
  apply and_congr_right
  intro ha
  apply and_congr_right
  intro hb
  have he : Λ a b = y ↔ Λ a b / 4 = y / 4 := by constructor <;> intro h <;> linarith
  rw [he]
  refine near_iff ?_ ((scaling_exp_limit ha hb).comp tendsto_inv_nhdsGT_zero)
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro z
  have hp : 0 < t⁻¹ := inv_pos.mpr ht
  simp only [ScalingGraph,JGraph,exp_energy_range ha hp,exp_energy_range hb hp,
    true_and,Function.comp_apply]
  exact ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩

variable {L : FirstOrder.Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {ι : Type} {a b t z : (ι → ℝ) → ℝ}

theorem scaling_def (hj : HasJ L A) (ha : A.DefinableFun L a) (hb : A.DefinableFun L b)
    (ht : A.DefinableFun L t) (hz : A.DefinableFun L z) :
    A.Definable L {s | ScalingGraph (a s) (b s) (t s) (z s)} := by
  unfold ScalingGraph
  apply Definable.exists_real
  have hu := (exp_fun hj (ha.neg.mul ht.inv)).reindex some
  have hv := (exp_fun hj (hb.neg.mul ht.inv)).reindex some
  apply both (J_args hj hu hv (DefinableFun.proj L))
  exact ((DefinableFun.proj L).div ((hu.mul hv).mul (ht.inv.reindex some))).ofPred_eq
    (hz.reindex some)

theorem Λ_def (hj : HasJ L A) (ha : A.DefinableFun L a) (hb : A.DefinableFun L b)
    (hz : A.DefinableFun L z) :
    A.Definable L {s | 0 < a s ∧ 0 < b s ∧ Λ (a s) (b s) = z s} := by
  have four : A.DefinableFun L (fun _ : ι → ℝ => (4:ℝ)) := by
    simpa using DefinableFun.nat (ι := ι) (L := L) (A := A) 4
  simp_rw [Λ_iff]
  apply both (DefinableFun.zero.lt ha)
  apply both (DefinableFun.zero.lt hb)
  refine near_def ?_ (hz.div four)
  exact fun g _ _ ht hu => scaling_def hj (ha.reindex g) (hb.reindex g) ht hu

end FO

variable {L : FirstOrder.Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {n d : ℕ}

/-- The definability conclusion of Proposition 5.3. Proposition 5.4 supplies
the exponential function already, so it need not be assumed as additional data. -/
theorem Λ_definable (hn : 3 ≤ n) (hd : 3 ≤ d) (hv : A.Definable L (VolumeLocus n d)) :
    A.Definable L {x : Fin 3 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ Λ (x 0) (x 1) = x 2} :=
  FO.Λ_def (J_definable hn hd hv) (DefinableFun.proj L) (DefinableFun.proj L)
    (DefinableFun.proj L)

/-- Proposition 5.4, the parameter-free graph of the function r ↦ Λ(r,1). -/
theorem lam_definable (hn : 3 ≤ n) (hd : 3 ≤ d) (hv : A.Definable L (VolumeLocus n d)) :
    A.Definable L {x : Fin 2 → ℝ | 0 < x 0 ∧ lam (x 0) = x 1} := by
  have h : A.Definable L {x : Fin 2 → ℝ | 0 < x 0 ∧ (0:ℝ) < 1 ∧ Λ (x 0) 1 = x 1} :=
    FO.Λ_def (J_definable hn hd hv) (DefinableFun.proj L) DefinableFun.one
      (DefinableFun.proj L)
  simpa only [lam,zero_lt_one,true_and] using h

end HeineShephard.Interaction
