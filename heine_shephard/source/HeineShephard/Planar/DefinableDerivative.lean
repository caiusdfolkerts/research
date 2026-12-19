module

public import HeineShephard.Planar.BoxInverse
public import HeineShephard.Planar.DefinableLimit

/-! The graph of B and of its first derivative on the open interval of definition. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace HeineShephard.Interaction

namespace FO

def JGraph (e f z : ℝ) := e ∈ Ioo (0:ℝ) 2 ∧ f ∈ Ioo (0:ℝ) 2 ∧ J e f = z

def BGraph (q z : ℝ) := q ∈ Ioo (0:ℝ) 1 ∧ B q = z

def DGraph (q z : ℝ) := q ∈ Ioo (0:ℝ) 1 ∧ deriv B q = z

theorem B_iff (q y : ℝ) :
    BGraph q y ↔ q ∈ Ioo (0:ℝ) 1 ∧
      Near (fun η z => ∃ u, JGraph q η u ∧ u / η = z) y := by
  apply and_congr_right
  intro hq
  refine near_iff ?_ (B_limit hq)
  have hq' : q ∈ Ioo (0:ℝ) 2 := ⟨hq.1,by linarith [hq.2]⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 2 by norm_num))] with η hη hη'
  have hη'' : η ∈ Ioo (0:ℝ) 2 := ⟨hη,hη'⟩
  intro z
  simp only [JGraph,hq',hη'',true_and]
  exact ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩

theorem D_iff (q y : ℝ) :
    DGraph q y ↔ q ∈ Ioo (0:ℝ) 1 ∧
      Near (fun t z => ∃ u v, BGraph (q+t) u ∧ BGraph q v ∧ (u-v)/t = z) y := by
  apply and_congr_right
  intro hq
  have hd : Tendsto (fun t => (B (q+t) - B q)/t) (𝓝[>] 0) (𝓝 (deriv B q)) := by
    rw [(B_deriv hq).deriv]
    simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using (B_deriv hq).tendsto_slope_zero_right
  refine near_iff ?_ hd
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr hq.2))] with t ht ht'
  have ht'' : q+t ∈ Ioo (0:ℝ) 1 := ⟨add_pos hq.1 ht,by linarith⟩
  intro z
  simp only [BGraph,ht'',hq,true_and]
  exact ⟨by rintro ⟨_,_,rfl,rfl,h⟩; exact h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

variable {L : FirstOrder.Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {ι : Type} {e f z : (ι → ℝ) → ℝ}

abbrev HasJ (L : FirstOrder.Language) [L.Structure ℝ] (A : Set ℝ) :=
  A.Definable L {x : Fin 3 → ℝ | JGraph (x 0) (x 1) (x 2)}

omit [FieldDefs L A] in
theorem J_args (hj : HasJ L A) (he : A.DefinableFun L e)
    (hf : A.DefinableFun L f) (hz : A.DefinableFun L z) :
    A.Definable L {x | JGraph (e x) (f x) (z x)} := by
  have h : A.DefinableMap L (fun x => ![e x,f x,z x]) := by
    intro i
    fin_cases i
    · exact he
    · exact hf
    · exact hz
  exact hj.preimage_map h

theorem B_def (hj : HasJ L A) (he : A.DefinableFun L e) (hz : A.DefinableFun L z) :
    A.Definable L {x | BGraph (e x) (z x)} := by
  simp_rw [B_iff]
  apply both (Ioo_def DefinableFun.zero DefinableFun.one he)
  refine near_def ?_ hz
  intro κ g t u ht hu
  apply Definable.exists_real
  apply both (J_args hj (he.reindex (fun i => some (g i))) (ht.reindex some) (DefinableFun.proj L))
  exact ((DefinableFun.proj L).div (ht.reindex some)).ofPred_eq (hu.reindex some)

theorem D_def (hj : HasJ L A) (he : A.DefinableFun L e) (hz : A.DefinableFun L z) :
    A.Definable L {x | DGraph (e x) (z x)} := by
  simp_rw [D_iff]
  apply both (Ioo_def DefinableFun.zero DefinableFun.one he)
  refine near_def ?_ hz
  intro κ g t u ht hu
  apply Definable.exists_real
  apply Definable.exists_real
  have he' := he.reindex (fun i => some (some (g i)))
  have ht' := ht.reindex (fun i => some (some i))
  apply both (B_def hj (he'.add ht') (DefinableFun.proj L))
  apply both (B_def hj he' (DefinableFun.proj L))
  exact (((DefinableFun.proj L).sub (DefinableFun.proj L)).div ht').ofPred_eq
    (hu.reindex (fun i => some (some i)))

end FO
end HeineShephard.Interaction
