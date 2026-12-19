module

public import HeineShephard.Planar.Normalize
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Compactification of finite edge codes -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace HeineShephard.Planar

variable {n k s t : ℕ} {B : Mat n}

private theorem min_abs_zero (x y u v : ℝ) (h : min (x*u) (y*v) = 0) :
    0 = min (|x| * |v|) (|y| * |u|) := by
  apply le_antisymm
  · exact le_min (by positivity) (by positivity)
  · rcases min_choice (x*u) (y*v) with he | he
    · rcases mul_eq_zero.mp (he.symm.trans h) with rfl | rfl
      · exact (min_le_left _ _).trans (by simp)
      · exact (min_le_right _ _).trans (by simp)
    · rcases mul_eq_zero.mp (he.symm.trans h) with rfl | rfl
      · exact (min_le_right _ _).trans (by simp)
      · exact (min_le_left _ _).trans (by simp)

theorem continuous_overlap {X : Type*} [TopologicalSpace X]
    {f g : X → Point} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => overlap (f x) (g x)) := by
  have h := Continuous.if_le
    (continuous_const (y := (0 : ℝ)))
    ((hf.fst.abs.mul hg.snd.abs).min (hf.snd.abs.mul hg.fst.abs))
    ((hf.fst.mul hg.fst).min (hf.snd.mul hg.snd))
    (continuous_const (y := (0 : ℝ)))
    (fun x => min_abs_zero (f x).1 (f x).2 (g x).1 (g x).2)
  simpa only [overlap, ← lt_min_iff, ← not_lt, ite_not, Pi.mul_apply] using h

variable {ι : Type*} [Fintype ι]

theorem continuous_edgeMatrix : Continuous (edgeMatrix (ι := ι) (n := n)) := by
  apply continuous_matrix
  intro i j
  have hc (a : Fin n) (u : ι) : Continuous (fun e : Code n ι => e a u) :=
    continuous_apply_apply a u
  simp only [edgeMatrix_apply]
  apply Continuous.div_const
  apply Continuous.sub
  · exact ((continuous_finsetSum _ (fun u _ => (hc i u).fst.abs)).mul
      (continuous_finsetSum _ (fun u _ => (hc j u).snd.abs))).add
        ((continuous_finsetSum _ (fun u _ => (hc i u).snd.abs)).mul
          (continuous_finsetSum _ (fun u _ => (hc j u).fst.abs)))
  · exact continuous_const.mul (continuous_finsetSum _ fun u _ =>
      continuous_finsetSum _ fun v _ => continuous_overlap (hc i u) (hc j v))

theorem isClosed_balanced : IsClosed {e : Code n ι | Balanced e} := by
  have hc (a : Fin n) (u : ι) : Continuous (fun e : Code n ι => e a u) :=
    continuous_apply_apply a u
  simp only [Balanced, Set.ofPred_forall, Set.ofPred_and]
  apply isClosed_iInter
  intro i
  exact (isClosed_eq (continuous_finsetSum _ (fun u _ => (hc i u).fst)) continuous_const).inter
    (isClosed_eq (continuous_finsetSum _ (fun u _ => (hc i u).snd)) continuous_const)

theorem continuous_mass : Continuous (mass (n := n)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_id.matrix_elem i j

/-- Bounded finite edge codes. No slope ordering is required at the limit.
A limiting edge is allowed to be vertical. -/
def codeBox (n : ℕ) (ι : Type*) (C : ℝ) : Set (Code n ι) :=
  Set.Icc (fun _ _ => (-1, -C)) (fun _ _ => (1, C))

def window (n : ℕ) (C : ℝ) : Set (Mat n) :=
  ⋃ s : Fin (N n + 1), ⋃ t : Fin (N n + 1),
    edgeMatrix '' (codeBox n (Slots s.val t.val) C ∩ {e | Balanced e})

theorem isCompact_window (n : ℕ) (C : ℝ) : IsCompact (window n C) := by
  apply isCompact_iUnion
  intro s
  apply isCompact_iUnion
  intro t
  exact (isCompact_Icc.inter_right isClosed_balanced).image continuous_edgeMatrix

private theorem zero_balanced : Balanced (0 : Code n ι) := by simp [Balanced]

private theorem zero_matrix : edgeMatrix (0 : Code n ι) = 0 := by
  ext i j
  simp [edgeMatrix_apply, overlap]

theorem Boundary.mem_window (P : Boundary B s t) {C : ℝ} (hC : 4 * mass B ≤ C) :
    B ∈ window n C := by
  by_cases h : B = 0
  · subst B
    have hC0 : 0 ≤ C := by simpa [mass] using hC
    refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨0, 0, ⟨?_, ?_⟩, ?_⟩⟩
    · constructor
      · intro i u
        exact ⟨by norm_num, neg_nonpos.mpr hC0⟩
      · intro i u
        exact ⟨zero_le_one, hC0⟩
    · exact zero_balanced
    · exact zero_matrix
  obtain ⟨_, _, ⟨D⟩⟩ := P.states
  obtain ⟨l, hl, ⟨D'⟩⟩ := D.compress h
  have hle : l ≤ N n := hl.trans (N_mono (by simpa using B.rank_le_card_width))
  obtain ⟨a, b, hab, ⟨Q⟩⟩ := D'.boundary
  obtain ⟨e, he, hB, he'⟩ := Q.bounded_edges h
  refine Set.mem_iUnion.mpr ⟨⟨a, by omega⟩, Set.mem_iUnion.mpr
    ⟨⟨b, by omega⟩, e, ⟨?_, he⟩, hB⟩⟩
  constructor
  · intro i u
    exact ⟨(abs_le.mp (he' i u).1).1, (abs_le.mp ((he' i u).2.trans hC)).1⟩
  · intro i u
    exact ⟨(abs_le.mp (he' i u).1).2, (abs_le.mp ((he' i u).2.trans hC)).2⟩

end HeineShephard.Planar
