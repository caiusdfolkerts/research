module
public import Rigidity.LinkPolygon

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

def quad (x : Link S → ℝ) := ∑ i, H x i * x i

theorem quad_sub (x y : Link S → ℝ) (c : ℝ) :
    quad (fun i => x i - c * y i) =
      quad x - 2 * c * (∑ i, H x i * y i) + c ^ 2 * quad y := by
  have eq (i : Link S) :
      H (fun i => x i - c * y i) i * (x i - c * y i) =
        H x i * x i - c * (H x i * y i) - c * (H y i * x i) + c ^ 2 * (H y i * y i) := by
    rw [H_sub,H_smul]
    ring
  simp only [quad,eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,H_symm y x]
  ring

theorem height_pair_cut (x : Link S → ℝ) (i : Link S) :
    (∑ U, H height U * cut i x U) = ((dim S : ℝ) - 2) * H x i := by
  rw [← H_cut_pair i x,H_symm (cut i x)]
  simp only [H_cut_height]

theorem cut_quad_height (i : Link S) :
    quad (cut i height) = ((dim S : ℝ) - 2) * H height i := H_cut_pair i height

theorem cut_centered (hd : 2 ≤ dim S) (x : Link S → ℝ) (i : Link S) :
    (∑ U, H height U *
      (cut i x U - H x i / H height i * cut i height U)) = 0 := by
  have pos := H_height_pos hd i
  simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (H height _) (H x i / H height i),
    ← Finset.mul_sum,height_pair_cut]
  field_simp
  ring

theorem cut_bound (hd : 2 ≤ dim S) (x : Link S → ℝ) (i : Link S) (sig : Signature i.val) :
    quad (cut i x) ≤ ((dim S : ℝ) - 2) * ((H x i)^2 / H height i) := by
  have e := (sig _ (cut_centered hd x i)).1
  change quad _ ≤ 0 at e
  rw [quad_sub (cut i x) (cut i height),H_cut_pair,cut_quad_height] at e
  apply sub_nonpos.mp
  apply le_trans _ e
  apply le_of_eq
  have := H_height_pos hd i
  field_simp
  ring

def localSum (x : Link S → ℝ) := ∑ i, height i * quad (cut i x)

/-- A support assignment is linear on every rank-three interval. -/
def SectionLinear (x : Link S → ℝ) : Prop :=
  ∀ W : P.Face, S ≤ W → rank W = rank S + 3 →
    ∃ t : Space d, ∀ i : Link S, i.val ≤ W → x i = ⟪b i,t⟫

/-- Comparison of the local quadratic forms with the global form.
The extra term from a nonsimplicial two-face has a sign. -/
def Comparison (S : P.Face) : Prop :=
  ∀ x : Link S → ℝ, ((dim S : ℝ) - 2) * quad x ≤ localSum x ∧
    (((dim S : ℝ) - 2) * quad x = localSum x → SectionLinear x)

theorem graph_bochner (hd : 3 ≤ dim S) (ih : ∀ i : Link S, Signature i.val)
    (cmp : Comparison S) : (graph (show 2 ≤ dim S by omega)).Bochner := by
  intro f
  have d2 : 2 ≤ dim S := by omega
  have pos : 0 < (dim S : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < dim S from hd))
  apply le_of_mul_le_mul_left _ pos
  rw [graph_Q,← quad,Finset.mul_sum]
  apply le_trans (cmp (scale f)).1
  unfold localSum
  refine Finset.sum_le_sum fun i _ => ?_
  apply (mul_le_mul_of_nonneg_left (cut_bound d2 (scale f) i (ih i)) (height_pos i).le).trans_eq
  rw [graph_apply]
  change _ = _ * ((_ : ℝ)^2 / (height i * H height i))
  have := height_pos i
  have := H_height_pos d2 i
  field_simp

theorem cut_kernel (hd : 3 ≤ dim S) (ih : ∀ i : Link S, Signature i.val)
    (cmp : Comparison S) (x : Link S → ℝ) (ker : ∀ i, H x i = 0) :
    SectionLinear x ∧ ∀ i : Link S, ∃ t : Space d, ∀ U, cut i x U = ⟪b U,t⟫ := by
  have z : ((dim S : ℝ) - 2) * quad x = 0 := by
    simp only [quad,ker,zero_mul,Finset.sum_const_zero,mul_zero]
  have np (i : Link S) : height i * quad (cut i x) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (height_pos i).le
    simpa only [ker,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero] using
      cut_bound (by omega) x i (ih i)
  have le : 0 ≤ localSum x := z ▸ (cmp x).1
  have eq : localSum x = 0 := le_antisymm (Finset.sum_nonpos (fun i _ => np i)) le
  refine ⟨(cmp x).2 (z.trans eq.symm),fun i => ?_⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => np j)).mp eq i (Finset.mem_univ _)
  exact (ih i (cut i x) (by rw [height_pair_cut,ker,mul_zero])).2
    ((mul_eq_zero.mp hi).resolve_left (height_pos i).ne')

end ProjectiveRigidity.Polytope
