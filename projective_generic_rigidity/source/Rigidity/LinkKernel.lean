module
public import Rigidity.LinkInduction

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

omit [Fintype V] in
theorem third_rank (i : Link S) (U : Link i.val) (W : Link U.val) :
    rank W.val = rank S + 3 := by rw [W.property.2,U.property.2,i.property.2]

theorem twice_cut (i : Link S) (U : Link i.val) (W : Link U.val)
    (x : Link S → ℝ) (t : Space d) (hi : x i = ⟪b i,t⟫)
    (hn : ∀ R : Link i.val, R.val ≤ W.val → x (other i R) = ⟪b (other i R),t⟫) :
    cut U (cut i x) W = ⟪b W,t⟫ := by
  have eq (R : Link i.val) (le : R.val ≤ W.val) : cut i x R = ⟪b R,t⟫ := by
    rw [cut,hi,hn R le,pair_upper]
  rw [cut,eq _ (other_le U W),eq _ W.property.1,pair_upper U W]

theorem star_rep (x : Link S → ℝ) (i : Link S)
    (ht : ∃ t : Space d, ∀ U, cut i x U = ⟪b U,t⟫) :
    ∃ t ∈ tangent S, x i = ⟪b i,t⟫ ∧
      ∀ U : Link i.val, x (other i U) = ⟪b (other i U),t⟫ := by
  obtain ⟨v,hv⟩ := ht
  obtain ⟨z,hz,t,ht,e⟩ := split_tangent (origin_le S) (show v ∈ tangent P.origin by simp)
  let y := t + (x i - ⟪b i,t⟫) • b i
  have hi : x i = ⟪b i,y⟫ := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,b_unit,mul_one,add_sub_cancel]
  refine ⟨y,(tangent S).add_mem ht ((tangent S).smul_mem _ (b_tan i)),hi,fun U => ?_⟩
  have hu : cut i x U = ⟪b U,y⟫ := by
    unfold y
    rw [hv,e,inner_add_right,real_inner_comm z,perp hz.2 (upper_mem i U),zero_add,
      inner_add_right,real_inner_smul_right,real_inner_comm (b i),upper_orth,mul_zero,add_zero]
  rw [pair_other,← hi,← hu,cut,mul_div_cancel₀ _ (sine_pos i U).ne',add_sub_cancel]

theorem agree_across (x : Link S → ℝ) (sec : SectionLinear x)
    (t : Link S → Space d) (ht : ∀ i, t i ∈ tangent S)
    (hi : ∀ i, x i = ⟪b i,t i⟫)
    (hn : ∀ i (U : Link i.val), x (other i U) = ⟪b (other i U),t i⟫)
    (i : Link S) (U : Link i.val) : t i = t (other i U) := by
  let j := other i U
  have ij : ⟪b i,t i - t j⟫ = 0 := by
    have e := hn (other i U) (back i U)
    rw [other_back] at e
    rw [inner_sub_right,← hi,sub_eq_zero]
    exact e
  have jj : ⟪b j,t i - t j⟫ = 0 := by
    rw [inner_sub_right,← hi,sub_eq_zero]
    exact (hn i U).symm
  have htU : t i - t j ∈ tangent U.val := by
    have ht' := (step_tangent i ((tangent S).sub_mem (ht i) (ht j))).mpr ij
    apply (step_tangent U ht').mpr
    rw [pair_upper i U,ij,mul_zero,sub_zero]
    change ⟪b j,t i - t j⟫ / _ = _
    rw [jj,zero_div]
  apply sub_eq_zero.mp
  apply link_total htU
  intro W
  obtain ⟨y,hy⟩ := sec W.val (i.property.1.trans (U.property.1.trans W.property.1))
    (third_rank i U W)
  have both (k : Link S) (R : Link k.val) (T : Link R.val) (e : T.val = W.val) :
      ⟪b T,t k⟫ = ⟪b T,y⟫ := by
    rw [← twice_cut k R T x _ (hi k) (fun A _ => hn k A)]
    apply twice_cut
    · exact hy k (e ▸ R.property.1.trans T.property.1)
    · intro A le
      exact hy _ (e ▸ (other_le k A).trans le)
  rw [inner_sub_right,sub_eq_zero]
  exact (both i U W rfl).trans (both (other i U) (back i U) W rfl).symm

theorem kernel_linear (hd : 3 ≤ dim S) (ih : ∀ i : Link S, Signature i.val)
    (cmp : Comparison S) (x : Link S → ℝ) (ker : ∀ i, H x i = 0) :
    ∃ t : Space d, ∀ i, x i = ⟪b i,t⟫ := by
  obtain ⟨sec,low⟩ := cut_kernel hd ih cmp x ker
  choose t ht hi hn using fun i => star_rep x i (low i)
  obtain ⟨r⟩ := link_nonempty (show 0 < dim S by omega)
  have e (i : Link S) : t i = t r :=
    propagate (S := S) (by omega) (D := fun _ => True) (.inl (fun _ => trivial))
      (fun j => t j = t r) ⟨r,trivial,rfl⟩
      (fun j _ hj U _ => (agree_across x sec t ht hi hn j U).symm.trans hj) i trivial
  exact ⟨t r,fun i => (hi i).trans (congrArg (fun y => ⟪b i,y⟫) (e i))⟩

theorem signature_step (hd : 3 ≤ dim S) (ih : ∀ i : Link S, Signature i.val)
    (cmp : Comparison S) : Signature S := by
  have d2 : 2 ≤ dim S := by omega
  apply signature_of_graph d2 ((graph d2).neg_of_bochner (graph_bochner hd ih cmp))
  intro x ker
  have z (i : Link S) : H (scale x) i = 0 := by
    have e := ker i
    rw [graph_apply] at e
    exact (mul_eq_zero.mp e).resolve_left (height_pos i).ne'
  obtain ⟨t,ht⟩ := kernel_linear hd ih cmp _ z
  exact ⟨t,fun i => mul_left_cancel₀ (height_pos i).ne' ((ht i).trans (height_pair i t).symm)⟩

end ProjectiveRigidity.Polytope
