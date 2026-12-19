module

public import HeineShephard.Arithmetic.Placement
public import HeineShephard.Arithmetic.CommonFrame

/-! Zero triples within the two groups and one positive cross triple
force a common-line frame in three dimensions. -/

@[expose] public section
noncomputable section

open Module VolumePolynomials VolumePolynomials.Holonomy MeasureTheory

namespace HeineShephard.Arithmetic

def unbox : (ℝ × Space 1 × Space 1) ≃ₗ[ℝ] P3 where
  toFun x := ![x.1, x.2.1 0, x.2.2 0]
  invFun y := (y 0, (fun _ => y 1), (fun _ => y 2))
  left_inv x := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv y := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

theorem Bplane_of_range {K : K3} (h : ∀ x ∈ K, x 1 = 0) :
    ∃ B : K2, K = Bplane B := by
  refine ⟨mapBody (along 1 0) K, ?_⟩
  rw [Bplane, mapBody_comp]
  apply ConvexBody.ext
  rw [coe_mapBody]
  symm
  have he (x : P3) (hx : x ∈ K) : embedXZ (along 1 0 x) = x := by
    ext i
    fin_cases i <;> simp [embedXZ, along_y, h x hx]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change embedXZ (along 1 0 x) ∈ K
    rwa [he x hx]
  · exact fun x hx => ⟨x,hx,he x hx⟩

theorem Cplane_of_range {K : K3} (h : ∀ x ∈ K, x 2 = 0) :
    ∃ C : K2, K = Cplane C := by
  refine ⟨mapBody (along 2 0) K, ?_⟩
  rw [Cplane, mapBody_comp]
  apply ConvexBody.ext
  rw [coe_mapBody]
  symm
  have he (x : P3) (hx : x ∈ K) : embedXY (along 2 0 x) = x := by
    ext i
    fin_cases i <;> simp [embedXY, along_z, h x hx]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change embedXY (along 2 0 x) ∈ K
    rwa [he x hx]
  · exact fun x hx => ⟨x,hx,he x hx⟩

variable {σ : Type} [Fintype σ]

theorem group_rank {K : σ → K3} (h₀ : ∀ i, (0 : P3) ∈ K i)
    (h : ∀ i j k, triple (K i) (K j) (K k) = 0) :
    finrank ℝ (linearHull (∑ i, K i)) ≤ 2 := by
  have hv : triple (∑ i, K i) (∑ i, K i) (∑ i, K i) = 0 := by
    simp only [triple_sum₁, triple_sum₂, triple_sum₃, h, Finset.sum_const_zero]
  rw [triple_diag dim3] at hv
  have hz : bodyVolume (∑ i, K i) = 0 := (mul_eq_zero.mp hv).resolve_left (by norm_num)
  have hn := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_sum_body _ h₀)).mp hz
  have hh := Submodule.finrank_lt hn
  rw [dim3] at hh
  exact Nat.le_of_lt_succ hh

theorem sum_full {K L : K3} (h : 0 < triple K K L) :
    0 < bodyVolume (K+L) := by
  have ht : 0 < triple (K+L) (K+L) (K+L) := by
    rw [triple_add₁, triple_add₂ K, triple_add₃ K K]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (triple_nonneg _ _ _) h)
        (triple_nonneg _ _ _)) (triple_nonneg _ _ _)
  rw [triple_diag dim3] at ht
  exact pos_of_mul_pos_right ht (by norm_num)

theorem group_frame {B C : σ → K3} (hB : ∀ i, (0 : P3) ∈ B i)
    (hC : ∀ i, (0 : P3) ∈ C i)
    (hBB : ∀ i j k, triple (B i) (B j) (B k) = 0)
    (hCC : ∀ i j k, triple (C i) (C j) (C k) = 0)
    {a : σ} (hp : 0 < triple (B a) (B a) (C a)) :
    ∃ T : P3 ≃L[ℝ] P3, (∀ i, ∀ x ∈ B i, T x 1 = 0) ∧
      (∀ i, ∀ x ∈ C i, T x 2 = 0) := by
  have hfull := (bodyVolume_pos_iff_linearHull_eq_top
    (zero_mem_body_add (hB a) (hC a))).mp (sum_full hp)
  rw [linearHull_add (hB a) (hC a)] at hfull
  have ht : linearHull (∑ i, B i) ⊔ linearHull (∑ i, C i) = ⊤ := by
    apply top_unique
    rw [← hfull]
    exact sup_le_sup (linearHull_mono (body_le_sum_of_zero_mem B hB a))
      (linearHull_mono (body_le_sum_of_zero_mem C hC a))
  obtain ⟨T,hT,hU⟩ := common_frame (d := 1) (k := 1) dim3 _ _
    (group_rank hC hCC) (group_rank hB hBB) ht
  refine ⟨T.trans unbox.toContinuousLinearEquiv, ?_, ?_⟩
  · intro i x hx
    exact congrFun (hU x (mem_linearHull (body_le_sum_of_zero_mem B hB i hx))) 0
  · intro i x hx
    exact congrFun (hT x (mem_linearHull (body_le_sum_of_zero_mem C hC i hx))) 0

end HeineShephard.Arithmetic
