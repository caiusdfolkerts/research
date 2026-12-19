module

public import HeineShephard.Arithmetic.Cone

/-! Mixed areas for branch images with ordered slopes, by containment
between a diagonal and its enclosing parallelogram. -/

@[expose] public section
noncomputable section

open VolumePolynomials
open scoped Pointwise

namespace HeineShephard.Arithmetic.Six

theorem breadth_on_edges {K : K2} (hK : Cone K) (l : L2)
    (h₁ : 0 ≤ l (leftEdge K)) (h₂ : 0 ≤ l (rightEdge K)) :
    breadth K l = l (rise K) := by
  obtain ⟨v,hv⟩ := edge_enclosure hK
  apply le_antisymm _ (rise_le_breadth hK l)
  have hb : breadth K l ≤ breadth (translateBody v (bar (leftEdge K) + bar (rightEdge K))) l :=
    breadth_le _ _ fun _ hx _ hy => sub_le_breadth _ _ (hv hx) (hv hy)
  rw [breadth_translate, breadth_add, breadth_bar, breadth_bar, abs_of_nonneg h₁,
    abs_of_nonneg h₂, ← map_add, edge_add hK] at hb
  exact hb

theorem breadth_positive {K : K2} (hK : Cone K) (l : L2)
    (h : ∀ u : ℝ, 1/4 ≤ u → u ≤ 1 → 0 ≤ l (u, 1)) :
    breadth K l = l (rise K) := by
  apply breadth_on_edges hK
  · rw [leftEdge, map_smul, smul_eq_mul]
    exact mul_nonneg (div_nonneg (W_nonneg _ _) (by norm_num)) (h _ le_rfl (by norm_num))
  · rw [rightEdge, map_smul, smul_eq_mul]
    exact mul_nonneg (div_nonneg (W_nonneg _ _) (by norm_num)) (h _ (by norm_num) le_rfl)

theorem breadth_negative {K : K2} (hK : Cone K) (l : L2)
    (h : ∀ u : ℝ, 1/4 ≤ u → u ≤ 1 → l (u, 1) ≤ 0) :
    breadth K l = -l (rise K) := by
  have hh := breadth_positive hK (-l) (fun u hu hv => neg_nonneg.mpr (h _ hu hv))
  rwa [breadth_neg, neg_apply] at hh

theorem polar_upper_map {K : K2} (hK : Cone K) (L : K2) (f : P2 →L[ℝ] P2) :
    polar (mapBody f K) L ≤ breadth L (detDir (f (leftEdge K))) +
      breadth L (detDir (f (rightEdge K))) := by
  obtain ⟨v,hv⟩ := edge_enclosure hK
  have hsub : (mapBody f K : Set P2) ⊆
      (mapBody f (translateBody v (bar (leftEdge K) + bar (rightEdge K))) : Set P2) :=
    Set.image_mono hv
  have h := polar_mono_left hsub L
  rwa [mapBody_translate, mapBody_add, bar_map, bar_map, polar_translate_left,
    polar_add_left, bar_polar, bar_polar] at h

def Upright (v : P2) : Prop := v.2/4 ≤ v.1 ∧ v.1 ≤ v.2

theorem upright_left (K : K2) : Upright (leftEdge K) := by
  simp only [Upright, leftEdge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> linarith [W_nonneg K 3]

theorem upright_right (K : K2) : Upright (rightEdge K) := by
  simp only [Upright, rightEdge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> linarith [W_nonneg K 0]

abbrev image (a : Letter) (K : K2) : K2 := mapBody (branch a) K

theorem branch_tilt (a : Letter) : branch a = tilt (digit a) 5 := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem ht_image (a : Letter) (K : K2) : ht (image a K) = 5 * ht K := by
  rw [image, branch_tilt, ht_tilt, abs_of_pos (by norm_num : (0:ℝ)<5)]

theorem polar_same (a : Letter) (K L : K2) :
    polar (image a K) (image a L) = 5 * polar K L := by
  rw [image, image, branch_tilt, polar_tilt, abs_of_pos (by norm_num : (0:ℝ)<5)]

theorem ordered_breadth {a b : Letter} (hab : a < b)
    {K : K2} (hK : Cone K) {v : P2} (hv : Upright v) :
    breadth (image a K) (detDir (branch b v)) =
      detDir (branch b v) (branch a (rise K)) := by
  rw [image, breadth_map]
  apply breadth_positive hK
  intro u hu hu'
  simp only [ContinuousLinearMap.comp_apply, branch_apply, detDir_apply]
  have hpos : 0 ≤ v.2 := by linarith [hv.1,hv.2]
  have hadd := mul_le_mul_of_nonneg_right (digit_gap hab) hpos
  have hum := mul_le_mul_of_nonneg_left hu' hpos
  linarith [hv.1]

theorem polar_ordered {a b : Letter} (hab : a < b)
    {K L : K2} (hK : Cone K) (hL : Cone L) :
    polar (image a K) (image b L) =
      5 * ((digit b - digit a) * ht K * ht L + ht K * M L - ht L * M K) := by
  rw [polar_comm]
  have hdet : detDir (branch b (rise L)) (branch a (rise K)) =
      5 * ((digit b - digit a) * ht K * ht L + ht K * M L - ht L * M K) := by
    simp [rise]
    ring
  rw [← hdet]
  apply le_antisymm
  · have h := polar_upper_map hL (image a K) (branch b)
    rw [ordered_breadth hab hK (upright_left _), ordered_breadth hab hK (upright_right _)] at h
    apply h.trans
    rw [← edge_add hL, map_add]
    simp only [detDir_apply, Prod.fst_add, Prod.snd_add]
    exact le_of_eq (by ring)
  · obtain ⟨p,hp,q,hq,he⟩ := rise_mem hL
    have hp' : branch b p ∈ image b L := Set.mem_image_of_mem _ hp
    have hq' : branch b q ∈ image b L := Set.mem_image_of_mem _ hq
    have h := polar_endpoint hp' hq' (image a K)
    rw [← map_sub, he, ordered_breadth hab hK ⟨M_low _,M_high hL⟩] at h
    exact h

theorem W_image_eq (a : Letter) (K : K2) : W (image a K) a = W K a := by
  have h : (normal a).comp (branch a) = normal a := by
    apply ContinuousLinearMap.ext
    intro x
    simp
    ring
  rw [W, image, breadth_map, h, W]

theorem W_image_lt {a b : Letter} (hab : a < b) {K : K2} (hK : Cone K) :
    W (image b K) a = 4*M K + (4*digit b - 5*digit a) * ht K := by
  rw [W, image, breadth_map, breadth_positive hK]
  · simp [rise]; ring
  · intro u hu hu'
    simp only [ContinuousLinearMap.comp_apply, branch_apply, normal_apply]
    linarith [digit_gap hab, (digit_range a).2]

theorem W_image_gt {a b : Letter} (hab : b < a) {K : K2} (hK : Cone K) :
    W (image b K) a = -4*M K - (4*digit b - 5*digit a) * ht K := by
  rw [W, image, breadth_map, breadth_negative hK]
  · simp [rise]; ring
  · intro u hu hu'
    simp only [ContinuousLinearMap.comp_apply, branch_apply, normal_apply]
    linarith [digit_gap hab, (digit_range a).1]

end HeineShephard.Arithmetic.Six
