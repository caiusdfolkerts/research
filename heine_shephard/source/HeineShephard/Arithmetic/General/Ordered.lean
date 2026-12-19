module

public import HeineShephard.Arithmetic.General.Cone

/-! # Exact areas and widths on separated branches -/

@[expose] public section
noncomputable section
open VolumePolynomials
open scoped Pointwise

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

theorem breadth_on_edges {K : K2} (hK : Cone s K) (l : L2)
    (h₁ : 0 ≤ l (leftEdge s K)) (h₂ : 0 ≤ l (rightEdge s K)) :
    breadth K l = l (rise s K) := by
  obtain ⟨v,hv⟩ := edge_enclosure hK
  apply le_antisymm _ (rise_le_breadth hK l)
  have hb : breadth K l ≤ breadth (translateBody v (bar (leftEdge s K) + bar (rightEdge s K))) l :=
    breadth_le _ _ fun _ hx _ hy => sub_le_breadth _ _ (hv hx) (hv hy)
  rw [breadth_translate, breadth_add, breadth_bar, breadth_bar, abs_of_nonneg h₁,
    abs_of_nonneg h₂, ← map_add, edge_add hK] at hb
  exact hb

theorem breadth_positive {K : K2} (hK : Cone s K) (l : L2)
    (h : ∀ u : ℝ, 1/r s ≤ u → u ≤ 1 → 0 ≤ l (u, 1)) :
    breadth K l = l (rise s K) := by
  apply breadth_on_edges hK
  · rw [leftEdge, map_smul, smul_eq_mul]
    exact mul_nonneg (div_nonneg (W_nonneg _ _) (r_one s).le) (h _ le_rfl (inv_interval s))
  · rw [rightEdge, map_smul, smul_eq_mul]
    exact mul_nonneg (div_nonneg (W_nonneg _ _) (r_one s).le) (h _ (inv_interval s) le_rfl)

theorem breadth_negative {K : K2} (hK : Cone s K) (l : L2)
    (h : ∀ u : ℝ, 1/r s ≤ u → u ≤ 1 → l (u, 1) ≤ 0) :
    breadth K l = -l (rise s K) := by
  have hh := breadth_positive hK (-l) (fun u hu hv => neg_nonneg.mpr (h _ hu hv))
  rwa [breadth_neg, neg_apply] at hh

theorem polar_upper_map {K : K2} (hK : Cone s K) (L : K2) (f : P2 →L[ℝ] P2) :
    polar (mapBody f K) L ≤ breadth L (detDir (f (leftEdge s K))) +
      breadth L (detDir (f (rightEdge s K))) := by
  obtain ⟨v,hv⟩ := edge_enclosure hK
  have hsub : (mapBody f K : Set P2) ⊆
      (mapBody f (translateBody v (bar (leftEdge s K) + bar (rightEdge s K))) : Set P2) :=
    Set.image_mono hv
  have h := polar_mono_left hsub L
  rwa [mapBody_translate, mapBody_add, bar_map, bar_map, polar_translate_left,
    polar_add_left, bar_polar, bar_polar] at h

def Upright (v : P2) : Prop := 0 ≤ v.1 ∧ 0 ≤ v.2

theorem upright_left (K : K2) : Upright (leftEdge s K) := by
  simp only [Upright, leftEdge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,mul_one]
  have h := div_nonneg (W_nonneg K (last s)) (r_one s).le
  exact ⟨mul_nonneg h (one_div_pos.mpr (r_pos s)).le,h⟩

theorem upright_right (K : K2) : Upright (rightEdge s K) := by
  simp only [Upright, rightEdge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,mul_one]
  have h := div_nonneg (W_nonneg K (0 : Letter s)) (r_one s).le
  exact ⟨h,h⟩

abbrev image (a : Letter s) (K : K2) : K2 := mapBody (branch a) K

theorem branch_tilt (a : Letter s) : branch a = tilt (digit a) (q s) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem ht_image (a : Letter s) (K : K2) : ht (image a K) = q s * ht K := by
  rw [image, branch_tilt, ht_tilt, abs_of_pos (q_pos s)]

theorem polar_same (a : Letter s) (K L : K2) :
    polar (image a K) (image a L) = q s * polar K L := by
  rw [image, image, branch_tilt, polar_tilt, abs_of_pos (q_pos s)]

theorem ordered_breadth {a b : Letter s} (hab : a < b)
    {K : K2} (hK : Cone s K) {v : P2} (hv : Upright v) :
    breadth (image a K) (detDir (branch b v)) =
      detDir (branch b v) (branch a (rise s K)) := by
  rw [image, breadth_map]
  apply breadth_positive hK
  intro u hu hu'
  simp only [ContinuousLinearMap.comp_apply, branch_apply, detDir_apply]
  have hadd := mul_le_mul_of_nonneg_right (digit_gap hab) hv.2
  have hum := mul_le_mul_of_nonneg_left hu' hv.2
  have h : 0 ≤ v.1 + digit b * v.2 - v.2 * (u + digit a) := by linarith [hv.1]
  linarith [mul_nonneg (q_pos s).le h]

theorem polar_ordered {a b : Letter s} (hab : a < b)
    {K L : K2} (hK : Cone s K) (hL : Cone s L) :
    polar (image a K) (image b L) =
      q s * ((digit b - digit a) * ht K * ht L + ht K * M s L - ht L * M s K) := by
  rw [polar_comm]
  have hdet : detDir (branch b (rise s L)) (branch a (rise s K)) =
      q s * ((digit b - digit a) * ht K * ht L + ht K * M s L - ht L * M s K) := by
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
    rw [← map_sub, he, ordered_breadth hab hK ⟨(div_nonneg (ht_nonneg _) (r_pos s).le).trans (M_low _), ht_nonneg _⟩] at h
    exact h

theorem W_image_eq (a : Letter s) (K : K2) : W (image a K) a = W K a := by
  have h : (normal a).comp (branch a) = normal a := by
    apply ContinuousLinearMap.ext
    intro x
    simp [q]
    ring
  rw [W, image, breadth_map, h, W]

theorem W_image_lt {a b : Letter s} (hab : a < b) {K : K2} (hK : Cone s K) :
    W (image b K) a = r s*M s K + (r s*digit b - q s*digit a) * ht K := by
  rw [W, image, breadth_map, breadth_positive hK]
  · simp [rise]; ring
  · intro u hu hu'
    simp only [ContinuousLinearMap.comp_apply, branch_apply, normal_apply]
    rw [q]
    have h := mul_le_mul_of_nonneg_left (digit_gap hab) (r_pos s).le
    have h' := mul_nonneg (r_pos s).le ((one_div_pos.mpr (r_pos s)).le.trans hu)
    linarith [(digit_range a).2]

theorem W_image_gt {a b : Letter s} (hab : b < a) {K : K2} (hK : Cone s K) :
    W (image b K) a = -r s*M s K - (r s*digit b - q s*digit a) * ht K := by
  rw [W, image, breadth_map, breadth_negative hK]
  · simp [rise]; ring
  · intro u hu hu'
    simp only [ContinuousLinearMap.comp_apply, branch_apply, normal_apply]
    rw [q]
    have h := mul_le_mul_of_nonneg_left (digit_gap hab) (r_pos s).le
    have h' := mul_le_mul_of_nonneg_left hu' (r_pos s).le
    linarith [(digit_range a).1]

end HeineShephard.Arithmetic.General
