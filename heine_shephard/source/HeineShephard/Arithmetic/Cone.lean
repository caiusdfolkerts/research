module

public import HeineShephard.Arithmetic.PlanarMaps
public import HeineShephard.Arithmetic.Jumps

/-!
# A pair of extremal directions

Equality in the width triangle inequality picks out simultaneous
extremizers for the two boundary directions. Consequently the body lies
between the segment joining these extremizers and the parallelogram
having the same diagonal and the two prescribed edge slopes. This
containment argument works unchanged for points and segments.
-/

@[expose] public section
noncomputable section

open VolumePolynomials
open scoped Pointwise

namespace HeineShephard.Arithmetic.Six

@[simp] theorem digit_first : digit 0 = 1 := by norm_num [digit]
@[simp] theorem digit_last : digit 3 = 4 := by norm_num [digit]

def normal (a : Letter) : L2 := (4:ℝ) • xAxis - digit a • yAxis

@[simp] theorem normal_apply (a : Letter) (x : P2) :
    normal a x = 4*x.1 - digit a * x.2 := rfl

def W (K : K2) (a : Letter) : ℝ := breadth K (normal a)
def M (K : K2) : ℝ := (W K 0 + ht K)/4
def rise (K : K2) : P2 := (M K, ht K)
def Cone (K : K2) : Prop := W K 0 + W K 3 = 3 * ht K

theorem W_nonneg (K : K2) (a : Letter) : 0 ≤ W K a := breadth_nonneg _ _

theorem M_low (K : K2) : ht K / 4 ≤ M K := by
  unfold M
  linarith [W_nonneg K 0]

theorem M_high {K : K2} (hK : Cone K) : M K ≤ ht K := by
  unfold Cone at hK
  unfold M
  linarith [W_nonneg K 3]

theorem normal_gap (x : P2) : normal 0 x - normal 3 x = 3 * x.2 := by
  simp
  ring

theorem endpoints {K : K2} (hK : Cone K) :
    ∃ p ∈ K, ∃ q ∈ K, p-q = rise K ∧
      ∀ x ∈ K, 0 ≤ normal 0 (x-q) ∧ normal 0 (x-q) ≤ W K 0 ∧
        0 ≤ -normal 3 (x-q) ∧ -normal 3 (x-q) ≤ W K 3 := by
  obtain ⟨p,hp,q,hq,hpq⟩ := exists_breadth K yAxis
  change p.2 - q.2 = ht K at hpq
  have a : normal 0 p - normal 0 q ≤ W K 0 := sub_le_breadth _ _ hp hq
  have b : normal 3 q - normal 3 p ≤ W K 3 := sub_le_breadth _ _ hq hp
  unfold Cone at hK
  have ha : normal 0 p - normal 0 q = W K 0 := by
    linarith [normal_gap p, normal_gap q]
  have hb : normal 3 q - normal 3 p = W K 3 := by
    linarith [normal_gap p, normal_gap q]
  refine ⟨p,hp,q,hq,?_,?_⟩
  · apply Prod.ext
    · change p.1 - q.1 = (W K 0 + ht K) / 4
      simp only [normal_apply, digit_first] at ha
      linarith
    · exact hpq
  · intro x hx
    rw [map_sub, map_sub]
    have hx₁ : normal 0 p - normal 0 x ≤ W K 0 := sub_le_breadth _ _ hp hx
    have hx₂ : normal 3 x - normal 3 p ≤ W K 3 := sub_le_breadth _ _ hx hp
    have hx₃ : normal 3 q - normal 3 x ≤ W K 3 := sub_le_breadth _ _ hq hx
    exact ⟨by linarith, sub_le_breadth _ _ hx hq, by linarith, by linarith⟩

theorem rise_mem {K : K2} (hK : Cone K) : ∃ p ∈ K, ∃ q ∈ K, p-q = rise K := by
  obtain ⟨p,hp,q,hq,he,-⟩ := endpoints hK
  exact ⟨p,hp,q,hq,he⟩

theorem rise_le_breadth {K : K2} (hK : Cone K) (l : L2) :
    l (rise K) ≤ breadth K l := by
  obtain ⟨p,hp,q,hq,he⟩ := rise_mem hK
  rw [← he, map_sub]
  exact sub_le_breadth _ _ hp hq

theorem small_bar {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (v : P2) :
    (s-t/2) • v ∈ bar (t • v) := by
  rcases lt_or_eq_of_le (hs.trans hst) with ht|ht
  · apply bar_mem.mpr
    refine ⟨(s-t/2)/t, ⟨(le_div_iff₀ ht).mpr ?_, (div_le_iff₀ ht).mpr ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [smul_smul, div_mul_cancel₀ _ ht.ne']
  · subst t
    have h : s = 0 := by linarith
    exact bar_mem.mpr ⟨0, by constructor <;> norm_num, by simp [h]⟩

def leftEdge (K : K2) : P2 := (W K 3 / 3) • ((1/4,1) : P2)
def rightEdge (K : K2) : P2 := (W K 0 / 3) • ((1,1) : P2)

theorem edge_add {K : K2} (hK : Cone K) : leftEdge K + rightEdge K = rise K := by
  unfold Cone at hK
  ext <;> simp [leftEdge, rightEdge, rise, M] <;> linarith

theorem edge_enclosure {K : K2} (hK : Cone K) :
    ∃ v, (K : Set P2) ⊆ (translateBody v (bar (leftEdge K) + bar (rightEdge K)) : Set P2) := by
  obtain ⟨p,hp,q,hq,he,h⟩ := endpoints hK
  refine ⟨q + (1/2:ℝ) • (leftEdge K + rightEdge K), ?_⟩
  rw [coe_translateBody, ConvexBody.coe_add]
  intro x hx
  obtain ⟨h₀,h₀',h₃,h₃'⟩ := h x hx
  have hL := small_bar (s := -normal 3 (x-q)/3) (t := W K 3/3)
    (by linarith) (by linarith) (1/4,1)
  have hR := small_bar (s := normal 0 (x-q)/3) (t := W K 0/3)
    (by linarith) (by linarith) (1,1)
  refine ⟨_, Set.add_mem_add hL hR, ?_⟩
  dsimp only
  rw [vadd_eq_add]
  ext <;> simp [leftEdge, rightEdge] <;> ring

theorem polar_sandwich {K : K2} (hK : Cone K) (L : K2) :
    breadth L (detDir (rise K)) ≤ polar K L ∧
    polar K L ≤ breadth L (detDir (leftEdge K)) + breadth L (detDir (rightEdge K)) := by
  obtain ⟨p,hp,q,hq,he⟩ := rise_mem hK
  obtain ⟨v,hv⟩ := edge_enclosure hK
  constructor
  · rw [← he]
    exact polar_endpoint hp hq L
  · have h := polar_mono_left hv L
    rwa [polar_translate_left, polar_add_left, bar_polar, bar_polar] at h

end HeineShephard.Arithmetic.Six
