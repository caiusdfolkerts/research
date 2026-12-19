module

public import HeineShephard.Arithmetic.General.Jumps
public import HeineShephard.Arithmetic.PlanarMaps

/-! # Common extremizers and the sharp enclosing parallelogram for slopes in [1/r,1] -/

@[expose] public section
noncomputable section
open VolumePolynomials
open scoped Pointwise

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

def normal (a : Letter s) : L2 := r s • xAxis - digit a • yAxis

@[simp] theorem normal_apply (a : Letter s) (x : P2) :
    normal a x = r s*x.1 - digit a * x.2 := rfl

def W (K : K2) (a : Letter s) : ℝ := breadth K (normal a)
def M (s : ℕ) (K : K2) : ℝ := (W K (0 : Letter s) + ht K)/r s
def rise (s : ℕ) (K : K2) : P2 := (M s K, ht K)
def Cone (s : ℕ) (K : K2) : Prop := W K (0 : Letter s) + W K (last s) = (r s-1) * ht K

theorem W_nonneg (K : K2) (a : Letter s) : 0 ≤ W K a := breadth_nonneg _ _

theorem M_low (K : K2) : ht K / r s ≤ M s K := by
  unfold M
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (W_nonneg K _)) (r_pos s).le

theorem M_high {K : K2} (hK : Cone s K) : M s K ≤ ht K := by
  unfold Cone at hK
  unfold M
  apply (div_le_iff₀ (r_pos s)).mpr
  linarith [W_nonneg K (last s)]

theorem normal_gap (x : P2) : normal (0 : Letter s) x - normal (last s) x = (r s-1) * x.2 := by
  simp
  ring

theorem endpoints {K : K2} (hK : Cone s K) :
    ∃ p ∈ K, ∃ q ∈ K, p-q = rise s K ∧
      ∀ x ∈ K, 0 ≤ normal (0 : Letter s) (x-q) ∧ normal (0 : Letter s) (x-q) ≤ W K (0 : Letter s) ∧
        0 ≤ -normal (last s) (x-q) ∧ -normal (last s) (x-q) ≤ W K (last s) := by
  obtain ⟨p,hp,q,hq,hpq⟩ := exists_breadth K yAxis
  change p.2 - q.2 = ht K at hpq
  have a : normal (0 : Letter s) p - normal (0 : Letter s) q ≤ W K (0 : Letter s) := sub_le_breadth _ _ hp hq
  have b : normal (last s) q - normal (last s) p ≤ W K (last s) := sub_le_breadth _ _ hq hp
  unfold Cone at hK
  have he := congrArg (fun z => (r s-1)*z) hpq
  have ha : normal (0 : Letter s) p - normal (0 : Letter s) q = W K (0 : Letter s) := by
    linarith [normal_gap (s := s) p, normal_gap (s := s) q]
  have hb : normal (last s) q - normal (last s) p = W K (last s) := by
    linarith [normal_gap (s := s) p, normal_gap (s := s) q]
  refine ⟨p,hp,q,hq,?_,?_⟩
  · apply Prod.ext
    · change p.1 - q.1 = (W K (0 : Letter s) + ht K) / r s
      simp only [normal_apply, digit_first] at ha
      apply (eq_div_iff (r_pos s).ne').mpr
      linarith
    · exact hpq
  · intro x hx
    rw [map_sub, map_sub]
    have hx₁ : normal (0 : Letter s) p - normal (0 : Letter s) x ≤ W K (0 : Letter s) := sub_le_breadth _ _ hp hx
    have hx₂ : normal (last s) x - normal (last s) p ≤ W K (last s) := sub_le_breadth _ _ hx hp
    have hx₃ : normal (last s) q - normal (last s) x ≤ W K (last s) := sub_le_breadth _ _ hq hx
    exact ⟨by linarith, sub_le_breadth _ _ hx hq, by linarith, by linarith⟩

theorem rise_mem {K : K2} (hK : Cone s K) : ∃ p ∈ K, ∃ q ∈ K, p-q = rise s K := by
  obtain ⟨p,hp,q,hq,he,-⟩ := endpoints hK
  exact ⟨p,hp,q,hq,he⟩

theorem rise_le_breadth {K : K2} (hK : Cone s K) (l : L2) :
    l (rise s K) ≤ breadth K l := by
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

def leftEdge (s : ℕ) (K : K2) : P2 := (W K (last s) / (r s-1)) • ((1/r s,1) : P2)
def rightEdge (s : ℕ) (K : K2) : P2 := (W K (0 : Letter s) / (r s-1)) • ((1,1) : P2)

theorem edge_add {K : K2} (hK : Cone s K) : leftEdge s K + rightEdge s K = rise s K := by
  unfold Cone at hK
  have hr := r_pos s
  have hd := r_one s
  ext <;> simp [leftEdge, rightEdge, rise, M] <;> field_simp <;> linarith

theorem edge_enclosure {K : K2} (hK : Cone s K) :
    ∃ v, (K : Set P2) ⊆ (translateBody v (bar (leftEdge s K) + bar (rightEdge s K)) : Set P2) := by
  obtain ⟨p,hp,q,hq,he,h⟩ := endpoints hK
  refine ⟨q + (1/2:ℝ) • (leftEdge s K + rightEdge s K), ?_⟩
  rw [coe_translateBody, ConvexBody.coe_add]
  intro x hx
  obtain ⟨h₀,h₀',h₃,h₃'⟩ := h x hx
  have hd := r_one s
  have hr := r_pos s
  have hL := small_bar (s := -normal (last s) (x-q)/(r s-1)) (t := W K (last s)/(r s-1))
    (div_nonneg h₃ hd.le) (div_le_div_of_nonneg_right h₃' hd.le) (1/r s,1)
  have hR := small_bar (s := normal (0 : Letter s) (x-q)/(r s-1)) (t := W K (0 : Letter s)/(r s-1))
    (div_nonneg h₀ hd.le) (div_le_div_of_nonneg_right h₀' hd.le) (1,1)
  refine ⟨_, Set.add_mem_add hL hR, ?_⟩
  dsimp only
  rw [vadd_eq_add]
  ext <;> simp [leftEdge, rightEdge] <;> field_simp <;> ring

theorem polar_sandwich {K : K2} (hK : Cone s K) (L : K2) :
    breadth L (detDir (rise s K)) ≤ polar K L ∧
    polar K L ≤ breadth L (detDir (leftEdge s K)) + breadth L (detDir (rightEdge s K)) := by
  obtain ⟨p,hp,q,hq,he⟩ := rise_mem hK
  obtain ⟨v,hv⟩ := edge_enclosure hK
  constructor
  · rw [← he]
    exact polar_endpoint hp hq L
  · have h := polar_mono_left hv L
    rwa [polar_translate_left, polar_add_left, bar_polar, bar_polar] at h

end HeineShephard.Arithmetic.General
