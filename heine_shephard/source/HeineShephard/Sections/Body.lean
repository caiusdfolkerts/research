module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Tactic.LinearCombination
public import HeineShephard.Sections.Curve
public import HeineShephard.Arithmetic.PlanarMaps

/-! # The two endpoints of a compact horizontal section -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace HeineShephard.Sections

open HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

def bottom (K : K2) := -support K (-yAxis)

def level (K : K2) (t : ℝ) : Set ℝ := {x | (x,bottom K+t) ∈ K}

def lower (K : K2) (t : ℝ) := sInf (level K t)

def turn (K : K2) : K2 := mapBody (-(ContinuousLinearMap.id ℝ P2)) K

def upper (K : K2) (t : ℝ) := -lower (turn K) (ht K - t)

variable {K : K2} {t x : ℝ}

theorem bottom_top (K : K2) : bottom K + ht K = support K yAxis := by
  rw [bottom,ht,breadth]
  ring

theorem height_range (K : K2) : Prod.snd '' (K : Set P2) = Icc (bottom K) (bottom K + ht K) := by
  rw [bottom_top]
  exact breadth_image K yAxis

theorem height_mem {p : P2} (hp : p ∈ K) : p.2 - bottom K ∈ Icc 0 (ht K) := by
  have h : p.2 ∈ Prod.snd '' (K : Set P2) := ⟨p,hp,rfl⟩
  rw [height_range] at h
  exact ⟨sub_nonneg.mpr h.1,by linarith [h.2]⟩

theorem level_nonempty (h : t ∈ Icc 0 (ht K)) : (level K t).Nonempty := by
  have hs : bottom K+t ∈ Prod.snd '' (K : Set P2) := by
    rw [height_range]
    exact ⟨le_add_of_nonneg_right h.1,add_le_add_right h.2 _⟩
  obtain ⟨⟨x,y⟩,hp,he⟩ := hs
  change y = _ at he
  subst y
  exact ⟨x,hp⟩

theorem level_compact (K : K2) (t : ℝ) : IsCompact (level K t) := by
  have he : level K t = Prod.fst '' ((K : Set P2) ∩ {p | p.2 = bottom K+t}) := by
    ext x
    constructor
    · exact fun hx => ⟨(x,bottom K+t),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hp,hv⟩,hu⟩
      change v = _ at hv
      change u = _ at hu
      subst u v
      exact hp
  rw [he]
  exact (K.isCompact.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

theorem lower_mem (h : t ∈ Icc 0 (ht K)) : (lower K t,bottom K+t) ∈ K :=
  (level_compact K t).sInf_mem (level_nonempty h)

theorem lower_le (h : (x,bottom K+t) ∈ K) : lower K t ≤ x :=
  csInf_le (level_compact K t).bddBelow h

theorem lower_convex (K : K2) : ConvexOn ℝ (Icc 0 (ht K)) (lower K) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb he
  apply lower_le
  have hf : a • (lower K x,bottom K + x) + b • (lower K y,bottom K + y) =
      (a • lower K x + b • lower K y,bottom K + (a • x + b • y)) := by
    ext
    · rfl
    · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      linear_combination (bottom K) * he
  rw [← hf]
  exact K.convex (lower_mem hx) (lower_mem hy) ha hb he

theorem lower_lsc (K : K2) : LowerSemicontinuousOn (lower K) (Icc 0 (ht K)) := by
  intro t _ a ha
  let S := (fun p : P2 => p.2 - bottom K) '' ((K : Set P2) ∩ {p | p.1 ≤ a})
  have hc : IsCompact S :=
    (K.isCompact.inter_right (isClosed_le continuous_fst continuous_const)).image
      (continuous_snd.sub continuous_const)
  have hn : t ∉ S := by
    rintro ⟨⟨u,v⟩,⟨hp,hu⟩,hv⟩
    change v - bottom K = t at hv
    have h : v = bottom K + t := by linarith
    subst v
    exact ha.not_ge ((lower_le hp).trans hu)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hn),
    self_mem_nhdsWithin] with y hy hy'
  by_contra! h
  exact hy ⟨(lower K y,bottom K+y),⟨lower_mem hy',h⟩,by dsimp; ring⟩

theorem lower_continuous (hK : 0 < ht K) : ContinuousOn (lower K) (Icc 0 (ht K)) := by
  intro t ht'
  by_cases hi : t ∈ Ioo 0 (ht K)
  · have h := (lower_convex K).continuousOn_interior
    rw [interior_Icc] at h
    exact (h.continuousAt (isOpen_Ioo.mem_nhds hi)).continuousWithinAt
  let l := fun u => (1-u/ht K) * lower K 0 + (u/ht K) * lower K (ht K)
  have hc : Continuous l := by unfold l; fun_prop
  have he : l t = lower K t := by
    have h : t = 0 ∨ t = ht K := by
      simp only [mem_Ioo,not_and,not_lt] at hi
      rcases ht'.1.eq_or_lt with h|h
      · exact Or.inl h.symm
      exact Or.inr (le_antisymm ht'.2 (hi h))
    rcases h with rfl | rfl <;> simp [l,hK.ne']
  apply tendsto_order.mpr
  refine ⟨lower_lsc K t ht',?_⟩
  intro b hb
  have hl : l t < b := he.trans_lt hb
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.tendsto t).eventually (gt_mem_nhds hl)),
    self_mem_nhdsWithin] with y hy hy'
  have h₁ := div_nonneg hy'.1 hK.le
  have h₂ := sub_nonneg.mpr ((div_le_one hK).mpr hy'.2)
  have hw := (lower_convex K).2 (left_mem_Icc.mpr hK.le) (right_mem_Icc.mpr hK.le)
    h₂ h₁ (sub_add_cancel _ _)
  rw [smul_eq_mul,smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ hK.ne'] at hw
  exact hw.trans_lt hy

theorem lower_curve (hK : 0 < ht K) : Curve (ht K) (lower K) :=
  ⟨hK,lower_convex K,lower_continuous hK⟩

theorem turn_support (K : K2) (l : L2) : support (turn K) l = support K (-l) := by
  rw [turn,MixedVolume.SeriesSupport.support_map]
  congr 1
  apply ContinuousLinearMap.ext
  intro p
  simp

theorem turn_ht (K : K2) : ht (turn K) = ht K := by
  rw [ht,ht,breadth,breadth,turn_support,turn_support,neg_neg,add_comm]

theorem bottom_turn (K : K2) : bottom (turn K) = -(bottom K + ht K) := by
  rw [bottom_top,bottom,turn_support,neg_neg]

theorem turn_mem {p : P2} : p ∈ turn K ↔ -p ∈ K := by
  change p ∈ (turn K : Set P2) ↔ _
  rw [turn,coe_mapBody]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa using hq
  · exact fun hp => ⟨-p,hp,by simp⟩

theorem level_turn (K : K2) (x t : ℝ) :
    (-x,bottom (turn K) + (ht K - t)) ∈ turn K ↔ (x,bottom K+t) ∈ K := by
  rw [turn_mem,bottom_turn]
  have he : -(-x,-(bottom K + ht K) + (ht K - t)) = (x,bottom K+t) := by
    ext <;> simp
    ring
  rw [he]

theorem upper_mem (h : t ∈ Icc 0 (ht K)) : (upper K t,bottom K+t) ∈ K := by
  rw [← level_turn,upper,neg_neg]
  exact lower_mem (by rw [turn_ht]; exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩)

theorem le_upper (h : (x,bottom K+t) ∈ K) : x ≤ upper K t :=
  le_neg.mpr (lower_le ((level_turn _ _ _).mpr h))

theorem level_eq (h : t ∈ Icc 0 (ht K)) : level K t = Icc (lower K t) (upper K t) := by
  refine Subset.antisymm (fun _ hx => ⟨lower_le hx,le_upper hx⟩) ?_
  have hc : Convex ℝ (level K t) := by
    intro x hx y hy a b ha hb he
    have hp := K.convex hx hy ha hb he
    have hh : a • (x,bottom K+t) + b • (y,bottom K+t) =
        (a • x + b • y,bottom K+t) := by
      ext
      · rfl
      · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
        linear_combination (bottom K + t) * he
    rw [hh] at hp
    exact hp
  exact hc.ordConnected.out (lower_mem h) (upper_mem h)

end HeineShephard.Sections
