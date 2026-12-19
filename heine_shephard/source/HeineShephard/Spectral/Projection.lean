module

public import HeineShephard.Spectral.Rearrangement
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! Preservation of the decreasing cone by the compressed operator
forces the principal vector into that cone. This uses the metric
projection of the principal vector and the spectral gap. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

def cone (L : ℝ) := {f : Signal L | AeUnimodal (L/2) f.val}

variable {L : ℝ} {h : H} {f g : Signal L}

theorem cone_zero (L : ℝ) : (0:Signal L) ∈ cone L := unimodal_zero _

theorem cone_closed (L : ℝ) : IsClosed (cone L) :=
  (unimodal_closed _).preimage (supported 0 L).subtypeL.continuous

theorem cone_convex (L : ℝ) : Convex ℝ (cone L) :=
  (unimodal_convex _).linear_preimage (supported 0 L).subtype

theorem cone_add (hf : f ∈ cone L) (hg : g ∈ cone L) : f+g ∈ cone L :=
  ((show AeUnimodal _ _ from hf).add hg).congr (Lp.coeFn_add f.val g.val).symm

theorem cone_smul (hf : f ∈ cone L) {t : ℝ} (ht : 0 ≤ t) : t • f ∈ cone L :=
  ((show AeUnimodal _ _ from hf).smul ht).congr (Lp.coeFn_smul t f.val).symm

theorem meanVector_cone (L : ℝ) : meanVector 0 L ∈ cone L := by
  have hc := constant_truncated 0 L 1 zero_le_one
  rw [zero_add] at hc
  exact hc.ae.congr (meanVector_eq _ _).symm

theorem kernel_unimodal (hh : AeUnimodal 0 (profile h)) : Unimodal 0 (kernel h) := by
  simpa only [zero_add,kernel] using hh.convolve hh (profile_memLp h) (profile_memLp h)

theorem Q_preserves (hh : AeUnimodal 0 (profile h)) (hf : f ∈ cone L) :
    ∃ z ∈ cone L, ∀ v, ⟪z,v⟫ = Q L h f v := by
  have hk : MemLp (kernel h) 2 volume := ((profile_window h).convolve (profile_window h)).mem
  have hv : MemLp (conv (kernel h) f.val) 2 volume :=
    (((profile_window h).convolve (profile_window h)).convolve f.window).mem
  have hm := (kernel_unimodal hh).ae.convolve (show AeUnimodal (L/2) f.val from hf)
    hk f.window.mem
  rw [zero_add] at hm
  refine ⟨compress 0 L _ hv,(hm.truncate (by simp : (0+L)/2=L/2)).ae.congr
    (compress_ae _ _ hv).symm,?_⟩
  exact fun v => (compress_inner hv v).trans (Q_convolution _ _ _).symm

theorem cone_projection (f : Signal L) :
    ∃ p ∈ cone L, ⟪f-p,p⟫ = 0 ∧ ∀ v ∈ cone L, ⟪f-p,v⟫ ≤ 0 := by
  obtain ⟨p,hp,he⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_,cone_zero L⟩
    (cone_closed L).isComplete (cone_convex L) f
  have hu := (norm_eq_iInf_iff_real_inner_le_zero (cone_convex L) hp).mp he
  have hp' (v : Signal L) (hv : v ∈ cone L) : ⟪f-p,v⟫ ≤ 0 := by
    simpa only [add_sub_cancel_right] using hu (v+p) (cone_add hv hp)
  refine ⟨p,hp,le_antisymm (hp' p hp) ?_,hp'⟩
  simpa only [zero_sub,inner_neg_right,neg_nonpos] using hu 0 (cone_zero L)

theorem Principal.in_cone (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) (hu : AeUnimodal 0 (profile h)) : f ∈ cone L := by
  obtain ⟨p,hp,ho,hp'⟩ := cone_projection f
  obtain ⟨z,hz,he⟩ := Q_preserves hu hp
  have hx : 0 < mean L p := by
    have hm := hp' _ (meanVector_cone L)
    rw [real_inner_comm] at hm
    change mean L (f-p) ≤ 0 at hm
    rw [map_sub,hf.normalized] at hm
    linarith
  have hy : 0 ≤ J L h p (f-p) := by
    rw [J_peak,real_inner_comm (f-p),ho,← he,real_inner_comm (f-p),mul_zero,zero_sub,neg_nonneg]
    exact hp' z hz
  have hj : J L h p p = 0 := by
    rw [map_sub,J_symm h p f,hf.eigen,zero_sub,neg_nonneg] at hy
    exact le_antisymm hy (J_nonneg s b hL hh p)
  have hg := cone_smul hp (inv_nonneg.mpr hx.le)
  have hm : mean L ((mean L p)⁻¹ • p) = 1 := by
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx.ne']
  have heq := hf.unique_normalized s b hL hh hm (by simp only [map_smul,smul_apply,
    smul_eq_mul,hj,mul_zero])
  rwa [heq] at hg

theorem Principal.unimodal (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) (hu : AeUnimodal 0 (profile h)) :
    AeUnimodal 0 (translate (L/2) f.val) := by
  have hx : AeUnimodal (L/2) f.val := hf.in_cone s b hL hh hu
  simpa only [sub_self] using hx.translate_by (L/2)

end HeineShephard.Spectral
