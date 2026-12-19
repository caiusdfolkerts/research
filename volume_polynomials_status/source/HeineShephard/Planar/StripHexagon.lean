module

public import HeineShephard.Planar.StripWidths

/-! The maximizing hexagon as the common intersection of three centered strips. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory OAI.Paper092 VolumePolynomials
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace HeineShephard.Planar.Probes
open Plucker

def centralHex (p q r : ℝ) := p • U + q • V + r • W

def strips (x y z : ℝ) : Set Point :=
  {a | |a.1| ≤ x/2 ∧ |a.2| ≤ y/2 ∧ |a.1+a.2| ≤ z/2}

variable {p q r : ℝ} {A : PlanarBody}

theorem mem_scaled_iff (hp : 0 ≤ p) (e v : Point) :
    v ∈ p • PlanarCorner.segmentBody e ↔ ∃ t : ℝ, |t| ≤ p/2 ∧ t • e = v := by
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
    refine ⟨p*s,?_,mul_smul _ _ _⟩
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hp).trans_eq (by ring)
  · rintro ⟨t,ht,rfl⟩
    rcases hp.eq_or_lt with hp|hp
    · subst p
      rw [zero_div,abs_nonpos_iff] at ht
      subst t
      exact ⟨0,zero_mem_centeredSegment _,by simp⟩
    · refine ⟨(t/p) • e,⟨t/p,?_,rfl⟩,?_⟩
      · apply abs_le.mp
        rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
        linarith
      · dsimp only
        rw [← mul_smul,mul_div_cancel₀ _ hp.ne']

theorem centralHex_eq_strips (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (centralHex p q r : Set Point) = strips (q+r) (p+r) (p+q) := by
  ext v
  constructor
  · rintro ⟨_,⟨u,hu,w,hw,rfl⟩,z,hz,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (mem_scaled_iff hp (0,1) u).mp hu
    obtain ⟨b,hb,rfl⟩ := (mem_scaled_iff hq (-1,0) w).mp hw
    obtain ⟨c,hc,rfl⟩ := (mem_scaled_iff hr (-1,1) z).mp hz
    simp only [strips,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,abs_le] at *
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro hv
    simp only [strips,Set.mem_ofPred_eq,abs_le] at hv
    let c := max (-r/2) (max (v.2-p/2) (-v.1-q/2))
    have hc : c ≤ min (r/2) (min (v.2+p/2) (-v.1+q/2)) := by
      simp only [c,max_le_iff,le_min_iff]
      repeat' first | constructor | linarith
    have h₁ : -r/2 ≤ c := le_max_left _ _
    have h₂ : v.2-p/2 ≤ c := le_max_of_le_right (le_max_left _ _)
    have h₃ : -v.1-q/2 ≤ c := le_max_of_le_right (le_max_right _ _)
    simp only [le_min_iff] at hc
    have ha : |v.2-c| ≤ p/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hb : |-v.1-c| ≤ q/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hz : |c| ≤ r/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hu := (mem_scaled_iff hp (0,1) _).mpr ⟨_,ha,rfl⟩
    have hw := (mem_scaled_iff hq (-1,0) _).mpr ⟨_,hb,rfl⟩
    have hv' := (mem_scaled_iff hr (-1,1) _).mpr ⟨_,hz,rfl⟩
    refine ⟨_,⟨_,hu,_,hw,rfl⟩,_,hv',?_⟩
    ext <;> simp

/-- The upper bound is attained by the centered intersection, including
degenerate hexagons when one or more of p,q,r vanish. -/
theorem centralHex_maximum (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ThreeWidths (centralHex p q r) (q+r) (p+r) (p+q) ∧
      M (centralHex p q r) (centralHex p q r) = 2*S p q r ∧
      ∀ A, ThreeWidths A (q+r) (p+r) (p+q) → M A A ≤ M (centralHex p q r) (centralHex p q r) := by
  let H := centralHex p q r
  have h (B) : M H B = p*M U B + q*M V B + r*M W B := by
    rw [show H = p • U + q • V + r • W by rfl,M_add, M_add, M_scale _ _ hp,
      M_scale _ _ hq, M_scale _ _ hr]
  have hu : M H U = q+r := by rw [h,M_UU,M_VU,M_WU]; ring
  have hv : M H V = p+r := by rw [h,M_UV,M_VV,M_WV]; ring
  have hw : M H W = p+q := by rw [h,M_UW,M_VW,M_WW]; ring
  have he : M H H = 2*S p q r := by
    rw [h,M_comm U,M_comm V,M_comm W,hu,hv,hw,S]
    ring
  exact ⟨⟨hu,hv,hw⟩,he,fun _ hA => hA.bounds.2.trans_eq he.symm⟩

end HeineShephard.Planar.Probes
