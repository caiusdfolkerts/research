module

public import HeineShephard.Arithmetic.Zonogon
public import VolumePolynomials.EdgeTriangles

/-! Decomposition of the finite corner kernel into the contributions
of the upward and downward chains. Horizontal edges are kept separate. -/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.PlanarEdges

namespace HeineShephard.Arithmetic.Shear

def up (e : P2) := max e.2 0
def dn (e : P2) := max (-e.2) 0
def flat (e : P2) := if e.2 = 0 then |e.1| else 0
def slope (e : P2) := e.1 / e.2

def Aligned (e : P2) (s : ℝ) := e.2 ≠ 0 → e.1 = s * e.2

variable {e f : P2} {s t : ℝ}

theorem aligned_slope (e : P2) : Aligned e (slope e) := by
  intro he
  exact (div_mul_cancel₀ _ he).symm

theorem Aligned.shear (h : Aligned e s) : Aligned (R e) (s+1) := by
  rw [R_apply]
  intro he
  change e.1 + e.2 = (s+1)*e.2
  rw [h he]
  ring

@[simp] theorem up_R (e : P2) : up (R e) = up e := by simp [up]

@[simp] theorem dn_R (e : P2) : dn (R e) = dn e := by simp [dn]

@[simp] theorem flat_R (e : P2) : flat (R e) = flat e := by
  simp only [flat,R_apply]
  split <;> simp_all

theorem flat_nonneg (e : P2) : 0 ≤ flat e := by
  unfold flat
  split <;> simp

theorem up_add_dn (e : P2) : up e + dn e = |e.2| := by
  simp only [up,dn,abs_eq_max_neg]
  grind

theorem up_mul_dn (e f : P2) :
    up e * up f + dn e * dn f = max (e.2*f.2) 0 := by
  unfold up dn
  rcases le_total 0 e.2 with h|h <;> rcases le_total 0 f.2 with k|k
  · rw [max_eq_left h,max_eq_left k,max_eq_right (neg_nonpos.mpr h),
      zero_mul,add_zero,max_eq_left (mul_nonneg h k)]
  · rw [max_eq_right k,mul_zero,max_eq_right (neg_nonpos.mpr h),
      zero_mul,zero_add,max_eq_right (mul_nonpos_of_nonneg_of_nonpos h k)]
  · rw [max_eq_right h,zero_mul,max_eq_right (neg_nonpos.mpr k),
      mul_zero,zero_add,max_eq_right (mul_nonpos_of_nonpos_of_nonneg h k)]
  · rw [max_eq_right h,zero_mul,zero_add,max_eq_left (neg_nonneg.mpr h),
      max_eq_left (neg_nonneg.mpr k),neg_mul_neg,max_eq_left (mul_nonneg_of_nonpos_of_nonpos h k)]

theorem Aligned.width (h : Aligned e s) :
    |e.1| = flat e + up e * |s| + dn e * |s| := by
  rw [add_assoc,← add_mul,up_add_dn,flat]
  by_cases he : e.2 = 0
  · simp [he]
  rw [ite_eq_right he,zero_add,h he,abs_mul,mul_comm]

theorem overlap (s t : ℝ) :
    2 * (if 0 < s*t then min |s| |t| else 0) = |s| + |t| - |s-t| := by
  simp only [mul_pos_iff,abs_eq_max_neg]
  grind

theorem pair_split (he : Aligned e s) (hf : Aligned f t) :
    2 * pairKernel e f =
      (up e * up f + dn e * dn f) * (|s| + |t| - |s-t|) := by
  rw [pairKernel_eq_min,up_mul_dn]
  by_cases h : 0 < e.2*f.2
  · have hs := he (left_ne_zero_of_mul h.ne')
    have ht := hf (right_ne_zero_of_mul h.ne')
    rw [max_eq_left h.le, hs,ht,abs_mul,abs_mul,
      show s*e.2*(t*f.2) = s*t*(e.2*f.2) by ring]
    simp only [
      mul_pos_iff_of_pos_right h,and_iff_left h,← overlap]
    have hd : e.2*f.2 = |e.2| * |f.2| := by rw [← abs_mul,abs_of_pos h]
    rw [hd]
    split
    · rw [show |s| * |e.2| * |f.2| = |e.2| * |f.2| * |s| by ring,
        show |e.2| * (|t| * |f.2|) = |e.2| * |f.2| * |t| by ring,
        ← mul_min_of_nonneg _ _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      ring
    · ring
  · simp [h,max_eq_right (le_of_not_gt h)]

end HeineShephard.Arithmetic.Shear
