module

public import HeineShephard.Arithmetic.Projection

/-! Coefficients containing two or three reference segments. -/

@[expose] public section
noncomputable section

namespace HeineShephard.Arithmetic

theorem detDir_horizontal (K : K2) (a : ℝ) :
    breadth K (detDir (a,0)) = |a| * ht K := by
  have he : detDir (a,0) = a • yAxis := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [he, breadth_scale, ht]

theorem triple_BSS (K : K2) (a c q : ℝ) :
    triple (Bplane K) (ref a q) (ref c q) = |a-c| * (|q| * ht K) := by
  rw [triple_Brr, sub_self, detDir_horizontal, ht_tilt, abs_sub_comm]

theorem triple_CSS (K : K2) (a c q : ℝ) :
    triple (Cplane K) (ref a q) (ref c q) = |a-c| * ht K := by
  rw [triple_Crr, sub_self, detDir_horizontal, abs_sub_comm]

theorem triple_BSI (K : K2) (a q : ℝ) :
    triple (Bplane K) (ref a q) central = breadth K (detDir (-a,1-q)) := by
  rw [central, triple_Brr, tilt_id, map_id_body, zero_sub]

theorem triple_CSI (K : K2) (a q : ℝ) :
    triple (Cplane K) (ref a q) central = breadth K (detDir (-a,1-q)) := by
  rw [central, triple_Crr, zero_sub]

theorem triple_SSI (a c q : ℝ) :
    triple (ref a q) (ref c q) central = |q-1| * |a-c| := by
  rw [central, triple_rrr, show (0-a)*(1-q) - (1-q)*(0-c) = (q-1)*(a-c) by ring, abs_mul]

theorem triple_SSS (a b c q : ℝ) :
    triple (ref a q) (ref b q) (ref c q) = 0 := by
  rw [triple_rrr]
  simp

theorem triple_repeated_ref (K : K3) (a b : ℝ) :
    triple K (ref a b) (ref a b) = 0 := by
  rw [triple_ref, proj_ref, sub_self, sub_self, polar_segment]
  exact detDir_horizontal _ 0 |>.trans (by simp)

end HeineShephard.Arithmetic
