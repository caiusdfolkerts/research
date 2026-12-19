module

public import HeineShephard.Spectral.StrictConvolution

/-! Strict decrease propagates from the outer edge toward the
center, by the paired comparison and strict decrease of the kernel
inside its support. -/

@[expose] public section
noncomputable section
open Set

namespace HeineShephard.Spectral

def DecreasingPast (u : ℝ → ℝ) (r z : ℝ) :=
  ∀ x y : ℝ, 0 ≤ x → z ≤ x → x < y → y ≤ r → u y < u x

variable {q r a x y z t : ℝ} {u v : ℝ → ℝ}

theorem UnitEquation.outer_compare (hu : UnitEquation q r u v)
    (hv : UnitEquation q a v u) (hq : 0 < q) (hz : DecreasingPast u r z)
    (hx : x ∈ Icc (-r) r) (ht : z < t) (hxt : |x| < t) : u t < u x := by
  by_cases h : t ≤ r
  · have h₁ := max_lt ht hxt
    have h₂ := le_max_right z |x|
    have h₃ := (abs_nonneg x).trans h₂
    have h₄ := hz _ _ h₃ (le_max_left _ _) h₁ h
    rw [← hu.shape.abs_eq x]
    exact h₄.trans_le (hu.shape.decreasing (abs_nonneg _) h₃ h₂)
  rw [hu.support _ (fun hm => h hm.2)]
  exact hu.positive hv hq _ hx

theorem UnitEquation.nearby (hu : UnitEquation q r u v)
    (hv : UnitEquation q a v u) (hq : 0 < q) (ha : 0 < a)
    (hz : DecreasingPast u r z) (hzr : z ≤ r)
    (hx : 0 ≤ x) (hzx : z-a ≤ x) (hxy : x < y) (hy : y ≤ r) (hd : y-x ≤ a) :
    u y < u x := by
  have hs : max z ((x+y)/2) < min (x+2*a) (x+y+r) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith
  have hk := (unit_mem hv.unit).convolve (unit_mem hv.unit)
  apply (mul_lt_mul_iff_right₀ hq).mp
  rw [← hu.equation y ⟨by linarith,hy⟩,← hu.equation x ⟨by linarith,by linarith⟩,
    conv_comm (conv v v)]
  apply strict_convolution hu.shape hv.kernel_shape hu.unit.1 hk.mem hx hxy hs
  intro t ht
  obtain ⟨htz,htm⟩ := max_lt_iff.mp ht.1
  obtain ⟨hta,htr⟩ := lt_min_iff.mp ht.2
  have hf : u t < u (x+y-t) :=
    hu.outer_compare hv hq hz ⟨by linarith,by linarith⟩ htz
      (by rw [abs_lt];constructor <;> linarith)
  have hg : conv v v (x-t) < conv v v (y-t) := by
    apply hv.kernel_radial hu hq
    · rw [abs_of_nonpos (by linarith : x-t ≤ 0),abs_lt]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hf) (sub_neg.mpr hg)

theorem UnitEquation.inward (hu : UnitEquation q r u v) (hv : UnitEquation q a v u)
    (hq : 0 < q) (ha : 0 < a) (hz : DecreasingPast u r z) (hzr : z ≤ r) :
    DecreasingPast u r (z-a) := by
  intro x y hx hzx hxy hy
  have ht : x < min y (x+a) := lt_min hxy (by linarith)
  have hh := hu.nearby hv hq ha hz hzr hx hzx ht ((min_le_left _ _).trans hy)
    (by linarith [min_le_right y (x+a)])
  exact lt_of_le_of_lt (hu.shape.decreasing (hx.trans ht.le) (hx.trans hxy.le)
    (min_le_left _ _)) hh

theorem UnitEquation.strict (hu : UnitEquation q r u v) (hv : UnitEquation q a v u)
    (hq : 0 < q) (ha : 0 < a) : StrictAntiOn u (Icc 0 r) := by
  have hs (n : ℕ) : DecreasingPast u r (r-n*a) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,sub_zero]
      intro x y hx hr hxy hy
      exact False.elim (hxy.not_ge (hy.trans hr))
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
      exact hu.inward hv hq ha ih (sub_le_self _ (by positivity))
  obtain ⟨n,hn⟩ := exists_nat_gt (r/a)
  rw [div_lt_iff₀ ha] at hn
  intro x hx y hy hxy
  exact hs n x y hx.1 (by linarith [hx.1]) hxy hy.2

end HeineShephard.Spectral
