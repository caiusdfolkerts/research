module
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Tactic
@[expose] public section

/-! The signed width estimate and the two trapezoids used to control its slopes. -/
namespace Diagonal.Widths
open Finset MeasureTheory Set
open scoped BigOperators
noncomputable section

/-- Finite Abel summation, with the two boundary terms made explicit. -/
theorem sum_tail_diff (N : ℕ) (w f : ℕ → ℝ) :
    ∑ i ∈ range N, (w i - w (i+1))*f (i+1) =
      (∑ i ∈ range N, w i*(f (i+1)-f i)) + w 0*f 0 - w N*f N := by
  induction N with
  | zero => simp
  | succ N h => rw [sum_range_succ,sum_range_succ,h]; ring

/-- If all signed tails are nonnegative then the final supporting slope
controls the full weighted sum, even for signed individual weights. -/
theorem signed_width_le (N : ℕ) (tails f t : ℕ → ℝ) (s : ℝ)
    (ht : tails N = 0) (hf₀ : f 0 = 0) (ht₀ : t 0 = 0)
    (hw : ∀ i < N, 0 ≤ tails i)
    (hs : ∀ i < N, f (i+1)-f i ≤ s*(t (i+1)-t i)) :
    ∑ i ∈ range N, (tails i - tails (i+1))*f (i+1) ≤
      s * ∑ i ∈ range N, (tails i - tails (i+1))*t (i+1) := by
  rw [sum_tail_diff,sum_tail_diff,ht,hf₀,ht₀]
  simp only [zero_mul,mul_zero,add_zero,sub_zero]
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => by
    have := mul_le_mul_of_nonneg_left (hs i (mem_range.mp hi)) (hw i (mem_range.mp hi))
    linarith only [this]

/-- At slope B, each supporting point lies within B h of its corresponding
end of the chord. The sign of its height specifies the correct trapezoid. -/
theorem support_witness_bounds {ell B h x y : ℝ} (hB : 0 < B) (hh : |y| ≤ h)
    (hx : x ∈ Icc 0 ell) :
    (ell ≤ x + B*y → 0 ≤ y ∧ ell-B*h ≤ x) ∧
    (x+B*y ≤ 0 → y ≤ 0 ∧ x ≤ B*h) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  constructor
  · intro hm
    constructor
    · by_contra! hneg
      linarith [mul_neg_of_pos_of_neg hB hneg,hx.2]
    · nlinarith [mul_le_mul_of_nonneg_left hu hB.le]
  · intro hm
    constructor
    · by_contra! hpos
      linarith [mul_pos hB hpos,hx.1]
    · nlinarith [mul_le_mul_of_nonneg_left hl hB.le]

def roof (u v a b x : ℝ) : ℝ := a + (b-a)/(v-u)*(x-u)

private theorem roof_interp {u v a b x : ℝ} (h : u < v) :
    roof u v a b x = (1-(x-u)/(v-u))*a + (x-u)/(v-u)*b := by
  unfold roof
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

private theorem interpolate_mem {K : Set (ℝ × ℝ)} (hc : Convex ℝ K)
    {u v a b x : ℝ} (hu : (u,a) ∈ K) (hv : (v,b) ∈ K)
    (h : u < v) (hx : x ∈ Icc u v) : (x, roof u v a b x) ∈ K := by
  let t := (x-u)/(v-u)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr h.le)
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (by linarith [hx.2])
  have hm := hc hu hv (sub_nonneg.mpr ht1) ht (sub_add_cancel 1 t)
  convert hm using 1
  apply Prod.ext
  · change x = (1-t)*u + t*v
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr h)]
    ring
  · exact roof_interp h

/-- Exact ordinary Lebesgue area of the band between two affine interpolants. -/
theorem area_trapezoid {u v a b c d : ℝ} (huv : u < v) (hac : a ≤ c) (hbd : b ≤ d) :
    volume.real (regionBetween (roof u v a b) (roof u v c d) (Ioc u v)) =
      (v-u)*((c-a)+(d-b))/2 := by
  have hc (z w : ℝ) : Continuous (roof u v z w) := by unfold roof; fun_prop
  have hfg : ∀ x ∈ Ioc u v, roof u v a b x ≤ roof u v c d x := by
    intro x hx
    rw [roof_interp huv,roof_interp huv]
    have h₀ : 0 ≤ (x-u)/(v-u) := div_nonneg (by linarith [hx.1]) (by linarith)
    have h₁ : (x-u)/(v-u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hx.2])
    exact add_le_add (mul_le_mul_of_nonneg_left hac (by linarith)) (mul_le_mul_of_nonneg_left hbd h₀)
  have ha (z w : ℝ) : IntegrableOn (roof u v z w) (Ioc u v) volume :=
    (hc z w).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [measureReal_def, Measure.volume_eq_prod, volume_regionBetween_eq_integral (ha a b) (ha c d) measurableSet_Ioc hfg]
  have hInt : (∫ x in Ioc u v, (roof u v c d - roof u v a b) x) = (v-u)*((c-a)+(d-b))/2 := by
    let m := ((d-c)-(b-a))/(v-u)
    let F (x : ℝ) := (c-a)*x + (m/2)*(x-u)^2
    have hF (x : ℝ) : HasDerivAt F ((roof u v c d - roof u v a b) x) x := by
      have hd := ((hasDerivAt_id x).const_mul (c-a)).add
        ((((hasDerivAt_id x).sub_const u).pow 2).const_mul (m/2))
      apply hd.congr_deriv
      simp [roof,m]
      ring
    rw [← intervalIntegral.integral_of_le huv.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hF x)
        (((hc c d).sub (hc a b)).intervalIntegrable _ _)]
    dsimp [F,m]
    field_simp [ne_of_gt (sub_pos.mpr huv)]
    ring
  rw [hInt,ENNReal.toReal_ofReal (by positivity : 0 ≤ (v-u)*((c-a)+(d-b))/2)]

/-- Convexity fills the band between the lines joining two pairs of vertices. -/
theorem trapezoid_subset {K : Set (ℝ × ℝ)} (hc : Convex ℝ K)
    {u v a b c d : ℝ} (h : u < v)
    (hu : (u,a) ∈ K) (hv : (v,b) ∈ K) (hu' : (u,c) ∈ K) (hv' : (v,d) ∈ K) :
    regionBetween (roof u v a b) (roof u v c d) (Ioc u v) ⊆ K := by
  rintro ⟨x,y⟩ ⟨hx,hy,hz⟩
  let f := roof u v a b x
  let g := roof u v c d x
  change f < y at hy
  change y < g at hz
  have hf := interpolate_mem hc hu hv h (Ioc_subset_Icc_self hx)
  have hg := interpolate_mem hc hu' hv' h (Ioc_subset_Icc_self hx)
  let t := (y-f)/(g-f)
  have hgf : 0 < g-f := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hgf.le
  have ht' : t ≤ 1 := (div_le_one hgf).mpr (by linarith)
  have hm := hc hf hg (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  convert hm using 1
  apply Prod.ext
  · change x = (1-t)*x + t*x
    ring
  · change y = (1-t)*f + t*g
    dsimp only [t]
    field_simp [hgf.ne']
    ring

/-- Upper and lower supporting pairs may have different abscissae.  The
interiors of the vertical trapezoids are disjoint, giving the factor of two
in the area estimate of Proposition 6. -/
theorem two_trapezoid_bound {K : Set (ℝ × ℝ)} (hc : Convex ℝ K) (hk : IsCompact K)
    {u v p q a b c d L : ℝ} (huv : u < v) (hpq : p < q)
    (hL₁ : L ≤ v-u) (hL₂ : L ≤ q-p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc' : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : (u,0) ∈ K) (h₂ : (v,0) ∈ K) (h₃ : (u,a) ∈ K) (h₄ : (v,b) ∈ K)
    (h₅ : (p,-c) ∈ K) (h₆ : (q,-d) ∈ K) (h₇ : (p,0) ∈ K) (h₈ : (q,0) ∈ K) :
    L*(a+b+c+d)/2 ≤ volume.real K := by
  let U := regionBetween (roof u v 0 0) (roof u v a b) (Ioc u v)
  let D := regionBetween (roof p q (-c) (-d)) (roof p q 0 0) (Ioc p q)
  have hU : U ⊆ K := trapezoid_subset hc huv h₁ h₂ h₃ h₄
  have hD : D ⊆ K := trapezoid_subset hc hpq h₅ h₆ h₇ h₈
  have hdis : Disjoint U D := by
    refine Set.disjoint_left.mpr ?_
    rintro ⟨x,y⟩ ⟨_,hx,_⟩ ⟨_,_,hy⟩
    simp [roof] at hx hy
    linarith
  have cont (u v a b : ℝ) : Continuous (roof u v a b) := by unfold roof; fun_prop
  have hmeas : MeasurableSet D := measurableSet_regionBetween
    (cont _ _ _ _).measurable (cont _ _ _ _).measurable measurableSet_Ioc
  have hfin : volume K ≠ ⊤ := hk.measure_lt_top.ne
  have hUD := measureReal_mono (μ := volume) (Set.union_subset hU hD) hfin
  rw [measureReal_union hdis hmeas
    ((measure_mono hU).trans_lt hk.measure_lt_top).ne
    ((measure_mono hD).trans_lt hk.measure_lt_top).ne] at hUD
  have huarea := area_trapezoid huv (a := 0) (b := 0) ha hb
  have hdarea := area_trapezoid hpq (a := -c) (c := 0) (b := -d) (d := 0)
    (by linarith) (by linarith)
  change volume.real U = _ at huarea
  change volume.real D = _ at hdarea
  rw [huarea,hdarea] at hUD
  nlinarith [mul_le_mul_of_nonneg_right hL₁ (add_nonneg ha hb),
    mul_le_mul_of_nonneg_right hL₂ (add_nonneg hc' hd)]

end
end Diagonal.Widths
