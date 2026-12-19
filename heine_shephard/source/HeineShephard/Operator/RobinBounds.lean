module

public import HeineShephard.Operator.RobinComparison

/-!
# Robin comparison for the first, second and odd levels

The two low eigenvalues of the deficit are controlled by the first two
Robin levels. Every odd function is orthogonal to the first Robin mode.
For the second variational comparison it suffices to eliminate that
mode inside the plane spanned by a test and a principal vector.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped RealInnerProductSpace Topology

namespace HeineShephard.Spectral.Robin

variable {r s L : ℝ} {h : H} {j : ℕ} {u : ℝ → ℝ} {f g : Signal L}

theorem compare_window (hr : 0 < r) (hh : small h) (hj : 0 < j) (hu : Window (-r) r u)
    (ha : Admissible 8 j hu.wrap) :
    3/5 * level r 8 j * sqNorm u ≤ loss h u := by
  have h₀ := small_minmax hr hh hj hu.wrap ha
  rw [hu.sq_wrap,loss,conv_congr hu.coe_wrap (EventuallyEq.refl _ _),
    ae_sqNorm hu.coe_wrap] at h₀
  exact h₀

theorem first_bound (hL : 0 < L) (hh : small h) :
    3/5 * level (L/2) 8 1 ≤ firstLoss L h := by
  have hp : peak L h ≤ 2 - 3/5 * level (L/2) 8 1 := by
    apply (centered_peak hL h).2
    rintro _ ⟨g,hg,hn,rfl⟩
    rw [div_le_iff₀ hn]
    have hi := compare_window (half_pos hL) hh (j := 1) (by decide) hg (by intro i hi h; omega)
    rw [loss] at hi
    linarith
  rw [peak] at hp
  linarith

theorem first_mode_even (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ x, (vector r s 1).val (-x) = (vector r s 1).val x := by
  let k := frequency r s 1
  have he : r*k+arctan (s*k) = π/2 := by simpa [k] using frequency_eq hr hs 1
  have hw (x : ℝ) : wave r s k x = cos (k*x) := by
    rw [wave,show k*(x+r)+arctan (s*k) = k*x+π/2 by linarith,sin_add_pi_div_two]
  filter_upwards [vector_ae r s 1,ae_negate (vector_ae r s 1)] with x hx hy
  rw [hy,hx]
  change mode r s k (-x) = mode r s k x
  have hneg : -x ∈ Icc (-r) r ↔ x ∈ Icc (-r) r := by simp only [mem_Icc]; grind
  by_cases hm : x ∈ Icc (-r) r <;> simp [mode,truncate,hneg,hm,hw]

theorem second_admissible {x : Space r} (ho : ⟪x,vector r s 1⟫ = 0) :
    Admissible s 2 x := by
  intro i hi hj
  rwa [show i = 1 by omega]

theorem odd_bound (hr : 0 < r) (hh : small h) (hu : Window (-r) r u)
    (ho : ∀ᵐ x, u (-x) = -u x) : 3/5 * level r 8 2 * sqNorm u ≤ loss h u := by
  apply compare_window hr hh (by decide) hu
  apply second_admissible
  rw [← Band.inner_eq]
  let w := vector r 8 1
  have he : (fun x => hu.wrap.val (-x) * w.val (-x)) =ᵐ[volume]
      (fun x => -(hu.wrap.val x * w.val x)) := by
    filter_upwards [first_mode_even hr (show (0:ℝ) < 8 by norm_num),
      hu.coe_wrap,ae_negate hu.coe_wrap,ho] with x hw hx hy hh'
    simp only [w,hw,hx,hy,hh',neg_mul]
  have h₁ := integral_congr_ae he
  rw [integral_neg_eq_self (fun x => hu.wrap.val x * w.val x) volume,integral_neg] at h₁
  change (∫ x, hu.wrap.val x * w.val x) = 0
  linarith

def firstTest (L : ℝ) : Signal L := (vector (L/2) 8 1).window.uncenter.wrap

theorem centered_pair (g : Signal L) :
    ⟪g.window.center.wrap,vector (L/2) 8 1⟫ = ⟪g,firstTest L⟫ := by
  let w := vector (L/2) 8 1
  rw [← Band.inner_eq,← Band.inner_eq]
  change product g.window.center.wrap.val w.val = product g.val w.window.uncenter.wrap.val
  have h₁ : product g.window.center.wrap.val w.val = product (translate (L/2) g.val) w.val :=
    integral_congr_ae (g.window.center.coe_wrap.mul (EventuallyEq.refl _ _))
  have h₂ : product g.val w.window.uncenter.wrap.val = product g.val (translate (-(L/2)) w.val) :=
    integral_congr_ae ((EventuallyEq.refl _ _).mul w.window.uncenter.coe_wrap)
  rw [h₁,h₂,product,product,← integral_add_right_eq_self
    (fun y => g.val y * translate (-(L/2)) w.val y) (L/2)]
  simp [translate]

theorem second_plane (hL : 0 < L) (hh : small h) (hg : ⟪g,firstTest L⟫ = 0) :
    3/5 * level (L/2) 8 2 * ‖g‖^2 ≤ B L h g g := by
  have hv := compare_window (half_pos hL) hh (j := 2) (by decide) g.window.center
    (second_admissible ((centered_pair g).trans hg))
  rw [loss,conv_translate,sqNorm_translate,sqNorm_translate,Band.norm_sq] at hv
  rw [B_diag,loss,Band.norm_sq]
  exact hv

theorem exclude_one (hf : Principal h f) (hh : small h) (hL : long L) (hg : ⟪f,g⟫ = 0)
    (w : Signal L) (c : ℝ) (hb : ∀ z : Signal L, ⟪z,w⟫ = 0 → c*‖z‖^2 ≤ B L h z z) :
    c * ‖g‖^2 ≤ B L h g g := by
  rcases le_or_gt c (firstLoss L h) with hc|hc
  · have hu := J_nonneg symbol_laws base_transform hL hh g
    rw [J_eq,real_inner_self_eq_norm_sq] at hu
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (sub_nonneg.mp hu)
  have hn : ⟪f,w⟫ ≠ 0 := by
    intro hz
    have hi := hb f hz
    rw [hf.loss] at hi
    exact hc.not_ge (le_of_mul_le_mul_right hi
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf.nonzero)))
  let a := ⟪g,w⟫ / ⟪f,w⟫
  have he : ⟪g-a • f,w⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left f w a,div_mul_cancel₀ _ hn,sub_self]
  have hs : ‖g‖^2 ≤ ‖g-a • f‖^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right g f a,real_inner_comm f g,hg,mul_zero,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hj : J L h (g-a • f) (g-a • f) = J L h g g := by
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,J_symm h g f,hf.eigen,
      mul_zero,sub_zero]
  rw [J_eq,J_eq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hj
  linarith [hb _ he,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hc.le)]

theorem second_bound (hL : long L) (hh : small h) (hf : Principal h f) :
    3/5 * level (L/2) 8 2 ≤ secondLoss h f := by
  apply le_csInf (hf.orthogonal_nonempty hL)
  rintro _ ⟨g,hg,hn,rfl⟩
  rw [le_div_iff₀ (by positivity)]
  exact exclude_one hf hh hL hg (firstTest L) _ (fun _ => second_plane hL.pos hh)

end HeineShephard.Spectral.Robin
