module

public import HeineShephard.Operator.RobinEnumeration
public import HeineShephard.Spectral.Euler

/-!
# The Green operator on the Hilbert space of supported functions

A cutoff of the kernel anywhere beyond 2r leaves every matrix element
unchanged. Evenness gives self-adjointness. The compressed multiplier
is exactly (I−E)/s².
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

namespace HeineShephard.Spectral.Robin

abbrev Space (r : ℝ) := Band (-r) r

def cutoff (s R : ℝ) := truncate (-R) R (green s)

theorem cutoff_window (s R : ℝ) : Window (-R) R (cutoff s R) :=
  truncate_window (continuous_green s) _ _

theorem cutoff_even (s R : ℝ) : mirror (cutoff s R) = cutoff s R := by
  funext x
  have he : -x ∈ Icc (-R) R ↔ x ∈ Icc (-R) R := by simp only [mem_Icc]; grind
  by_cases hx : x ∈ Icc (-R) R <;> simp [mirror,cutoff,truncate,green,hx,he]

variable {r s R t : ℝ} {f : ℝ → ℝ}

theorem cutoff_conv (hf : Window (-r) r f) (s : ℝ) (hR : 2*r ≤ R)
    {x : ℝ} (hx : x ∈ Icc (-r) r) :
    conv f (cutoff s R) x = response r s f x := by
  rw [← conv_eq hf s hx]
  apply integral_congr_ae
  filter_upwards [hf.supp] with y hy
  by_cases hm : y ∈ Icc (-r) r
  · have ht : x-y ∈ Icc (-R) R := by simp only [mem_Icc] at hx hm ⊢; constructor <;> linarith
    simp [cutoff,truncate,ht]
  simp [hy hm]

def applyGreen (s : ℝ) (x : Space r) : Space r :=
  compress (-r) r (conv x.val (cutoff s (2*r))) (x.window.convolve (cutoff_window _ _)).mem

theorem green_pairing (s : ℝ) (x y : Space r) (hR : 2*r ≤ R) :
    ⟪applyGreen s x,y⟫ = product (conv x.val (cutoff s R)) y.val := by
  rw [applyGreen,compress_inner]
  apply integral_congr_ae
  filter_upwards [y.window.supp] with z hz
  by_cases hm : z ∈ Icc (-r) r
  · rw [cutoff_conv x.window s le_rfl hm,cutoff_conv x.window s hR hm]
  simp [hz hm]

theorem green_symmetric (s : ℝ) (x y : Space r) :
    ⟪applyGreen s x,y⟫ = ⟪x,applyGreen s y⟫ := by
  rw [real_inner_comm (applyGreen s y) x,green_pairing s x y le_rfl,green_pairing s y x le_rfl,
    product_symm _ x.val,product_conv,product_conv,mirror_conv,cutoff_even,
    x.window.assoc (cutoff_window _ _) y.window.mirror_mem,conv_comm (mirror y.val)]

def operator (r s : ℝ) : Space r →ₗ[ℝ] Space r where
  toFun := applyGreen s
  map_add' x y := by
    apply ext_inner_right ℝ
    intro z
    rw [green_symmetric,inner_add_left,inner_add_left,green_symmetric s x,green_symmetric s y]
  map_smul' c x := by
    apply ext_inner_right ℝ
    intro z
    rw [green_symmetric,real_inner_smul_left x _ c,RingHom.id_apply,
      real_inner_smul_left (applyGreen s x) z c,green_symmetric]

theorem symmetric (s : ℝ) (x y : Space r) : ⟪operator r s x,y⟫ = ⟪x,operator r s y⟫ :=
  green_symmetric s x y

theorem operator_ae (s : ℝ) (x : Space r) :
    (operator r s x).val =ᵐ[volume] truncate (-r) r (response r s x.val) := by
  have he := compress_ae (-r) r (x.window.convolve (cutoff_window s (2*r))).mem
  refine he.trans ?_
  filter_upwards with y
  by_cases hm : y ∈ Icc (-r) r
  · simp [truncate,hm,cutoff_conv x.window s le_rfl hm]
  simp [truncate,hm]

theorem operator_eq_iff (x : Space r) :
    operator r s x = t • x ↔
      ∀ᵐ y, y ∈ Icc (-r) r → response r s x.val y = t * x.val y := by
  have hs : (t • x : Space r).val =ᵐ[volume] t • (x.val : ℝ → ℝ) := Lp.coeFn_smul _ _
  have he := operator_ae s x
  constructor
  · intro h
    rw [h] at he
    filter_upwards [hs,he] with y hy hz hm
    exact ((indicator_of_mem hm _).symm.trans hz.symm).trans hy
  intro h
  apply Band.ext
  refine he.trans (EventuallyEq.trans ?_ hs.symm)
  filter_upwards [h,x.window.supp] with y hy hz
  by_cases hm : y ∈ Icc (-r) r <;> simp [truncate,hm,hy,hz]

theorem compression_on_space (s : ℝ) (x : Space r) :
    compression r s x.val =ᵐ[volume] (fun y => (x.val y - (operator r s x).val y)/s^2) := by
  refine (compression_eq x.window s).trans ?_
  filter_upwards [operator_ae s x,x.window.supp] with y hy h₀
  by_cases hm : y ∈ Icc (-r) r
  · simp [truncate,hm,hy,multiplier,conv_eq x.window s hm]
  simp [truncate,hm,hy,h₀ hm]

end HeineShephard.Spectral.Robin
