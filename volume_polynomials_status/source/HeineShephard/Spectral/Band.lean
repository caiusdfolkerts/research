module

public import HeineShephard.Spectral.SineLoss
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! The Hilbert space of signals supported on a compact interval,
realized inside the ambient L² of the line. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

def supported (a b : ℝ) : Submodule ℝ L2R where
  carrier := {f | ∀ᵐ x : ℝ, x ∉ Icc a b → f x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))]
      with x hx using fun _ => hx
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf,hg,Lp.coeFn_add f g] with x hfx hgx hx h
    rw [hx,Pi.add_apply,hfx h,hgx h,add_zero]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf,Lp.coeFn_smul c f] with x hfx hx h
    rw [hx,Pi.smul_apply,hfx h,smul_zero]

abbrev Band (a b : ℝ) := ↥(supported a b)

theorem supported_closed (a b : ℝ) : IsClosed (supported a b : Set L2R) := by
  apply IsSeqClosed.isClosed
  intro u f hu hf
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have he : ∀ᵐ x : ℝ, ∀ k, x ∉ Icc a b → u k x = 0 := ae_all_iff.mpr hu
  filter_upwards [hφ,he] with x hx hh hs
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (hh (φ i) hs).symm))

instance (a b : ℝ) : CompleteSpace (Band a b) := (supported_closed a b).completeSpace_coe

variable {a b L : ℝ}

theorem Band.window (f : Band a b) : Window a b f.val := ⟨Lp.memLp _,f.property⟩

theorem Band.norm_sq (f : Band a b) : sqNorm f.val = ‖f‖^2 := sqNorm_L2R f.val

theorem Band.inner_eq (f g : Band a b) : product f.val g.val = ⟪f,g⟫ := product_inner _ _

theorem Band.ext {f g : Band a b} (h : f.val =ᵐ[volume] g.val) : f = g :=
  Subtype.ext (Lp.ext h)

variable {f : ℝ → ℝ}

def Window.wrap (hf : Window a b f) : Band a b :=
  ⟨hf.mem.toLp f,(hf.congr hf.mem.coeFn_toLp.symm).supp⟩

theorem Window.coe_wrap (hf : Window a b f) : hf.wrap.val =ᵐ[volume] f := hf.mem.coeFn_toLp

theorem Window.sq_wrap (hf : Window a b f) : ‖hf.wrap‖ ^ 2 = sqNorm f := toLp_sq hf.mem

def meanVector (a b : ℝ) : Band a b :=
  (truncate_window (f := fun _ => 1) continuous_const a b).wrap

theorem meanVector_eq (a b : ℝ) :
    (meanVector a b).val =ᵐ[volume] truncate a b (fun _ => 1) :=
  Window.coe_wrap _

def average (a b : ℝ) : Band a b →L[ℝ] ℝ := innerSL ℝ (meanVector a b)

theorem average_eq (f : Band a b) : average a b f = ∫ x : ℝ, f.val x := by
  change ⟪meanVector a b,f⟫ = _
  rw [← Band.inner_eq]
  apply integral_congr_ae
  filter_upwards [meanVector_eq a b,f.window.supp] with x hx hf
  by_cases hs : x ∈ Icc a b <;> simp [hx,truncate,hs,hf]

theorem average_wrap (hf : Window a b f) : average a b hf.wrap = ∫ x : ℝ, f x := by
  rw [average_eq]
  exact integral_congr_ae hf.coe_wrap

theorem average_meanVector (hab : a ≤ b) : average a b (meanVector a b) = b-a := by
  rw [meanVector,average_wrap,truncate,integral_indicator measurableSet_Icc,setIntegral_const,
    Real.volume_real_Icc_of_le hab,smul_eq_mul,mul_one]

abbrev Signal (L : ℝ) := Band 0 L

def mean (L : ℝ) : Signal L →L[ℝ] ℝ := average 0 L

theorem mean_eq (f : Signal L) : mean L f = ∫ x : ℝ, f.val x := average_eq f


theorem mean_one_exists (hL : long L) : ∃ f : Signal L, mean L f = 1 := by
  refine ⟨L⁻¹ • meanVector 0 L,?_⟩
  rw [mean,map_smul,average_meanVector hL.pos.le,smul_eq_mul,sub_zero,inv_mul_cancel₀ hL.pos.ne']

abbrev Short := Band (-1) 1

def perturbBand : H →L[ℝ] Short :=
  perturbations.subtypeL.codRestrict (supported (-1) 1) (fun h => H.support h)

def short (h : H) : Short := uniform_window.wrap + perturbBand h

theorem short_eq (h : H) : (short h).val =ᵐ[volume] profile h := by
  change (⇑(uniform_window.wrap.val + h.val)) =ᵐ[volume] _
  exact (Lp.coeFn_add _ _).trans (uniform_window.coe_wrap.add (EventuallyEq.refl _ _))

theorem short_sq (h : H) : ‖short h‖^2 = 1 + ‖h‖^2 := by
  rw [← Band.norm_sq,ae_sqNorm (short_eq h),profile_sq]

end HeineShephard.Spectral
