module

public import HeineShephard.Spectral.Constraint

/-! Lifting a short profile to an admissible perturbation and
computing the linear term in the short variable. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

variable {L c : ℝ} {h d : H} {P : Short} {f : Signal L}

theorem short_add (h d : H) : short (h+d) = short h + perturbBand d := by
  simp only [short,map_add,add_assoc]

theorem short_pairing (h d : H) : ⟪short h,perturbBand d⟫ = ⟪h,d⟫ := by
  have he := short_sq (h+d)
  rw [short_add,norm_add_sq_real,norm_add_sq_real,short_sq] at he
  have hu : ‖perturbBand d‖ = ‖d‖ := rfl
  rw [hu] at he
  linarith only [he]

theorem short_direction (h : H) (hu : AeUnimodal 0 P.val) :
    ∃ d : H, ∃ c : ℝ, perturbBand d = P - c • short h := by
  let c := (∫ x, P.val x) / Real.sqrt 2
  have hx : Window (-1) 1 (fun x => P.val x - c * profile h x) :=
    P.window.diff ((profile_window h).scale c)
  have he : ∀ᵐ x : ℝ, P.val (-x) - c * profile h (-x) = P.val x - c * profile h x := by
    filter_upwards [hu.even,profile_even h] with x h₁ h₂
    rw [h₁,h₂]
  have hm : (∫ x, P.val x - c * profile h x) = 0 := by
    rw [integral_sub P.window.integrable ((profile_window h).integrable.const_mul c),
      integral_const_mul,profile_mean,div_mul_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0),sub_self]
  obtain ⟨d,hd⟩ := perturbation_of_zero_mean hx he hm
  refine ⟨d,c,Band.ext ?_⟩
  change d.val =ᵐ[volume] (P.val - c • (short h).val : L2R)
  filter_upwards [hd,Lp.coeFn_sub P.val (c • (short h).val),Lp.coeFn_smul c (short h).val,
    short_eq h] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,h₃,Pi.smul_apply,smul_eq_mul,h₄]

theorem short_entry (hh : AeUnimodal 0 (profile h)) (hu : AeUnimodal 0 P.val)
    (hd : perturbBand d = P - c • short h) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, AeUnimodal 0 (profile (h + t • d)) := by
  have hc : Continuous (fun t : ℝ => 1 - t*c) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [ht.eventually (lt_mem_nhds (by simp : 0 < 1 - (0:ℝ)*c)),
    self_mem_nhdsWithin] with t ht ht'
  change (0:ℝ) < t at ht'
  have hv : short (h+t • d) = (1-t*c) • short h + t • P := by
    rw [short_add,map_smul,hd,smul_sub,smul_smul,sub_smul (1:ℝ) (t*c) (short h),one_smul ℝ (short h)]
    abel
  have hx := ((hh.congr (short_eq h).symm).smul ht.le).add (hu.smul ht'.le)
  apply hx.congr
  apply EventuallyEq.trans _ (short_eq _)
  rw [hv]
  exact ((Lp.coeFn_add _ _).trans
    ((Lp.coeFn_smul (1-t*c) (short h).val).add (Lp.coeFn_smul t P.val))).symm

def shortValue (h : H) (f : Signal L) := objective L h * ‖f‖^2

def ShortImage (h : H) (f : Signal L) (P : Short) : Prop :=
  ∀ v : Short, ⟪P,v⟫ = ⟪synthesis L h f,channel L v f⟫

theorem ShortImage.orthogonal (hp : ShortImage h f P) (hf : Principal h f) :
    ⟪P - shortValue h f • short h, short h⟫ = 0 := by
  rw [inner_sub_left,hp,real_inner_smul_left (short h) (short h) (shortValue h f),
    real_inner_self_eq_norm_sq,short_sq]
  change Q L h f f - shortValue h f * mass h = 0
  rw [hf.diag,shortValue]
  linarith only [congrArg (fun x => x * ‖f‖^2) (mass_objective L h)]

theorem ShortImage.variation_eq (hp : ShortImage h f P) (hf : Principal h f) (d : H) :
    (slope h d f - 2 * objective L h * ⟪h,d⟫) * ‖f‖^2 =
      2 * ⟪P - shortValue h f • short h,perturbBand d⟫ := by
  rw [sub_mul,hf.slope_mul,variation,inner_sub_left,hp,
    real_inner_smul_left (short h) (perturbBand d) (shortValue h f),short_pairing,shortValue]
  change 2 * ⟪synthesis L h f,channel L (perturbBand d) f⟫ - _ = _
  ring

end HeineShephard.Spectral
