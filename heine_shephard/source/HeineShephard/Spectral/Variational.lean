module

public import HeineShephard.Spectral.Lemma56

/-! # Centered Rayleigh quotients

The scalar peak used in Lemma 5.6 is the supremum over all nonzero
real test functions in the original centered interval. For the small
perturbations in the lemma, it is also the largest eigenvalue of the
compressed convolution in the almost-everywhere sense. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

def rayleighValues (r : ℝ) (g : ℝ → ℝ) : Set ℝ :=
  {t | ∃ f : ℝ → ℝ, Window (-r) r f ∧ 0 < sqNorm f ∧ t = sqNorm (conv f g) / sqNorm f}

def compressedEigenvalues (r : ℝ) (g : ℝ → ℝ) : Set ℝ :=
  {t | ∃ f : ℝ → ℝ, Window (-r) r f ∧ 0 < sqNorm f ∧
    ∀ᵐ x : ℝ, x ∈ Icc (-r) r → conv (conv g g) f x = t * f x}

variable {L : ℝ} {h : H}

theorem loss_reverse (L : ℝ) (h : H) (t : ℝ) :
    t ∈ rayleighValues (L/2) (profile h) ↔ 2 - t ∈ losses L h := by
  constructor
  · rintro ⟨f,hf,hp,rfl⟩
    have hx := hf.uncenter
    have hn : ‖hx.wrap‖^2 = sqNorm f := by rw [hx.sq_wrap,sqNorm_translate]
    have he : hx.wrap ≠ 0 := by intro he; simp [he] at hn;linarith
    refine ⟨hx.wrap,he,?_⟩
    rw [B_eq,real_inner_self_eq_norm_sq,Q_diag,hn,
      conv_congr hx.coe_wrap (EventuallyEq.refl _ _),conv_translate,sqNorm_translate]
    field_simp
  · rintro ⟨f,hf,he⟩
    have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf)
    refine ⟨_,f.window.center,?_,?_⟩
    · rw [sqNorm_translate,Band.norm_sq]
      exact hp
    rw [conv_translate,sqNorm_translate,sqNorm_translate,← Q_diag,Band.norm_sq]
    rw [B_eq,real_inner_self_eq_norm_sq,eq_div_iff hp.ne'] at he
    rw [eq_div_iff hp.ne']
    linarith

theorem rayleigh_bdd (L : ℝ) (h : H) :
    2 * mass h ∈ upperBounds (rayleighValues (L/2) (profile h)) := by
  rintro _ ⟨f,hf,hp,rfl⟩
  have ht := hf.young_length (profile_window h) (by norm_num)
  rw [profile_sq] at ht
  rw [div_le_iff₀ hp,mass]
  linarith only [ht]

theorem rayleigh_nonempty (hl : 0 < L) (h : H) :
    (rayleighValues (L/2) (profile h)).Nonempty := by
  refine ⟨_,_,(test_window L).center,?_,rfl⟩
  rw [sqNorm_translate,norm_test hl]
  exact half_pos hl

theorem centered_peak (hl : 0 < L) (h : H) :
    IsLUB (rayleighValues (L/2) (profile h)) (peak L h) := by
  obtain ⟨r,hr⟩ := rayleigh_nonempty hl h
  have hb : BddBelow (losses L h) := by
    refine ⟨2-2*mass h,?_⟩
    intro t ht
    have hx := rayleigh_bdd L h (show 2-t ∈ rayleighValues (L/2) (profile h) from
      (loss_reverse L h _).mpr (by rwa [sub_sub_cancel]))
    linarith
  rw [peak,firstLoss]
  constructor
  · intro t ht
    linarith [csInf_le hb ((loss_reverse L h t).mp ht)]
  intro t ht
  rw [sub_le_comm]
  apply le_csInf ⟨_,(loss_reverse L h _).mp hr⟩
  intro x hx
  have hu := ht (show 2-x ∈ rayleighValues (L/2) (profile h) from
    (loss_reverse L h _).mpr (by rwa [sub_sub_cancel]))
  linarith

theorem eigenvalues_subset (L : ℝ) (h : H) :
    compressedEigenvalues (L/2) (profile h) ⊆ rayleighValues (L/2) (profile h) := by
  rintro t ⟨f,hf,hp,he⟩
  refine ⟨f,hf,hp,?_⟩
  rw [eq_div_iff hp.ne',← product_self (conv f (profile h)),hf.even_inner (profile_window h) hf (profile_even h)]
  unfold product sqNorm
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he,hf.supp] with x hx h₀
  by_cases hm : x ∈ Icc (-(L/2)) (L/2)
  · rw [hx hm]
    ring
  simp [h₀ hm]

theorem centered_top (hL : long L) (hh : small h) :
    IsGreatest (compressedEigenvalues (L/2) (profile h)) (peak L h) := by
  obtain ⟨f,hf⟩ := principal_exists symbol_laws base_transform hL hh
  refine ⟨⟨_,f.window.center,?_,?_⟩,fun _ ht => (centered_peak hL.pos h).1
    (eigenvalues_subset L h ht)⟩
  · rw [sqNorm_translate,Band.norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf.nonzero)
  rw [conv_comm,conv_translate,conv_comm]
  filter_upwards [ae_translate hf.equation (L/2)] with x hx hmem
  apply hx
  simp only [mem_Icc] at hmem ⊢
  constructor <;> linarith

theorem centered_objective {r : ℝ} (hr : 0 < r) (h : H) :
    objective (2*r) h = sSup (rayleighValues r (profile h)) / (1 + ‖h‖^2) := by
  have hu := (centered_peak (show 0 < 2*r by positivity) h).csSup_eq (rayleigh_nonempty (by positivity) h)
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),objective] using
    congrArg (fun a => a / (1+‖h‖^2)) hu.symm

/-! ## The two low variational levels

The first nonzero frequency on the period L+2 already gives the
asymptotically sharp constant in the lower estimate used in Lemma 5.6.
Subtracting a principal vector to kill the mean preserves the shifted
form on its orthogonal complement and increases the norm. -/

open Real

theorem small.multiplier (hh : small h) (t : ℝ) :
    3/5 * t^2 / (1+8^2*t^2) ≤ deficit h t ∧ deficit h t ≤ 3/4 * t^2 := by
  refine ⟨?_,hh.upper symbol_laws base_transform _⟩
  rw [div_le_iff₀ (by positivity)]
  rcases le_total |t| (1/4) with ht|ht
  · have hn := hh.near symbol_laws base_transform ht
    exact hn.trans (le_mul_of_one_le_right (le_trans (by positivity) hn)
      (by nlinarith [sq_nonneg t]))
  have hf := hh.far base_transform ht
  linarith [mul_le_mul_of_nonneg_right hf (sq_nonneg t),sq_nonneg t]

theorem small.first_level (hh : small h) (hL : long L) :
    0 < firstLoss L h ∧ firstLoss L h ≤ 3/4 * (π/L)^2 := by
  refine ⟨hL.gap_pos.trans_le (first_bounds symbol_laws base_transform hL hh).1,?_⟩
  have hp : 0 < sqNorm (test L) := (norm_test hL.pos).symm ▸ half_pos hL.pos
  let q := sqNorm (conv (test L) (profile h)) / sqNorm (test L)
  have hq : q ∈ rayleighValues (L/2) (profile h) := by
    refine ⟨_,(test_window L).center,?_,?_⟩
    · rwa [sqNorm_translate]
    rw [conv_translate,sqNorm_translate,sqNorm_translate]
  apply (csInf_le (s := losses L h) ⟨_,losses_bdd symbol_laws base_transform hL hh⟩
    ((loss_reverse L h q).mp hq)).trans
  have hu := sine_bound symbol_laws base_transform hL hh
  unfold loss at hu
  rw [sub_le_comm,le_div_iff₀ hp]
  linarith

def bandEdge (L : ℝ) := 3/5 * (2*π/(L+2))^2

theorem small.band_above (hh : small h) (hL : long L) : 2 * firstLoss L h ≤ bandEdge L := by
  have hp := hL.pos
  unfold long at hL
  have hc : 8/5 * (π/L) ≤ 2*π/(L+2) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
    nlinarith [pi_pos]
  unfold bandEdge
  linarith [pow_le_pow_left₀ (by positivity) hc 2,(hh.first_level hL).2,sq_nonneg (π/L)]

variable {f g : Signal L}

theorem small.mean_zero_band (hh : small h) (hL : long L) (hg : mean L g = 0) :
    bandEdge L * ‖g‖^2 ≤ B L h g g := by
  have hp := hL.pos
  have hn : 2*π/(L+2) ≤ 1/10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold long at hL
    linarith [pi_lt_four]
  have hu := g.window.first_band (h := h) symbol_laws (show 0 < L+2 by positivity) le_rfl
    (fun j hj => hh.lower_band symbol_laws base_transform (by positivity) hn
      (freq_lower (by positivity) hj))
  rw [B_diag,← Band.norm_sq,bandEdge]
  rw [← mean_eq,hg] at hu
  simpa using hu

theorem Principal.orthogonal_band (hf : Principal h f) (hh : small h) (hL : long L)
    (hg : ⟪f,g⟫ = 0) : bandEdge L * ‖g‖^2 ≤ B L h g g := by
  let a := mean L g
  have hm : mean L (g-a • f) = 0 := by
    rw [map_sub,map_smul,hf.normalized,smul_eq_mul,mul_one]
    exact sub_self _
  have hn : ‖g‖^2 ≤ ‖g-a • f‖^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right g f a,real_inner_comm f g,hg,mul_zero,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hj : J L h (g-a • f) (g-a • f) = J L h g g := by
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,J_symm h g f,hf.eigen,
      mul_zero,sub_zero]
  have hb := hh.mean_zero_band hL hm
  have hu := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ bandEdge L - firstLoss L h from by
      linarith [hh.band_above hL,(hh.first_level hL).1])
  rw [J_eq,J_eq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hj
  linarith

def orthogonalLosses (h : H) (f : Signal L) : Set ℝ :=
  {r | ∃ g : Signal L, ⟪f,g⟫ = 0 ∧ g ≠ 0 ∧ r = B L h g g / ‖g‖^2}

def secondLoss (h : H) (f : Signal L) := sInf (orthogonalLosses h f)

theorem Principal.orthogonal_nonempty (hf : Principal h f) (hL : long L) :
    (orthogonalLosses h f).Nonempty := by
  let q := (test'_window L).wrap
  have hp := hL.pos
  have hn : q ≠ 0 := by
    have he : ‖q‖^2 = L/2 * (π/L)^2 := by
      rw [show q = _ from rfl,(test'_window L).sq_wrap,norm_test' hp,norm_test hp]
    intro hq
    rw [hq,norm_zero,zero_pow (by decide)] at he
    exact (show 0 < L/2 * (π/L)^2 by positivity).ne he
  have hm : mean L q = 0 := by
    rw [mean,average_wrap]
    have hu := hat_test_derivative hp 0
    rw [Complex.ofReal_zero,hat_freq_zero] at hu
    simpa using hu
  let a := ⟪f,q⟫ / ‖f‖^2
  refine ⟨_,q-a • f,?_,?_,rfl⟩
  · rw [inner_sub_right,real_inner_smul_right f f a,real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hf.nonzero))).symm
  intro he
  have hm' := congrArg (mean L) (sub_eq_zero.mp he)
  rw [hm,map_smul,hf.normalized,smul_eq_mul,mul_one] at hm'
  rw [← hm',zero_smul,sub_zero] at he
  exact hn he

theorem Principal.second_level (hf : Principal h f) (hh : small h) (hL : long L) :
    0 < 2 * firstLoss L h ∧ 2 * firstLoss L h ≤ bandEdge L ∧ bandEdge L ≤ secondLoss h f := by
  refine ⟨mul_pos (by norm_num) (hh.first_level hL).1,hh.band_above hL,?_⟩
  apply le_csInf (hf.orthogonal_nonempty hL)
  rintro _ ⟨g,hg,hn,rfl⟩
  rw [le_div_iff₀ (by positivity)]
  exact hf.orthogonal_band hh hL hg

theorem bandEdge_limit : Tendsto (fun r : ℝ => r^2 * bandEdge (2*r)) atTop (𝓝 (3*π^2/5)) := by
  have ht : Tendsto (fun r : ℝ => 1+1/r) atTop (𝓝 (1+0)) :=
    by simpa only [one_div] using (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hu := (tendsto_const_nhds (x := 3*π^2/5)).div (ht.pow 2) (by norm_num)
  simp only [add_zero,one_pow,div_one] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  dsimp [bandEdge]
  field_simp

/-- The uniform liminf estimate of Lemma 5.6, with the quantifier over
all sufficiently small short-profile perturbations inside the limit. -/
theorem second_level_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ h : H, small h → ∀ f : Signal (2*r), Principal h f →
      3*π^2/5 - ε ≤ r^2 * secondLoss h f := by
  filter_upwards [eventually_ge_atTop (100:ℝ),
    bandEdge_limit.eventually (lt_mem_nhds (sub_lt_self _ hε))] with r hr hl
  intro h hh f hf
  exact hl.le.trans (mul_le_mul_of_nonneg_left
    (hf.second_level hh (by unfold long; linarith)).2.2 (sq_nonneg _))

end HeineShephard.Spectral
