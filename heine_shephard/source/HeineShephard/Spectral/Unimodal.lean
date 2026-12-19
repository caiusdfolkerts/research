module

public import HeineShephard.Spectral.Law
public import HeineShephard.Factor.Profiles

/-! The cone of symmetric, radially nonincreasing nonnegative
functions. The almost everywhere formulation fixes an arbitrary
reflection first, then tests almost every point. This is closed
under L² limits and is sufficient for the convolution comparison. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

structure Unimodal (c : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  compare : ∀ x y, (x-c)^2 ≤ (y-c)^2 → f y ≤ f x

structure AeUnimodal (c : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : ∀ᵐ x : ℝ, 0 ≤ f x
  reflect : ∀ t : ℝ, ∀ᵐ x : ℝ, (x-c)^2 ≤ (t-x-c)^2 → f (t-x) ≤ f x

variable {a b c d t : ℝ} {f g : ℝ → ℝ}

theorem Unimodal.ae (hf : Unimodal c f) : AeUnimodal c f :=
  ⟨Eventually.of_forall hf.nonneg,fun _ => Eventually.of_forall fun _ => hf.compare _ _⟩

theorem Unimodal.even (hf : Unimodal 0 f) : Function.Even f := by
  intro x
  exact le_antisymm (hf.compare _ _ (by simp)) (hf.compare _ _ (by simp))

theorem Unimodal.decreasing (hf : Unimodal 0 f) : AntitoneOn f (Ici 0) :=
  fun x hx _ _ hxy => hf.compare _ _ (by simpa using pow_le_pow_left₀ (mem_Ici.mp hx) hxy 2)

theorem AeUnimodal.congr (hf : AeUnimodal c f) (he : f =ᵐ[volume] g) : AeUnimodal c g := by
  constructor
  · exact (he.and hf.nonneg).mono fun _ hx => hx.1 ▸ hx.2
  intro t
  filter_upwards [hf.reflect t,he,ae_reflect he t] with x hx h₁ h₂
  rwa [← h₁,← h₂]

theorem AeUnimodal.symmetry (hf : AeUnimodal c f) : ∀ᵐ x : ℝ, f (2*c-x) = f x := by
  filter_upwards [hf.reflect (2*c),ae_reflect (hf.reflect (2*c)) (2*c)] with x h₁ h₂
  rw [sub_sub_cancel] at h₂
  exact le_antisymm (h₁ (by linarith)) (h₂ (by linarith))

theorem AeUnimodal.even (hf : AeUnimodal 0 f) : ∀ᵐ x : ℝ, f (-x) = f x := by
  simpa using hf.symmetry

theorem AeUnimodal.add (hf : AeUnimodal c f) (hg : AeUnimodal c g) :
    AeUnimodal c (f + g) := by
  constructor
  · exact (hf.nonneg.and hg.nonneg).mono fun _ hx => add_nonneg hx.1 hx.2
  exact fun t => ((hf.reflect t).and (hg.reflect t)).mono fun _ hx he =>
    add_le_add (hx.1 he) (hx.2 he)

theorem AeUnimodal.smul (hf : AeUnimodal c f) (ht : 0 ≤ t) :
    AeUnimodal c (t • f) :=
  ⟨hf.nonneg.mono fun _ hx => mul_nonneg ht hx,
    fun y => (hf.reflect y).mono fun _ hx he => mul_le_mul_of_nonneg_left (hx he) ht⟩

theorem AeUnimodal.translate_by (hf : AeUnimodal c f) (t : ℝ) :
    AeUnimodal (c-t) (translate t f) := by
  refine ⟨ae_translate hf.nonneg t,?_⟩
  intro y
  filter_upwards [ae_translate (hf.reflect (y+2*t)) t] with x hx
  rw [show y+2*t-(x+t) = (y-x)+t by ring] at hx
  unfold translate
  intro he
  exact hx (by linarith)

theorem Unimodal.translate_by (hf : Unimodal c f) (t : ℝ) :
    Unimodal (c-t) (translate t f) :=
  ⟨fun _ => hf.nonneg _,fun _ _ he => hf.compare _ _ (by linarith)⟩

theorem unimodal_closed (c : ℝ) : IsClosed {f : L2R | AeUnimodal c f} := by
  apply IsSeqClosed.isClosed
  intro u f hu ht
  obtain ⟨φ,-,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  change ∀ n, AeUnimodal c (u n) at hu
  constructor
  · have hn := ae_all_iff.mpr fun n => (hu n).nonneg
    filter_upwards [hn,hφ] with x hx h
    exact ge_of_tendsto' h (fun i => hx (φ i))
  intro t
  have hr := ae_all_iff.mpr fun n => (hu n).reflect t
  filter_upwards [hr,hφ,ae_reflect hφ t] with x hx h₁ h₂ he
  exact le_of_tendsto_of_tendsto' h₂ h₁ (fun i => hx (φ i) he)

theorem unimodal_convex (c : ℝ) : Convex ℝ {f : L2R | AeUnimodal c f} := by
  intro f hf g hg x y hx hy _
  change AeUnimodal c f at hf
  change AeUnimodal c g at hg
  apply ((hf.smul hx).add (hg.smul hy)).congr
  exact ((Lp.coeFn_add _ _).trans ((Lp.coeFn_smul x f).add (Lp.coeFn_smul y g))).symm

theorem unimodal_zero (c : ℝ) : AeUnimodal c (0 : L2R) :=
  (show Unimodal c (0 : ℝ → ℝ) from ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩).ae.congr
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))).symm

theorem centered_mem (x : ℝ) : x ∈ Icc a b ↔ (x - (a+b)/2)^2 ≤ ((b-a)/2)^2 ∧ a ≤ b := by
  rw [mem_Icc]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)],hx.trans hy⟩
  · rintro ⟨hx,hy⟩
    constructor <;> nlinarith

theorem Unimodal.truncate (hf : Unimodal c f) (he : (a+b)/2 = c) :
    Unimodal c (Spectral.truncate a b f) := by
  constructor
  · intro x
    by_cases h : x ∈ Icc a b <;> simp [Spectral.truncate,h,hf.nonneg]
  intro x y hx
  by_cases hy : y ∈ Icc a b
  · have hm : x ∈ Icc a b := by
      rw [centered_mem,he] at hy ⊢
      exact ⟨hx.trans hy.1,hy.2⟩
    simpa [Spectral.truncate,hm,hy] using hf.compare _ _ hx
  · by_cases hm : x ∈ Icc a b <;> simp [Spectral.truncate,hm,hy,hf.nonneg]

theorem constant_truncated (a b r : ℝ) (hr : 0 ≤ r) :
    Unimodal ((a+b)/2) (truncate a b (fun _ => r)) :=
  (show Unimodal ((a+b)/2) (fun _ => r) from ⟨fun _ => hr,fun _ _ _ => le_rfl⟩).truncate rfl

theorem uniform_unimodal : Unimodal 0 uniform := by
  have hu := constant_truncated (-1) 1 (Real.sqrt 2)⁻¹ (by positivity)
  norm_num only [neg_add_cancel,zero_div] at hu
  exact hu

end HeineShephard.Spectral
