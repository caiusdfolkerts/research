module

public import HeineShephard.Spectral.Correlation
public import HeineShephard.Spectral.Principal

/-! Identification of the variational equation with the compressed
convolution equation, and reflection symmetry of the normalized
principal vector. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace HeineShephard.Spectral

variable {a b L : ℝ} {u v : ℝ → ℝ}

theorem truncated_mem (a b : ℝ) (hu : MemLp u 2 volume) :
    Window a b (truncate a b u) :=
  ⟨hu.indicator measurableSet_Icc.nullMeasurableSet,
    Eventually.of_forall (fun _ h => Set.indicator_of_notMem h _)⟩

def compress (a b : ℝ) (u : ℝ → ℝ) (hu : MemLp u 2 volume) : Band a b :=
  (truncated_mem a b hu).wrap

theorem compress_ae (a b : ℝ) (hu : MemLp u 2 volume) :
    (compress a b u hu).val =ᵐ[volume] truncate a b u := (truncated_mem a b hu).coe_wrap

theorem compress_inner (hu : MemLp u 2 volume) (g : Band a b) :
    ⟪compress a b u hu,g⟫ = product u g.val := by
  rw [← Band.inner_eq]
  apply integral_congr_ae
  filter_upwards [compress_ae a b hu,g.window.supp] with x hx hg
  by_cases hm : x ∈ Icc a b <;> simp [hx,truncate,hm,hg]

theorem compress_eq (hu : MemLp u 2 volume) (g : Band a b) (r : ℝ)
    (h : ∀ z : Band a b, product u z.val = r * ⟪g,z⟫) :
    compress a b u hu = r • g := by
  apply ext_inner_right ℝ
  intro z
  rw [compress_inner,h]
  exact (real_inner_smul_left _ _ _).symm

theorem compressed_equation (hu : MemLp u 2 volume) (g : Band a b) (r : ℝ)
    (h : ∀ z : Band a b, product u z.val = r * ⟪g,z⟫) :
    ∀ᵐ x : ℝ, x ∈ Icc a b → u x = r * g.val x := by
  have he := compress_ae a b hu
  rw [compress_eq hu g r h] at he
  filter_upwards [he,Lp.coeFn_smul r g.val] with x hx h' hmem
  have h₁ : (r • g.val : L2R) x = u x := hx.trans (Set.indicator_of_mem hmem _)
  exact h₁.symm.trans h'

theorem Window.reflect (hf : Window 0 L u) : Window 0 L (fun x => u (L-x)) := by
  refine ⟨hf.mem.comp_measurePreserving (volume.measurePreserving_sub_left L),?_⟩
  filter_upwards [ae_reflect hf.supp L] with x hx h
  apply hx
  simp only [mem_Icc] at h ⊢
  grind

theorem conv_reflect (f g : ℝ → ℝ) (L : ℝ) :
    conv (fun x => f (L-x)) (mirror g) = fun x => conv f g (L-x) := by
  funext x
  unfold conv mirror
  rw [← integral_sub_left_eq_self (fun t => f t * g (L-x-t)) volume L]
  congr 1
  funext t
  rw [show L-x-(L-t) = -(x-t) by ring]

theorem sqNorm_reflect (f : ℝ → ℝ) (L : ℝ) :
    sqNorm (fun x => f (L-x)) = sqNorm f :=
  integral_sub_left_eq_self (fun x => f x ^ 2) volume L

variable {f : Signal L} {h : H}

theorem Q_convolution (h : H) (f g : Signal L) :
    Q L h f g = product (conv (kernel h) f.val) g.val := by
  rw [Q_eq,← product_inner,kernel,← f.window.even_inner (profile_window h) g.window (profile_even h)]
  exact integral_congr_ae ((synthesis_ae h f).mul (synthesis_ae h g))

theorem Principal.equation (hf : Principal h f) :
    ∀ᵐ x : ℝ, x ∈ Icc 0 L → conv (kernel h) f.val x = peak L h * f.val x := by
  have hm := (((profile_window h).convolve (profile_window h)).convolve f.window).mem
  exact compressed_equation hm f (peak L h) (fun z => (Q_convolution h f z).symm.trans (hf.Q z))

theorem Principal.symmetry (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : long L) (hh : small h) : ∀ᵐ x : ℝ, f.val (L-x) = f.val x := by
  let g := f.window.reflect.wrap
  have he : g.val =ᵐ[volume] (fun x => f.val (L-x)) := f.window.reflect.coe_wrap
  have hm : mean L g = 1 := by
    rw [mean_eq,integral_congr_ae he,integral_sub_left_eq_self,← mean_eq,hf.normalized]
  have hg : ‖g‖^2 = ‖f‖^2 := by
    rw [← Band.norm_sq,← Band.norm_sq,ae_sqNorm he,sqNorm_reflect]
  have he' : conv g.val (profile h) = fun x => conv f.val (profile h) (L-x) :=
    (conv_congr he (show profile h =ᵐ[volume] mirror (profile h) from (profile_even h).mono (fun _ hx => hx.symm))).trans
      (conv_reflect _ _ _)
  have hq : Spectral.Q L h g g = Spectral.Q L h f f := by
    rw [Q_diag,Q_diag,he',sqNorm_reflect]
  have hz : J L h g g = 0 := by
    rw [J_peak,real_inner_self_eq_norm_sq,hg,hq,hf.diag,sub_self]
  have hgf := hf.unique_normalized s b hL hh hm hz
  rw [hgf] at he
  exact he.symm

end HeineShephard.Spectral
