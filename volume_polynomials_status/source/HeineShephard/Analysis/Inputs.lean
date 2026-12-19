module

public import HeineShephard.Analysis.Factor

/-!
# Shared statements for the spectral and transform arguments

The large interval is translated to [0,L]. Its eigenvector is normalized by
its integral so the value of its transform at frequency zero is exactly one.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Filter MeasureTheory Set
open scoped Topology Real

structure SymbolLaws : Prop where
  analytic : ∀ w : ℂ, AnalyticAt ℝ (fun x : H × ℂ => hat (kernel x.1) x.2) (0, w)
  entire : ∀ h : H, Differentiable ℂ (hat (kernel h))
  real : ∀ (h : H) (t : ℝ), hat (kernel h) t = (symbol h t : ℂ)
  even : ∀ (h : H) (w : ℂ), hat (kernel h) (-w) = hat (kernel h) w
  mean : ∀ h : H, symbol h 0 = 2
  cont : ∀ h : H, Continuous (kernel h)
  symm : ∀ (h : H) (x : ℝ), kernel h (-x) = kernel h x
  supp : ∀ (h : H) (x : ℝ), x ∉ Icc (-2 : ℝ) 2 → kernel h x = 0
  unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : H in 𝓝 0, ∀ x : ℝ, |kernel h x - kernel 0 x| < ε
  triangle : ∀ x : ℝ, kernel 0 x = max 0 (1 - |x| / 2)

structure EigenData (L : ℝ) (p : Parameter) (f : ℝ → ℝ) : Prop where
  large : 4 ≤ L
  lo : 1 ≤ symbol p.2 p.1
  hi : symbol p.2 p.1 ≤ 2 - 1 / L ^ 2
  pos : 0 < p.1
  freq : p.1 * L ≤ 3 * π / 2
  mem : MemLp f 2 volume
  supp : ∀ᵐ x : ℝ, x ∉ Icc 0 L → f x = 0
  symm : ∀ᵐ x : ℝ, f (L - x) = f x
  mean : ∫ x : ℝ, f x = 1
  bound : ∫ x : ℝ, (f x) ^ 2 ≤ 1
  equation : ∀ᵐ x : ℝ, x ∈ Icc 0 L → conv (kernel p.2) f x = symbol p.2 p.1 * f x

structure SpectralLaw (T : ℝ → H → ℝ) : Prop where
  eigen : ∀ᶠ x in atTop ×ˢ 𝓝 (0 : H), ∃ θ : ℝ, ∃ f : ℝ → ℝ,
    T x.1 x.2 = symbol x.2 θ ∧ EigenData x.1 (θ, x.2) f
  lower : ∀ᶠ x in atTop ×ˢ 𝓝 (0 : H), T x.1 x.2 / (1 + ‖x.2‖ ^ 2) ≤ lam (x.1 / 2)
  attained : ∃ g : ℝ → H, Tendsto g atTop (𝓝 0) ∧
    ∀ᶠ L in atTop, T L (g L) / (1 + ‖g L‖ ^ 2) = lam (L / 2)

end HeineShephard.Spectral

