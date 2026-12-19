module

public import HeineShephard.Curvature.Basis

/-!
# Reproducing kernels in rational spherical harmonics

The orthogonal basis need not be normalized. Its squared norms are the
rational numbers γ of (4.6). We compute the zonal harmonic in that basis.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial MeasureTheory Metric Module
open scoped RealInnerProductSpace

variable {d l m N : ℕ} {F : ℕ → Poly d}

abbrev HarmonicSpace (d l : ℕ) := sphericalHarmonicSubmodule (Fin d) l

def value (p : Poly d) (u : Sphere d) : ℝ := eval u.val (castPoly p)

def energy (p : Poly d) : ℚ := sphereMean (p ^ 2)

def zonal (l : ℕ) (u v : Sphere d) : ℝ :=
  (zonalHarmonic l u : C(Sphere d, ℝ)) v

@[simp]
theorem sphereEval_cast (p : Poly d) (u : Sphere d) :
    sphereEval (castPoly p) u = value p u := sphereEval_apply _ _

@[fun_prop]
theorem continuous_value (p : Poly d) : Continuous (value p) := by
  simp_rw [← show ⇑(sphereEval (castPoly p)) = value p from funext (sphereEval_cast p)]
  exact (sphereEval _).continuous

theorem integral_value_mul (hd : 0 < d) (p q : Poly d) :
    (∫ u, value p u * value q u ∂σ d) = (sphereMean (p * q) : ℚ) := by
  simpa only [value, castPoly, map_mul] using integral_sphere_eval_rat hd (p * q)

theorem integral_harmonic_mul {p q : Poly d} (hp : p ∈ harmonicSubmodule (Fin d) ℚ l)
    (hq : q ∈ harmonicSubmodule (Fin d) ℚ m) (hlm : l ≠ m) :
    (∫ u, value p u * value q u ∂σ d) = 0 := by
  simpa only [sphereEval_cast] using
    integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne (cast_harmonic hp)
      (cast_harmonic hq) hlm

theorem energy_pos (hd : 0 < d) {p : Poly d} (hp : p ∈ harmonicSubmodule (Fin d) ℚ l)
    (hne : p ≠ 0) : 0 < (energy p : ℝ) := by
  have : NeZero d := ⟨hd.ne'⟩
  let v : HarmonicSpace d l :=
    ⟨sphereEval (castPoly p), sphereEval_mem_sphericalHarmonicSubmodule (cast_harmonic hp)⟩
  have hv : v ≠ 0 := by
    intro he
    have h := (mem_harmonicSubmodule_iff.mp (cast_harmonic hp)).1.eq_zero_of_sphereEval_eq_zero
      (congrArg Subtype.val he)
    exact hne (castPoly_injective (h.trans (map_zero _).symm))
  have h := real_inner_self_pos.mpr (show sphericalHarmonicEquivLp l v ≠ 0 by simpa using hv)
  rw [inner_sphericalHarmonicEquivLp_eq_integral] at h
  simpa only [v, sphereEval_cast, integral_value_mul hd, energy, pow_two] using h

namespace RationalBasis

variable (R : RationalBasis d l N F)

def element (b : Fin N) : HarmonicSpace d l :=
  ⟨sphereEval (castPoly (F b)),
    sphereEval_mem_sphericalHarmonicSubmodule (cast_harmonic (R.harmonic b b.isLt))⟩

@[simp]
theorem element_apply (b : Fin N) (u : Sphere d) :
    (R.element b : C(Sphere d, ℝ)) u = value (F b) u := sphereEval_cast _ _

include R in
theorem pair (hd : 0 < d) {b c : ℕ} (hb : b < N) (hc : c < N) :
    (∫ u, value (F b) u * value (F c) u ∂σ d) =
      if b = c then (energy (F b) : ℝ) else 0 := by
  rw [integral_value_mul hd]
  split
  next h => simp [h, energy, sq]
  next h => rw [R.orthogonal b c hb hc h, Rat.cast_zero]

include R in
theorem energy_pos (hd : 0 < d) (b : Fin N) : 0 < (energy (F b) : ℝ) :=
  Curvature.energy_pos hd (R.harmonic b b.isLt) (R.nonzero b b.isLt)

theorem inner_sum_element (hd : 0 < d) (c : Fin N → ℝ) (b : Fin N) :
    ⟪sphericalHarmonicEquivLp l (∑ j, c j • R.element j),
      sphericalHarmonicEquivLp l (R.element b)⟫ = c b * energy (F b) := by
  have hs (r : ℝ) (x y : sphericalHarmonicLpSubmodule (Fin d) l) : ⟪r • x, y⟫ = r * ⟪x, y⟫ := by
    exact real_inner_smul_left x y r
  rw [map_sum, sum_inner, Finset.sum_eq_single b]
  · rw [map_smul, hs, inner_sphericalHarmonicEquivLp_eq_integral]
    simp only [element_apply, R.pair hd b.isLt b.isLt, ↓reduceIte]
  · intro j _ hj
    rw [map_smul, hs, inner_sphericalHarmonicEquivLp_eq_integral]
    simp only [element_apply, R.pair hd j.isLt b.isLt, ite_eq_right (Fin.val_ne_of_ne hj), mul_zero]
  · simp

theorem independent (hd : 0 < d) : LinearIndependent ℝ R.element := by
  refine Fintype.linearIndependent_iff.mpr fun c hc b => ?_
  have h := R.inner_sum_element hd c b
  rw [hc, map_zero, inner_zero_left] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (R.energy_pos hd b).ne'

theorem sum_repr (hd : 0 < d) (Y : HarmonicSpace d l) :
    ∃ c : Fin N → ℝ, ∑ b, c b • R.element b = Y := by
  have : NeZero d := ⟨hd.ne'⟩
  have hN : Fintype.card (Fin N) = finrank ℝ (HarmonicSpace d l) := by
    rw [Fintype.card_fin, R.cardinal, harmonicDim_eq ℝ, finrank_sphericalHarmonicSubmodule]
  let e := basisOfLinearIndependentOfCardEqFinrank' _ (R.independent hd) hN
  exact ⟨fun b => e.repr Y b, by simpa only [e, coe_basisOfLinearIndependentOfCardEqFinrank'] using e.sum_repr Y⟩

include R in
theorem zonal_eq_sum (hd : 0 < d) (u v : Sphere d) :
    zonal l u v = ∑ b : Fin N, value (F b) u / (energy (F b) : ℝ) * value (F b) v := by
  obtain ⟨c, hc⟩ := R.sum_repr hd (zonalHarmonic l u)
  have he (b : Fin N) : c b = value (F b) u / (energy (F b) : ℝ) := by
    rw [eq_div_iff (R.energy_pos hd b).ne', ← R.inner_sum_element hd, hc,
      inner_sphericalHarmonicEquivLp_zonalHarmonic, R.element_apply]
  unfold zonal
  rw [← hc]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, R.element_apply, he]

end RationalBasis

end HeineShephard.Curvature
