module

public import Diagonal.Separation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Multiplicative errors for diagonal Rayleigh quotients on lattice grids -/

open Filter
open scoped Topology

namespace Diagonal.GridBounds
open Diagonal.Separation (energy)

variable {ι : Type*} [Fintype ι]

/-- Selection and multinomial normalization are both absorbed into $\ell$. -/
def linearValue (ℓ p : ι → ℝ) : ℝ := ∑ i, ℓ i * p i

noncomputable def ratio (h ℓ p : ι → ℝ) : ℝ := (linearValue ℓ p)^2 / energy h p

noncomputable def maxWeight [Nonempty ι] (h : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h

/-- The ceiling permits rational upper bounds when the input weights are rational. -/
noncomputable def errorCoefficient [Nonempty ι] (h : ι → ℝ) : ℕ :=
  ⌈Real.sqrt (maxWeight h * ∑ i, (h i)⁻¹)⌉₊

private lemma energy_nonneg (h p : ι → ℝ) (hh : ∀ i, 0 ≤ h i) : 0 ≤ energy h p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (sq_nonneg _)

private lemma sum_one_energy {h p : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hs : ∑ i, p i = 1) : 1 ≤ (∑ i, (h i)⁻¹) * energy h p := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := p) (f := fun i => (h i)⁻¹) (g := fun i => h i * (p i)^2) Finset.univ
    (fun i _ => (inv_pos.mpr (hh i)).le) (fun i _ => mul_nonneg (hh i).le (sq_nonneg _))
    (fun i _ => by rw [← mul_assoc, inv_mul_cancel₀ (hh i).ne', one_mul])
  simpa [hs, energy] using hc

private lemma energy_pos {h p : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hs : ∑ i, p i = 1) : 0 < energy h p := by
  have hc := sum_one_energy hh hs
  have he := energy_nonneg h p fun i => (hh i).le
  by_contra! hle
  rw [le_antisymm hle he, mul_zero] at hc
  norm_num at hc

private lemma length_add_le (h p e : ι → ℝ) (hh : ∀ i, 0 ≤ h i) :
    Real.sqrt (energy h (fun i => p i + e i)) ≤
      Real.sqrt (energy h p) + Real.sqrt (energy h e) := by
  let c : ℝ := ∑ i, h i * p i * e i
  have hcs : c ^ 2 ≤ energy h p * energy h e := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => mul_nonneg (hh i) (sq_nonneg _)
    · exact fun i _ => mul_nonneg (hh i) (sq_nonneg _)
    · intro i _
      exact le_of_eq (by ring)
  have he₁ := energy_nonneg h p hh
  have he₂ := energy_nonneg h e hh
  have hc : c ≤ Real.sqrt (energy h p) * Real.sqrt (energy h e) := by
    rw [← Real.sqrt_mul he₁]
    exact Real.le_sqrt_of_sq_le hcs
  have hex : energy h (fun i => p i + e i) = energy h p + 2*c + energy h e := by
    unfold energy c
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [hex]
  nlinarith [Real.sq_sqrt he₁, Real.sq_sqrt he₂]

private lemma max_le_coeff_sq_energy [Nonempty ι] {h p : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hs : ∑ i, p i = 1) :
    maxWeight h ≤ (errorCoefficient h : ℝ)^2 * energy h p := by
  have hmax (i : ι) : h i ≤ maxWeight h := Finset.le_sup' h (Finset.mem_univ i)
  have hm := (hh (Classical.arbitrary ι)).le.trans (hmax _)
  have hceil : Real.sqrt (maxWeight h * ∑ i, (h i)⁻¹) ≤ (errorCoefficient h : ℝ) :=
    Nat.le_ceil _
  have hc := (Real.sqrt_le_iff.mp hceil).2
  calc
    maxWeight h = maxWeight h * 1 := (mul_one _).symm
    _ ≤ maxWeight h * ((∑ i, (h i)⁻¹) * energy h p) :=
      mul_le_mul_of_nonneg_left (sum_one_energy hh hs) hm
    _ = (maxWeight h * ∑ i, (h i)⁻¹) * energy h p := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (energy_pos hh hs).le

/-- The comparison underlying the rational upper mesh bound. Both arrays are
ordinary coefficient probabilities. A one-sided comparison in every
coordinate suffices, including when some of the coordinates vanish. -/
theorem ratio_le_of_dominated [Nonempty ι] {h ℓ p q : ι → ℝ} {ρ : ℝ}
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (ht : ∑ i, q i = 1)
    (hρ : 1 ≤ ρ) (hdom : ∀ i, p i ≤ ρ * q i) :
    ratio h ℓ p ≤ (1 + (errorCoefficient h : ℝ) * (ρ - 1))^2 * ratio h ℓ q := by
  classical
  let e := fun i => ρ * q i - p i
  let H : ℝ := errorCoefficient h
  let f : ℝ := 1 + H * (ρ - 1)
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have hd : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have he (i) : 0 ≤ e i := sub_nonneg.mpr (hdom i)
  have hes : ∑ i, e i = ρ - 1 := by
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, ht, mul_one]
  have hmax (i : ι) : h i ≤ maxWeight h := Finset.le_sup' h (Finset.mem_univ i)
  have hm := (hh (Classical.arbitrary ι)).le.trans (hmax _)
  have hemax : energy h e ≤ maxWeight h * (ρ - 1)^2 := by
    calc
      energy h e ≤ ∑ i, maxWeight h * (e i)^2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _))
      _ = maxWeight h * ∑ i, (e i)^2 := (Finset.mul_sum ..).symm
      _ ≤ maxWeight h * (∑ i, e i)^2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => he i)) hm
      _ = _ := by rw [hes]
  have hep := energy_pos hh hs
  have heq := energy_pos hh ht
  have hen : Real.sqrt (energy h e) ≤ H * (ρ - 1) * Real.sqrt (energy h p) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc energy h e ≤ maxWeight h * (ρ - 1)^2 := hemax
         _ ≤ (H^2 * energy h p) * (ρ - 1)^2 :=
           mul_le_mul_of_nonneg_right (max_le_coeff_sq_energy hh hs) (sq_nonneg _)
         _ = _ := by simp only [mul_pow, Real.sq_sqrt hep.le]; ring
  have hl := length_add_le h p e (fun i => (hh i).le)
  have heid : energy h (fun i => p i + e i) = ρ^2 * energy h q := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [e]
    ring
  rw [heid] at hl
  have hg : Real.sqrt (ρ^2 * energy h q) ≤ f * Real.sqrt (energy h p) := by
    dsimp [f]
    linarith
  have hsq : ρ^2 * energy h q ≤ f^2 * energy h p := by
    have := (Real.sqrt_le_iff.mp hg).2
    simpa only [mul_pow, Real.sq_sqrt hep.le] using this
  have hlin : linearValue ℓ p ≤ ρ * linearValue ℓ q := by
    unfold linearValue
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hdom i) (hℓ i)
  have hln : 0 ≤ linearValue ℓ p := Finset.sum_nonneg fun i _ => mul_nonneg (hℓ i) (hp i)
  have hn : (linearValue ℓ p)^2 ≤ ρ^2 * (linearValue ℓ q)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hln hlin _
  have hfinish : (linearValue ℓ p)^2 * energy h q ≤
      (f^2 * (linearValue ℓ q)^2) * energy h p := by
    calc
      _ ≤ (ρ^2 * (linearValue ℓ q)^2) * energy h q :=
        mul_le_mul_of_nonneg_right hn heq.le
      _ = (linearValue ℓ q)^2 * (ρ^2 * energy h q) := by ring
      _ ≤ (linearValue ℓ q)^2 * (f^2 * energy h p) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by ring
  change (linearValue ℓ p)^2 / energy h p ≤ f^2 * ((linearValue ℓ q)^2 / energy h q)
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ hep heq).mpr hfinish

/-- Supremum of the quotient over a set of normalized coefficient vectors. -/
noncomputable def best (h ℓ : ι → ℝ) (S : Set (ι → ℝ)) : ℝ :=
  sSup (ratio h ℓ '' S)

theorem best_isGreatest {S : Set (ι → ℝ)} {h ℓ : ι → ℝ} (hK : IsCompact S)
    (hne : S.Nonempty) (hh : ∀ i, 0 < h i) (hs : ∀ p ∈ S, ∑ i, p i = 1) :
    IsGreatest (ratio h ℓ '' S) (best h ℓ S) := by
  have hc : ContinuousOn (ratio h ℓ) S := by
    unfold ratio
    apply ContinuousOn.div
    · exact (show Continuous (fun p => (linearValue ℓ p)^2) by unfold linearValue; fun_prop).continuousOn
    · exact (show Continuous (energy h) by unfold energy; fun_prop).continuousOn
    · exact fun p hp => (energy_pos hh (hs p hp)).ne'
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne hc
  have hg : IsGreatest (ratio h ℓ '' S) (ratio h ℓ p) :=
    ⟨⟨p, hp, rfl⟩, fun _ ⟨y, hy, heq⟩ => heq ▸ hmax hy⟩
  rwa [best, hg.csSup_eq]

/-- Bracketing the actual two maxima using one-sided rounding into a finite
grid. All the extrema here are defined on the indicated arrays. -/
theorem best_bracket [Nonempty ι] {S G : Set (ι → ℝ)} {h ℓ : ι → ℝ} {ρ : ℝ}
    (hK : IsCompact S) (hne : S.Nonempty) (hG : G.Finite) (hsub : G ⊆ S)
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hp : ∀ p ∈ S, ∀ i, 0 ≤ p i) (hs : ∀ p ∈ S, ∑ i, p i = 1) (hρ : 1 ≤ ρ)
    (hround : ∀ p ∈ S, ∃ q ∈ G, ∀ i, p i ≤ ρ * q i) :
    best h ℓ G ≤ best h ℓ S ∧
      best h ℓ S ≤ (1 + (errorCoefficient h : ℝ) * (ρ - 1))^2 * best h ℓ G := by
  have hC := best_isGreatest (ℓ := ℓ) hK hne hh hs
  obtain ⟨p, pS, hpC⟩ := hC.1
  obtain ⟨q, qG, hdom⟩ := hround p pS
  have hB := best_isGreatest (ℓ := ℓ) hG.isCompact ⟨q, qG⟩ hh (fun y hy => hs y (hsub hy))
  constructor
  · obtain ⟨b, bG, hb⟩ := hB.1
    exact hC.2 ⟨b, hsub bG, hb⟩
  · rw [← hpC]
    exact (ratio_le_of_dominated hh hℓ (hp p pS) (hs p pS) (hs q (hsub qG)) hρ hdom).trans
      (mul_le_mul_of_nonneg_left (hB.2 ⟨q, qG, rfl⟩) (sq_nonneg _))

/-- The factor tends to one and both ends of a multiplicative bracket converge
to the sharp value. No monotonicity of the grids is required. -/
theorem tendsto_of_bracket {B ρ : ℕ → ℝ} {C H : ℝ} (hH : 0 ≤ H)
    (hρ : ∀ m, 1 ≤ ρ m) (hlim : Tendsto ρ atTop (𝓝 1))
    (hbound : ∀ m, B m ≤ C ∧ C ≤ (1 + H * (ρ m - 1))^2 * B m) :
    Tendsto B atTop (𝓝 C) ∧ Tendsto (fun m => (1 + H * (ρ m - 1))^2 * B m) atTop (𝓝 C) := by
  let f := fun m => (1 + H * (ρ m - 1))^2
  have hf : Tendsto f atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hl := (hc.add ((tendsto_const_nhds (x := H)).mul (hlim.sub hc))).pow 2
    simpa [f] using hl
  have hpos (m) : 0 < f m := by
    have hd := sub_nonneg.mpr (hρ m)
    dsimp [f]
    positivity
  have hC : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
  have hlo : Tendsto (fun m => C / f m) atTop (𝓝 C) := by
    change Tendsto ((fun _ : ℕ => C) / f) atTop (𝓝 C)
    simpa using hC.div hf one_ne_zero
  have hB := tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hC
    (fun m => (div_le_iff₀ (hpos m)).mpr (by simpa only [mul_comm] using (hbound m).2))
    (fun m => (hbound m).1)
  exact ⟨hB, by simpa [f] using hf.mul hB⟩

/-- Mesh $1/(m+1)$; the index starts at zero in order to avoid a zero denominator. -/
noncomputable def meshInflation (n d m : ℕ) : ℝ :=
  (1 + (2 * (d : ℝ) * (n : ℝ)) / ((m : ℝ) + 1))^d

theorem meshInflation_ge_one (n d m : ℕ) : 1 ≤ meshInflation n d m := by
  apply one_le_pow₀
  have : 0 ≤ (2 * (d : ℝ) * (n : ℝ)) / ((m : ℝ) + 1) := by positivity
  linarith

theorem tendsto_meshInflation (n d : ℕ) : Tendsto (meshInflation n d) atTop (𝓝 1) := by
  change Tendsto (fun m : ℕ => (1 + (2 * (d : ℝ) * (n : ℝ)) / ((m : ℝ) + 1))^d)
    atTop (𝓝 1)
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (2 * (d : ℝ) * (n : ℝ))).comp
    (tendsto_add_atTop_nat 1)
  simpa [meshInflation, Function.comp_def] using (hc.add hl).pow d

/-- The full grid convergence theorem, for any compact normalized locus and any
finite grids satisfying the coordinatewise outer-rounding estimate. -/
theorem tendsto_grid_bounds [Nonempty ι] {S : Set (ι → ℝ)} {G : ℕ → Set (ι → ℝ)}
    {h ℓ : ι → ℝ} (n d : ℕ) (hK : IsCompact S) (hne : S.Nonempty)
    (hG : ∀ m, (G m).Finite) (hsub : ∀ m, G m ⊆ S)
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hp : ∀ p ∈ S, ∀ i, 0 ≤ p i) (hs : ∀ p ∈ S, ∑ i, p i = 1)
    (hround : ∀ m, ∀ p ∈ S, ∃ q ∈ G m, ∀ i, p i ≤ meshInflation n d m * q i) :
    Tendsto (fun m => best h ℓ (G m)) atTop (𝓝 (best h ℓ S)) ∧
    Tendsto (fun m => (1 + (errorCoefficient h : ℝ) * (meshInflation n d m - 1))^2 *
      best h ℓ (G m)) atTop (𝓝 (best h ℓ S)) := by
  apply tendsto_of_bracket (Nat.cast_nonneg _) (meshInflation_ge_one n d) (tendsto_meshInflation n d)
  intro m
  exact best_bracket hK hne (hG m) (hsub m) hh hℓ hp hs (meshInflation_ge_one n d m) (hround m)

end Diagonal.GridBounds
