module

public import HeineShephard.Analysis.ContourEstimates

/-!
# A single contour shift for the exterior ratio

The subtracted Cauchy kernel has residues at s and θ with opposite
signs. The only other residues are those of the leading pair. We retain
the factor |s − θ| in the bound for the shifted integral.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

open Filter Set MeasureTheory Complex TauCeti.Contour
open scoped Topology Real ComplexConjugate

variable {p : Parameter} {C : ℂ → ℂ} {f : ℝ → ℝ} {s z : ℂ} {τ δ L : ℝ}

def defect (p : Parameter) (C : ℂ → ℂ) (E : ℝ → ℝ) (L : ℝ) (s z : ℂ) :=
  tailRatio p C E s - tailRatio p C E p.1 - poleTerm p C E L s z - poleTerm p C E L s (-conj z)

theorem contour_identity (h : EigenData L p f) (d : StripData p C z τ δ)
    (hs : s.im ≤ 0) (hn : s ≠ (p.1 : ℂ)) :
    -across (differenceKernel p C (exterior p f) s) τ =
      2 * π * I * defect p C (exterior p f) L s z := by
  classical
  let S : Finset ℂ := {s, (p.1 : ℂ), z, -conj z}
  let G := differenceKernel p C (exterior p f) s
  have hE := h.ext_window d.sym
  have hb := h.ext_bound d.sym d.kbound
  have ht := d.tau
  have hi := d.im
  have hj : 0 < (-conj z).im := by simpa using hi
  have hr : (p.1 : ℂ).im ≤ 0 := by simp
  have hS : ∀ w ∈ S, w.im < τ := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact hs.trans_lt ht
    · simpa
    · exact d.height
    · simpa using d.height
  have ha : ∀ w : ℂ, w.im ≤ τ → w ∉ S → AnalyticAt ℂ G w := by
    intro w hw he
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    exact difference_analytic d hE hs hw he.1 he.2.1 he.2.2.1 he.2.2.2
  have hm : ∀ w ∈ S, MeromorphicAt G w := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact difference_mero_lower d.fac hE _ hs
    · exact difference_mero_lower d.fac hE _ hr
    · exact difference_mero_upper d hE hs hi
    · exact difference_mero_upper d hE hs hj


  obtain ⟨h₁, h₂⟩ := bottom_integral d hE hb s
  have hh := close_below hS ha hm h₁ (top_integral d h hs).1
    (Eventually.of_forall fun _ => difference_decay d hE s _) h₂
  refine hh.trans ?_
  congr 1
  have h₃ : s ∉ ({(p.1 : ℂ), z, -conj z} : Finset ℂ) := by
    simp [hn, (separated hi hs).symm, (separated hj hs).symm]
  have h₄ : (p.1 : ℂ) ∉ ({z, -conj z} : Finset ℂ) := by
    simp [(separated hi hr).symm, (separated hj hr).symm]
  have h₅ : z ∉ ({-conj z} : Finset ℂ) := by simp [d.distinct]
  unfold S G
  rw [Finset.sum_insert h₃, Finset.sum_insert h₄, Finset.sum_insert h₅, Finset.sum_singleton,
    residue_first d.fac hE hs hn, residue_second d.fac hE hn,
    pole_residue h d hs hi d.root d.simple,
    pole_residue h d hs hj d.mirror_root d.mirror_simple]
  unfold defect
  ring


theorem contour_bound (h : EigenData L p f) (d : StripData p C z τ δ)
    (hs : s.im ≤ 0) (hn : s ≠ (p.1 : ℂ)) :
    ‖defect p C (exterior p f) L s z‖ ≤
      topBound p s τ * Real.exp (-τ * L) / δ * lineCost 32 τ / (2 * π) := by
  have hh := congrArg norm (contour_identity h d hs hn)
  simp only [norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at hh
  rw [le_div_iff₀ (by positivity), mul_comm, ← hh]
  exact (top_integral d h hs).2

end HeineShephard.Spectral

