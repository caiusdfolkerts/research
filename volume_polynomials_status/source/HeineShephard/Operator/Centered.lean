module

public import HeineShephard.Operator.Kernel

/-!
# The top eigenvalue for every even short profile

For any r > 0 and any real even g in L²[−1,1], including zero, the
Rayleigh supremum equals the greatest eigenvalue of the compression of
convolution by g ∗ g to [−r,r]. There is no size condition on g.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

open GeneralPeak

theorem eigenvalues_subset_general (r : ℝ) {g : ℝ → ℝ} (hg : Window (-1) 1 g)
    (he : ∀ᵐ x : ℝ, g (-x) = g x) :
    compressedEigenvalues r g ⊆ rayleighValues r g := by
  rintro t ⟨f,hf,hp,ht⟩
  refine ⟨f,hf,hp,?_⟩
  rw [eq_div_iff hp.ne',← product_self (conv f g),hf.even_inner hg hf he]
  unfold product sqNorm
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ht,hf.supp] with x hx h₀
  by_cases hm : x ∈ Icc (-r) r
  · rw [hx hm]
    ring
  simp [h₀ hm]

theorem top_eigenvalue {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ} (hg : Window (-1) 1 g)
    (he : ∀ᵐ x : ℝ, g (-x) = g x) :
    ∃ t : ℝ, IsGreatest (compressedEigenvalues r g) t ∧ IsGreatest (rayleighValues r g) t := by
  have hne : ∃ z : Band (-r) r, z ≠ 0 ∧ ⟪z,0⟫ = 0 := by
    refine ⟨meanVector (-r) r,?_,inner_zero_right _⟩
    intro h
    have hm := average_meanVector (show -r ≤ r by linarith)
    rw [h,map_zero] at hm
    linarith
  obtain ⟨u,t,hu,_,_,hke,hm⟩ := constrained_eigen 0 hg he hne (by simp)
  have ht : t ∈ compressedEigenvalues r g := by
    refine ⟨u.val,u.window,?_,eigen_equation hg hke⟩
    rw [Band.norm_sq]
    positivity
  have hray : IsGreatest (rayleighValues r g) t := by
    refine ⟨eigenvalues_subset_general r hg he ht,?_⟩
    rintro _ ⟨f,hf,hp,rfl⟩
    have h := hm hf.wrap (inner_zero_right _)
    rw [value,conv_congr hf.coe_wrap (EventuallyEq.refl _ _),hf.sq_wrap] at h
    exact (div_le_iff₀ hp).mpr h
  exact ⟨t,⟨ht,fun _ hb => hray.2 (eigenvalues_subset_general r hg he hb)⟩,hray⟩

/-- The actual top eigenvalue used by the objective in Lemma 5.6,
for all positive L and all real perturbations in H. -/
theorem centered_top_all {L : ℝ} (hL : 0 < L) (h : H) :
    IsGreatest (compressedEigenvalues (L/2) (profile h)) (peak L h) := by
  obtain ⟨t,ht,hq⟩ := top_eigenvalue (half_pos hL) (profile_window h) (profile_even h)
  rw [← hq.isLUB.unique (centered_peak hL h)]
  exact ht

end HeineShephard.Spectral
