module

public import HeineShephard.Operator.RobinEigen

/-! # The Robin equation has no nonzero hyperbolic or linear modes -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HeineShephard.Spectral.Robin

variable {r s d t : ℝ} {u v f : ℝ → ℝ}

theorem monotone_of_slopes (h : ∀ x ∈ Icc (-r) r, ∃ z : ℝ, 0 ≤ z ∧ HasDerivAt u z x) :
    MonotoneOn u (Icc (-r) r) := by
  have hd (x : ℝ) (hx : x ∈ Icc (-r) r) : DifferentiableAt ℝ u x := by
    obtain ⟨_,_,hz⟩ := h x hx
    exact hz.differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt)
  intro x hx
  obtain ⟨z,hz,h₁⟩ := h x (interior_subset hx)
  exact h₁.deriv.symm ▸ hz

theorem constant_of_zero (h : ∀ x ∈ Icc (-r) r, HasDerivAt u 0 x)
    {x : ℝ} (hx : x ∈ Icc (-r) r) : u x = u (-r) := by
  have hi : (∫ _ in (-r)..x, (0 : ℝ)) = u x - u (-r) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ intervalIntegrable_const
    rw [uIcc_of_le hx.1]
    exact fun y hy => h y ⟨hy.1,hy.2.trans hx.2⟩
  simpa [sub_eq_zero,eq_comm] using hi

theorem Problem.negative (hp : Problem r s d u v) (hs : 0 < s)
    (hn : ∃ x ∈ Icc (-r) r, u x ≠ 0) : d < 0 := by
  by_contra! hd
  obtain ⟨x,hx,hne⟩ := hn
  have h₀ := hx.1.trans hx.2
  have hl : -r ∈ Icc (-r) r := ⟨le_rfl,h₀⟩
  have hr : r ∈ Icc (-r) r := ⟨h₀,le_rfl⟩
  have hm : MonotoneOn (fun y => u y * v y) (Icc (-r) r) := by
    apply monotone_of_slopes
    intro y hy
    refine ⟨_,?_,(hp.first y hy).mul (hp.second y hy)⟩
    nlinarith [mul_nonneg hd (sq_nonneg (u y)),sq_nonneg (v y)]
  have h₁ : 0 ≤ u (-r)*v (-r) := by
    rw [← hp.left,mul_assoc,← sq]
    positivity
  have h₂ : u r*v r ≤ 0 := by
    have he : u r = -(s*v r) := by rw [hp.right,neg_neg]
    rw [he,neg_mul,mul_assoc,← sq]
    exact neg_nonpos.mpr (by positivity)
  have hz (y : ℝ) (hy : y ∈ Icc (-r) r) : u y*v y = 0 :=
    le_antisymm ((hm hy hr hy.2).trans h₂) (h₁.trans (hm hl hy hy.1))
  have hu₀ : u (-r) = 0 := by
    rcases mul_eq_zero.mp (hz (-r) hl) with h|h
    · exact h
    rw [← hp.left,h,mul_zero]
  have hu : ∀ y ∈ Icc (-r) r, HasDerivAt (fun t => u t * u t) 0 y := by
    intro y hy
    have he := (hp.first y hy).mul (hp.first y hy)
    rw [mul_comm (v y),hz y hy,zero_add] at he
    exact he
  have he := constant_of_zero hu hx
  simp [hu₀,hne] at he

theorem Eigen.bounds (he : Eigen r s t f) (hs : 0 < s) : 0 < t ∧ t < 1/s^2 := by
  obtain ⟨_,_,hp,_,hn⟩ := he.regularity hs
  obtain ⟨x,hx,hn⟩ := hn
  have hd := hp.negative hs ⟨x,Ioo_subset_Icc_self hx,hn⟩
  have hq : 0 < 1-s^2*t := by
    by_contra! h
    have ht : 0 ≤ t := by
      by_contra! hn
      linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hs) hn]
    exact hd.not_ge (div_nonneg_of_nonpos (neg_nonpos.mpr ht) h)
  have ht : 0 < t := by
    by_contra! h
    exact hd.not_ge (div_nonneg (neg_nonneg.mpr h) hq.le)
  exact ⟨ht,(lt_div_iff₀ (by positivity)).mpr (by linarith)⟩

end HeineShephard.Spectral.Robin
