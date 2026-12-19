module

public import HeineShephard.Operator.Equations

/-!
# The second eigenfunction and the first two spectral values in Lemma 5.6

The infimum on the orthogonal complement is attained by an eigenfunction.
The two variational levels are exactly the first two distinct eigenvalues
of the centered operator 2I − A. The principal eigenvalue is simple.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral

open GeneralPeak

variable {L : ℝ} {h : H} {t : ℝ} {u f : Signal L}

theorem Principal.second_eigenfunction (hf : Principal h f) (hL : long L) :
    ∃ u : Signal L, u ≠ 0 ∧ ⟪f,u⟫ = 0 ∧
      (∀ y : Signal L, Spectral.Q L h u y = (2 - secondLoss h f) * ⟪u,y⟫) ∧
      IsLeast (orthogonalLosses h f) (secondLoss h f) := by
  obtain ⟨_,z,hz,hn,_⟩ := hf.orthogonal_nonempty hL
  have hne : ∃ y : Signal L, y ≠ 0 ∧ ⟪y,f⟫ = 0 :=
    ⟨z,hn,by rwa [real_inner_comm]⟩
  have hi (y : Signal L) (hy : ⟪y,f⟫ = 0) :
      ⟪applyKernel (profile_window h) y,f⟫ = 0 := by
    rw [← Q_kernel,Q_symmetry,hf.Q,real_inner_comm,hy,mul_zero]
  obtain ⟨u,t,hu,ho,hv,he,hm⟩ := constrained_eigen f (profile_window h) (profile_even h) hne hi
  have hq (y : Signal L) : Spectral.Q L h u y = t * ⟪u,y⟫ := by
    rw [Q_kernel,he,real_inner_smul_left u y t]
  have hfu : ⟪f,u⟫ = 0 := (real_inner_comm u f).trans ho
  have hl : IsLeast (orthogonalLosses h f) (2-t) := by
    constructor
    · refine ⟨u,hfu,hu,?_⟩
      rw [B_eq,hq,real_inner_self_eq_norm_sq,eq_div_iff (by positivity)]
      ring
    rintro _ ⟨y,hy,hn,rfl⟩
    have hm' := hm y ((real_inner_comm f y).trans hy)
    rw [le_div_iff₀ (by positivity),B_eq,real_inner_self_eq_norm_sq,Q_diag]
    unfold value at hm'
    linarith
  have hh : secondLoss h f = 2-t := hl.csInf_eq
  rw [hh,sub_sub_cancel]
  exact ⟨u,hu,hfu,hq,hl⟩

/-- Eigenvalues of the centered compression of 2I minus convolution by g ∗ g. -/
def lossEigenvalues (r : ℝ) (g : ℝ → ℝ) : Set ℝ := {t | 2-t ∈ compressedEigenvalues r g}

theorem Principal.lower_second (hf : Principal h f) (hL : long L)
    (ht : t ∈ lossEigenvalues (L/2) (profile h)) (hne : t ≠ firstLoss L h) :
    secondLoss h f ≤ t := by
  obtain ⟨u,hu,he⟩ := (centered_equation_iff (h := h) (2-t)).mp ht
  have horth : ⟪f,u⟫ = 0 := by
    have hm := Q_symmetry h f u
    rw [hf.Q,he,real_inner_comm f u,peak] at hm
    by_contra hn
    apply hne
    have hh := mul_right_cancel₀ hn hm
    linarith
  obtain ⟨_,_,_,_,hl⟩ := hf.second_eigenfunction hL
  apply hl.2
  refine ⟨u,horth,hu,?_⟩
  rw [B_eq,he,real_inner_self_eq_norm_sq,eq_div_iff (by positivity)]
  ring

theorem Principal.first_two (hf : Principal h f) (hL : long L) (hh : small h) :
    IsLeast (lossEigenvalues (L/2) (profile h)) (firstLoss L h) ∧
    IsLeast (lossEigenvalues (L/2) (profile h) \ {firstLoss L h}) (secondLoss h f) ∧
    0 < 2 * firstLoss L h ∧ 2 * firstLoss L h ≤ secondLoss h f := by
  have ht := centered_top_all hL.pos h
  have hb := hf.second_level hh hL
  have hgap := hb.2.1.trans hb.2.2
  refine ⟨⟨ht.1,?_⟩,⟨⟨?_,?_⟩,?_⟩,hb.1,hgap⟩
  · intro t he
    have hq : 2-t ≤ 2-firstLoss L h := ht.2 he
    linarith
  · obtain ⟨u,hu,_,he,_⟩ := hf.second_eigenfunction hL
    exact (centered_equation_iff _).mpr ⟨u,hu,he⟩
  · show secondLoss h f ≠ firstLoss L h
    linarith [hb.1]
  · rintro t ⟨he,hn⟩
    exact hf.lower_second hL he hn

end HeineShephard.Spectral
