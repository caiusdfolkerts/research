module

public import HeineShephard.Arithmetic.Law
public import HeineShephard.Arithmetic.Shear

/-! A path is realized by a centrally symmetric polygon whose generators
are the increments of the path at consecutive integer slopes. -/

@[expose] public section
noncomputable section
open Finset VolumePolynomials

namespace HeineShephard.Arithmetic.Shear

variable {ι : Type} [Fintype ι]

theorem spacing_symm (w t u : ι → ℝ) : spacing w t u = spacing w u t := by
  unfold spacing
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (w j), abs_sub_comm]

theorem spacing_shift (w t : ι → ℝ) :
    spacing w t (fun j => t j + 1) = energy w t + collision w t := by
  suffices h : spacing w (fun j => t j + 1) t + spacing w t (fun j => t j + 1) =
      2 * (energy w t + collision w t) by
    rw [spacing_symm] at h
    linarith
  simp only [energy,spacing,collision,← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [tent_eq,add_sub_right_comm,sub_add_eq_sub_sub]
  ring

def zonogon (w t : ι → ℝ) : K2 :=
  ∑ i, w i • bar (t i,1)

theorem shear_zonogon (w t : ι → ℝ) :
    shear (zonogon w t) = zonogon w (fun i => t i + 1) := by
  change mapBodyHom R (∑ i, w i • bar (t i,1)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change mapBody R _ = _
  rw [mapBody_smul,bar_map,R_apply]

variable {w : ι → ℝ}

theorem Law.ht_zonogon (hw : Law w) (t : ι → ℝ) : ht (zonogon w t) = 1 := by
  unfold ht zonogon
  rw [breadth_sum]
  refine Eq.trans ?_ hw.2
  apply sum_congr rfl
  intro i _
  rw [breadth_smul _ _ (hw.1 i),breadth_bar,yAxis_apply,abs_one,mul_one]

theorem Law.polar_zonogon (hw : Law w) (t u : ι → ℝ) :
    polar (zonogon w t) (zonogon w u) = spacing w t u := by
  unfold zonogon spacing
  rw [polar_sum_left]
  apply sum_congr rfl
  intro i _
  rw [polar_sum_right]
  apply sum_congr rfl
  intro j _
  rw [polar_smul_left _ _ (hw.1 i),polar_smul_right _ _ (hw.1 j),polar_bars]
  simp [mul_assoc]

theorem Law.area_zonogon (hw : Law w) (t : ι → ℝ) :
    2 * area (zonogon w t) = energy w t := by
  rw [← polar_self,hw.polar_zonogon]
  rfl

theorem Law.mixed_zonogon (hw : Law w) (t : ι → ℝ) :
    2 * mixed (zonogon w t) = energy w t + collision w t := by
  rw [← polar_eq,shear_zonogon,hw.polar_zonogon,spacing_shift]

variable {n : ℕ} {u : Vertices}

def weights (n : ℕ) (u : Vertices) : Fin n → ℝ := fun i => step u i

theorem Path.law (hu : Path n u) : Law (weights n u) := by
  refine ⟨fun i => hu.inc _ i.isLt,?_⟩
  unfold weights
  rw [Fin.sum_univ_eq_sum_range (step u),hu.sum_steps]

theorem weights_step (u : Vertices) {k : ℕ} (hk : k < n) :
    step (cumulative (weights n u) Fin.val) k = step u k := by
  rw [cumulative_step,sum_eq_single (⟨k,hk⟩ : Fin n)]
  · simp [weights]
  · intro i _ hi
    exact ite_eq_right (fun h => hi (Fin.ext h))
  · simp

theorem Path.cumulative_eq (hu : Path n u) {k : ℕ} (hk : k ≤ n) :
    cumulative (weights n u) Fin.val k = u k := by
  induction k with
  | zero => simp [cumulative,hu.start]
  | succ k ih =>
    have h := weights_step u hk
    unfold step at h
    linarith [ih (by omega)]

theorem Path.zonogon (hu : Path n u) :
    ∃ K : K2, ht K = 1 ∧ area K = massArea n u ∧
      mixed K = massArea n u + kinetic n u/2 := by
  let t := fun i : Fin n => (i.val:ℝ)
  have he : energy (weights n u) t = 2 * massArea n u := by
    rw [energy_nat hu.law (fun i => i.isLt)]
    unfold massArea
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [hu.cumulative_eq (mem_range.mp hk).le]
  have hc : collision (weights n u) t = kinetic n u := by
    rw [collision_nat (weights n u) (fun i => i.isLt)]
    apply sum_congr rfl
    intro k hk
    rw [weights_step u (mem_range.mp hk)]
  exact ⟨_,hu.law.ht_zonogon t,by linarith [hu.law.area_zonogon t],
    by linarith [hu.law.mixed_zonogon t]⟩

end HeineShephard.Arithmetic.Shear
