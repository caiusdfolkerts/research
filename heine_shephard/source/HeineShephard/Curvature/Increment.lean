module

public import HeineShephard.Curvature.MixedBounds

/-!
# Volume increments in the proof of Theorem 4.2

Adding the same body increases volume more for a larger body. This
compares the increment to the spherical shell of thickness η and gives
the estimate with the exact factor κ⁻¹, also for bodies of empty interior.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open ConvexBody MeasureTheory Metric
open scoped Pointwise

variable {d : ℕ}

/-- Increase in volume under Minkowski addition is monotone in the base. -/
theorem volume_increment_mono (hd : 0 < d) {K L : EBody d} (h : K ≤ L) (T : EBody d) :
    volume.real (↑(K + T) : Set (Euclid d)) - volume.real (K : Set (Euclid d)) ≤
      volume.real (↑(L + T) : Set (Euclid d)) - volume.real (L : Set (Euclid d)) := by
  let A (B : EBody d) (s : Finset (Fin d)) (i : Fin d) := if i ∈ s then B + T else B
  have step (B : EBody d) {s : Finset (Fin d)} {a : Fin d} (ha : a ∉ s) :
      mixedVolume (A B (insert a s)) = mixedVolume (A B s) +
        mixedVolume (Function.update (A B s) a T) := by
    have he : A B (insert a s) = Function.update (A B s) a (B + T) := by
      funext i
      by_cases hi : i = a <;> simp [A, Function.update, hi]
    have hb : Function.update (A B s) a B = A B s := by
      conv_lhs => arg 3; rw [show B = A B s a by simp [A, ha]]
      rw [Function.update_eq_self]
    rw [he, mixedVolume_update_add, hb]
  have hT : K + T ≤ L + T :=
    Set.add_subset_add (show (K : Set (Euclid d)) ⊆ L from h) Set.Subset.rfl
  have bound (s : Finset (Fin d)) :
      mixedVolume (A K s) - mixedVolume (fun _ : Fin d => K) ≤
      mixedVolume (A L s) - mixedVolume (fun _ : Fin d => L) := by
    induction s using Finset.induction_on with
    | empty => simp [A]
    | insert a s ha ih =>
      have hu : mixedVolume (Function.update (A K s) a T) ≤
          mixedVolume (Function.update (A L s) a T) := by
        apply mixedVolume_mono
        intro i
        by_cases hi : i = a
        · simp [hi]
        rw [Function.update_of_ne hi, Function.update_of_ne hi]
        by_cases hs : i ∈ s
        · simpa only [A, ite_eq_left hs] using hT
        · simpa only [A, ite_eq_right hs] using h
      rw [step K ha, step L ha]
      linarith
  simpa [A, mixedVolume_const hd] using bound Finset.univ

theorem volume_real_ball (hd : 0 < d) {D : ℝ} (hD : 0 ≤ D) :
    volume.real (↑(D • unitBall d) : Set (Euclid d)) = D ^ d * kappa d := by
  rw [← mixedVolume_const hd, mixedVolume_smul (fun _ => unitBall d)
    (c := fun _ => D) (fun _ => hD), mixedVolume_const hd]
  simp [kappa]

theorem le_add_ball_of_dist {K L : EBody d} {η : ℝ}
    (h : dist K L ≤ η) : K ≤ L + η • unitBall d := by
  have hη := dist_nonneg.trans h
  intro x hx
  change x ∈ ((L + η • unitBall d : EBody d) : Set (Euclid d))
  rw [coe_eq_halfspaces]
  intro v
  refine (K.inner_le_innerSupportFun v hx).trans ?_
  by_cases hv : v = 0
  · simp [hv, innerSupportFun_zero]
  rw [support_direction K v, support_direction (L + η • unitBall d) v]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [innerSupportFun_add, innerSupportFun_smul hη, innerSupportFun_unitBall, direction_norm hv,
    mul_one]
  exact sub_le_iff_le_add'.mp
    ((le_abs_self _).trans ((abs_support_dist_le K L (unitDir hv)).trans h))

theorem volume_increment_le (hd : 0 < d) {K L : EBody d} {D η : ℝ}
    (hD : 0 ≤ D) (hL : L ≤ D • unitBall d) (h : dist K L ≤ η) :
    volume.real (K : Set (Euclid d)) - volume.real (L : Set (Euclid d)) ≤
      ((D + η)^d - D^d) * kappa d := by
  have hη := dist_nonneg.trans h
  have hm : volume.real (K : Set (Euclid d)) ≤
      volume.real (↑(L + η • unitBall d) : Set (Euclid d)) := by
    rw [← mixedVolume_const hd, ← mixedVolume_const hd]
    exact mixedVolume_mono (fun _ => le_add_ball_of_dist h)
  refine (sub_le_sub hm le_rfl).trans ((volume_increment_mono hd hL (η • unitBall d)).trans ?_)
  have he : D • unitBall d + η • unitBall d = (D + η) • unitBall d :=
    SetLike.ext' (Convex.add_smul (unitBall d).convex hD hη).symm
  rw [he, volume_real_ball hd (add_nonneg hD hη), volume_real_ball hd hD, sub_mul]

/-- The spherical shell estimate with D and η unrestricted nonnegative reals. -/
theorem volume_shell (hd : 0 < d) {K L : EBody d} {D η : ℝ}
    (hD : 0 ≤ D) (hK : K ≤ D • unitBall d) (hL : L ≤ D • unitBall d) (h : dist K L ≤ η) :
    (kappa d)⁻¹ * |volume.real (K : Set (Euclid d)) - volume.real (L : Set (Euclid d))| ≤
      (D + η)^d - D^d := by
  rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (kappa_pos d)]
  exact abs_sub_le_iff.mpr ⟨volume_increment_le hd hD hL h,
    volume_increment_le hd hD hK (by rwa [dist_comm])⟩

end HeineShephard.Curvature
