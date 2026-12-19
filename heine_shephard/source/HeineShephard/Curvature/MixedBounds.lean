module

public import HeineShephard.Curvature.Volume
public import PaperLib.Geometry.Convex.MixedVolume.Properties

/-!
# Support error and ordinary coefficient error

We use mixed-volume monotonicity before collecting like terms in the
Minkowski polynomial. Changing one argument costs at most ε κ Rᵈ. At
most dᵈ ordered terms contribute to any one coefficient. This also gives
the error bound (4.8), with room in the constant.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open VolumePolynomials MvPolynomial MeasureTheory Metric ConvexBody

variable {n d : ℕ}

def outer (d : ℕ) : EBody d := (radius d : ℝ) • unitBall d

theorem WithinRadius.le_outer {K : EBody d} (hK : WithinRadius K) : K ≤ outer d := by
  rw [outer, smul_unitBall (radius_nonneg d)]
  change (K : Set (Euclid d)) ⊆ ((ConvexBody.closedBall (0 : Euclid d) _ (radius_nonneg d)) : Set (Euclid d))
  rw [ConvexBody.coe_closedBall]
  exact hK.2

theorem mixed_outer (hd : 0 < d) :
    mixedVolume (fun _ : Fin d => outer d) = (radius d : ℝ) ^ d * kappa d := by
  rw [outer, mixedVolume_smul (fun _ => unitBall d)
    (c := fun _ => (radius d : ℝ)) (fun _ => radius_nonneg d), mixedVolume_const hd]
  simp [kappa]

theorem le_add_outer {K L : EBody d} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u : Sphere d, K.innerSupportFun u.val - L.innerSupportFun u.val ≤
      (radius d : ℝ) * ε) : K ≤ L + ε • outer d := by
  intro x hx
  change x ∈ ((L + ε • outer d : EBody d) : Set (Euclid d))
  rw [coe_eq_halfspaces]
  intro v
  refine (K.inner_le_innerSupportFun v hx).trans ?_
  by_cases hv : v = 0
  · simp [hv, innerSupportFun_zero]
  rw [support_direction K v, support_direction (L + ε • outer d) v]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [innerSupportFun_add, innerSupportFun_smul hε, outer,
    innerSupportFun_smul (radius_nonneg d), innerSupportFun_unitBall, direction_norm hv, mul_one,
    mul_comm ε]
  exact sub_le_iff_le_add'.mp (h (unitDir hv))

theorem mixed_update_le {M : Fin d → EBody d} {K L : EBody d} {ε : ℝ}
    (hd : 0 < d) (hM : ∀ i, M i ≤ outer d) (hε : 0 ≤ ε)
    (h : K ≤ L + ε • outer d) (a : Fin d) :
    mixedVolume (Function.update M a K) ≤ mixedVolume (Function.update M a L) +
      ε * ((radius d : ℝ) ^ d * kappa d) := by
  have hmono : mixedVolume (Function.update M a K) ≤
      mixedVolume (Function.update M a (L + ε • outer d)) := by
    apply mixedVolume_mono
    intro i
    by_cases hi : i = a
    · simpa [hi] using h
    · simp [Function.update_of_ne hi]
  rw [mixedVolume_update_add, mixedVolume_update_smul M a hε] at hmono
  refine hmono.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hε) _)
  rw [← mixed_outer hd]
  apply mixedVolume_mono
  intro i
  by_cases hi : i = a
  · simp [hi]
  · rw [Function.update_of_ne hi]
    exact hM i

theorem mixed_le {K L : Fin d → EBody d} {ε : ℝ}
    (hd : 0 < d) (hK : ∀ i, K i ≤ outer d) (hL : ∀ i, L i ≤ outer d)
    (hε : 0 ≤ ε) (h : ∀ i, K i ≤ L i + ε • outer d) :
    mixedVolume K ≤ mixedVolume L + d * (ε * ((radius d : ℝ) ^ d * kappa d)) := by
  let δ := ε * ((radius d : ℝ) ^ d * kappa d)
  let A (s : Finset (Fin d)) (i : Fin d) := if i ∈ s then K i else L i
  suffices ht : ∀ s, mixedVolume (A s) ≤ mixedVolume L + s.card * δ by
    simpa [A, δ] using ht Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [A]
  | insert a s ha ih =>
    have hA : A (insert a s) = Function.update (A s) a (K a) := by
      funext i
      by_cases hi : i = a <;> simp [A, Function.update, hi]
    have hB : Function.update (A s) a (L a) = A s := by
      have he : L a = A s a := by simp [A, ha]
      rw [he, Function.update_eq_self]
    have hb (i : Fin d) : A s i ≤ outer d := by
      unfold A
      split
      · exact hK _
      · exact hL _
    rw [hA, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, ← add_assoc]
    refine (mixed_update_le hd hb hε (h a) a).trans ?_
    rw [hB]
    exact add_le_add_left ih _

theorem mixed_error {K L : Fin d → EBody d} {ε : ℝ}
    (hd : 0 < d) (hK : ∀ i, WithinRadius (K i)) (hL : ∀ i, WithinRadius (L i))
    (hε : 0 ≤ ε)
    (h : ∀ i, ∀ u : Sphere d,
      |(K i).innerSupportFun u.val - (L i).innerSupportFun u.val| ≤ (radius d : ℝ) * ε) :
    |mixedVolume K - mixedVolume L| ≤ d * (ε * ((radius d : ℝ) ^ d * kappa d)) := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact sub_le_iff_le_add'.mpr (mixed_le hd (fun i => (hK i).le_outer)
      (fun i => (hL i).le_outer) hε (fun i => le_add_outer hε fun u =>
        (le_abs_self _).trans (h i u)))
  · exact sub_le_iff_le_add'.mpr (mixed_le hd (fun i => (hL i).le_outer)
      (fun i => (hK i).le_outer) hε (fun i => le_add_outer hε fun u =>
        (le_abs_self _).trans (by rw [abs_sub_comm]; exact h i u)))

end HeineShephard.Curvature
