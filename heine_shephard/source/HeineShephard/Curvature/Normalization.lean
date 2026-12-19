module

public import HeineShephard.Curvature.SteinerMembership
public import VolumePolynomials.MainQuadraticCharacterization

/-!
# Normalization for the curvature hierarchy

The explicit affine normalization of a unit coefficient sum gives a tuple
in the coordinate box. Dilation by κ^(1/d) and translation to the Steiner
point bound the Euclidean radii by 4d² and remove degree one.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open VolumePolynomials Metric Set
open scoped Pointwise

variable {n d : ℕ}

theorem euclid_norm_of_box (hd : 0 < d) (x : Space d)
    (hx : x ∈ Icc (fun _ => -(d : ℝ)) (fun _ => (d : ℝ))) :
    ‖(coord d).symm x‖ ≤ (d : ℝ) ^ 2 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i, ((coord d).symm x i) ^ 2 ≤ ∑ _ : Fin d, (d : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      change x i ^ 2 ≤ (d : ℝ) ^ 2
      exact sq_le_sq.mpr ((abs_le.mpr ⟨hx.1 i, hx.2 i⟩).trans (le_abs_self _))
    _ = d * (d : ℝ) ^ 2 := by simp
    _ ≤ (d : ℝ) ^ 2 * d ^ 2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hd' (by decide)) (by positivity)
    _ = _ := by ring

theorem scaled_norm_of_box (hd : 0 < d) {K : Body d}
    (hK : (K : Set (Space d)) ⊆ Icc (fun _ => -(d : ℝ)) (fun _ => (d : ℝ)))
    {x : Euclid d} (hx : x ∈ scale d • toEuclid K) :
    ‖x‖ ≤ 2 * (d : ℝ) ^ 2 := by
  change x ∈ scale d • ((coord d).symm '' (K : Set (Space d))) at hx
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
  rw [norm_smul, Real.norm_of_nonneg (scale_pos d).le]
  exact mul_le_mul (scale_le_two hd) (euclid_norm_of_box hd y (hK hy)) (norm_nonneg _) (by norm_num)

theorem center_scaled_within (hd : 0 < d) {K : Body d}
    (hK : (K : Set (Space d)) ⊆ Icc (fun _ => -(d : ℝ)) (fun _ => (d : ℝ))) :
    WithinRadius (center (scale d • toEuclid K)) := by
  let L := scale d • toEuclid K
  have hs := steiner_mem hd L
  refine ⟨zero_mem_translateBody_neg hs, ?_⟩
  intro x hx
  change x ∈ translateBody (-steiner L) L at hx
  rw [mem_translateBody, sub_neg_eq_add] at hx
  rw [mem_closedBall_zero_iff]
  have ht := (norm_sub_le (x + steiner L) (steiner L)).trans
    (add_le_add (scaled_norm_of_box hd hK hx) (scaled_norm_of_box hd hK hs))
  rw [add_sub_cancel_right] at ht
  unfold radius
  push_cast
  linarith

theorem exists_normalized_centered (hd : 0 < d) {c : Coefficients n d}
    (hs : InSimplex c) (hc : c ∈ VolumeLocus n d) :
    ∃ K : Fin n → EBody d, normalized K = c ∧ ∀ i, Centered (K i) ∧ WithinRadius (K i) := by
  have hn := normalized_mem_explicit_boundedLocus hd hc (by rw [hs.2]; exact one_pos)
  rw [hs.2, inv_one, one_smul] at hn
  obtain ⟨K, hK, hv⟩ := hn
  let L := fun i => scale d • toEuclid (K i)
  refine ⟨fun i => center (L i), ?_, fun i =>
    ⟨centered_center hd (L i), center_scaled_within hd (hK i).2⟩⟩
  exact (normalized_translate L (fun i => -steiner (L i))).trans (normalized_of_realizes hd hv)

end HeineShephard.Curvature
