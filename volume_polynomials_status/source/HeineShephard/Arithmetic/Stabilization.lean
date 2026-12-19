module

public import HeineShephard.Arithmetic.Collapse
public import HeineShephard.Arithmetic.ShiftFrame

/-!
# Stabilization by powers of a squarefree variable

For a polynomial `F` of positive degree and of degree at most one in `t_i`,
multiplying by `t_i^k` preserves and reflects realizability. The reverse
implication is proved for arbitrary compact convex realizations, including
degenerate ones.
-/

@[expose] public section
noncomputable section
open Module MeasureTheory Set VolumePolynomials
open scoped BigOperators Pointwise

namespace HeineShephard.Arithmetic

variable {n d k : ℕ}

namespace Cross

def left : (ℝ × Space d × Space k) →L[ℝ] (ℝ × Space d) where
  toFun p := (p.1, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

def right : (ℝ × Space d × Space k) →L[ℝ] (ℝ × Space k) where
  toFun p := (p.1, p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] (ℝ × Space d × Space k))

theorem first_image (L : ConvexBody E) (hL : ∀ x ∈ L, (T x).2.2 = 0) :
    mapBody T.toContinuousLinearMap L =
      mapBody (firstPlane (Space k)) (mapBody (left.comp T.toContinuousLinearMap) L) := by
  apply ConvexBody.ext
  rw [coe_mapBody, coe_mapBody, coe_mapBody, image_image]
  apply Set.EqOn.image_eq
  intro x hx
  exact Prod.ext rfl (Prod.ext rfl (hL x hx))

theorem second_image (K : ConvexBody E) (hK : ∀ x ∈ K, (T x).2.1 = 0) :
    mapBody T.toContinuousLinearMap K =
      mapBody (secondPlane (Space d)) (mapBody (right.comp T.toContinuousLinearMap) K) := by
  apply ConvexBody.ext
  rw [coe_mapBody, coe_mapBody, coe_mapBody, image_image]
  apply Set.EqOn.image_eq
  intro x hx
  exact Prod.ext rfl (Prod.ext (hK x hx) rfl)

theorem collapse_in_frame (L K : ConvexBody E)
    (hL : ∀ x ∈ L, (T x).2.2 = 0) (hK : ∀ x ∈ K, (T x).2.1 = 0)
    {z : ℝ} (hz : 0 < z) :
    volume.real (T '' (↑(L + z • K) : Set E)) =
      z ^ k * volume.real
        ((mapBody (stretchOf (mapBody (right.comp T.toContinuousLinearMap) K))
          (mapBody (left.comp T.toContinuousLinearMap) L)
          + z • collapse (mapBody (right.comp T.toContinuousLinearMap) K) :
          ConvexBody (ℝ × Space d)) : Set (ℝ × Space d)) := by
  change volume.real (mapBody T.toContinuousLinearMap (L + z • K) :
    Set (ℝ × Space d × Space k)) = _
  rw [mapBody_add, mapBody_smul, first_image T L hL, second_image T K hK, ← mapBody_smul]
  exact collapse_formula _ _ hz

end Cross

/-- Reverse implication of (6.2) for positive homogeneous degree. -/
theorem stabilize_reverse {c : Coefficients n (d+1)} {i : Fin n}
    (hi : SquarefreeAt i c) (hc : shifted i k c ∈ VolumeLocus n (d+1+k)) :
    c ∈ VolumeLocus n (d+1) := by
  obtain ⟨K₀, h₀⟩ := hc
  choose p hp using fun j => (K₀ j).nonempty
  let K := fun j => translateBody (-p j) (K₀ j)
  have hK : Realizes K (shifted i k c) := h₀.translate (fun j => -p j)
  have h0 : ∀ j, (0 : Space (d+1+k)) ∈ K j := fun j => zero_mem_translateBody_neg (hp j)
  by_cases hfull : 0 < bodyVolume (∑ j, K j)
  · obtain ⟨T, hT, hU⟩ := shifted_frame hi hK h0 hfull
    let B := mapBody (Cross.right.comp T.toContinuousLinearMap) (K i)
    let L := fun j => mapBody (Cross.left.comp T.toContinuousLinearMap) (rest K i j)
    let G := fun j => mapBody (Cross.stretchOf (d := d) B) (L j)
    let J : ℝ := LinearFrame.volumeFactor T
    have hJ : 0 < J := by exact_mod_cast LinearFrame.volumeFactor_pos T
    apply locus_of_product (by omega) (by simp [Space, add_comm])
      (fun j => G j + if j = i then Cross.collapse B else 0) hJ
    intro t ht
    have h := hK t (fun j => (ht j).le)
    rw [evaluate_shifted, volumeFunction, bodyVolume,
      LinearFrame.realVolume_eq_factor_mul_image T] at h
    change t i ^ k * evaluate c t = J * volume.real (T '' (mix K t : Set (Space (d+1+k)))) at h
    rw [mix_rest K i, Cross.collapse_in_frame T _ _ (hT t) hU (ht i), mul_left_comm J] at h
    dsimp only [G, L]
    rw [mix_add_single, mix_map, mix_map]
    exact mul_left_cancel₀ (pow_pos (ht i) k).ne' h
  · have hs := hK.sum_coefficients.trans (le_antisymm (le_of_not_gt hfull) (bodyVolume_nonneg _))
    have hz := hK.eq_zero_of_sum_eq_zero hs
    have hc0 : c = 0 := by
      funext α
      rw [← shifted_shift i k c α, hz]
      rfl
    rw [hc0]
    exact zero_mem_volumeLocus (by omega)

/-- Lemma 6.3 of *The Heine–Shephard problem*. This is equality of
realizability for the complete monomial arrays in every positive degree. -/
theorem stabilization {c : Coefficients n d} (hd : 0 < d)
    (i : Fin n) (hi : SquarefreeAt i c) (k : ℕ) :
    c ∈ VolumeLocus n d ↔ shifted i k c ∈ VolumeLocus n (d+k) := by
  refine ⟨stabilize_forward hd i (evaluate_shifted i k c), ?_⟩
  cases d with
  | zero => omega
  | succ m => exact stabilize_reverse hi

end HeineShephard.Arithmetic
