module

public import HeineShephard.Operator.SquareRoot
public import HeineShephard.Operator.VariationFormula

/-! # The factorization C_d = B^(1/2) M_d B^(1/2) with uniform norm bound -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

namespace SquareRoot

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem norm_bound {A : E →L[ℝ] E} (ha : Symm A) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ x, |⟪A x,x⟫| ≤ c * ‖x‖^2) : ‖A‖ ≤ c := by
  let F := Peak.riesz.toContinuousLinearMap.comp A
  have hs (x y : E) : F x y = F y x := (ha x y).trans (real_inner_comm _ _)
  have hh := CurvatureEstimate.norm_le_of_diagonal hs hc hd
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have hv := (F.le_opNorm x).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg x))
  change ‖InnerProductSpace.toDual ℝ E (A x)‖ ≤ _ at hv
  rwa [LinearIsometryEquiv.norm_map] at hv

variable {L : ℝ} {h : H}

def compressed (L : ℝ) (h : H) : Signal L →L[ℝ] Signal L :=
  Peak.riesz.symm.toContinuousLinearMap.comp (Q L h)

theorem compression (h : H) (x y : Signal L) : ⟪compressed L h x,y⟫ = Q L h x y := by
  rw [← Peak.riesz_apply]
  exact congrArg (fun k : Signal L →L[ℝ] ℝ => k y)
    (Peak.riesz.apply_symm_apply (Q L h x))

theorem compressed_symm (L : ℝ) (h : H) : Symm (compressed L h) := by
  intro x y
  rw [real_inner_comm (compressed L h y) x,compression,compression,Q_symmetry]

theorem norm_compressed (hL : long L) (hh : small h) : ‖compressed L h‖ < 2 := by
  refine lt_of_le_of_lt (b := 2 - gap L)
    (norm_bound (compressed_symm L h) (by linarith [hL.gap_small]) ?_)
    (sub_lt_self _ hL.gap_pos)
  intro x
  rw [compression,abs_of_nonneg (by rw [Q_diag]; exact sqNorm_nonneg _)]
  have hb := B_bound symbol_laws base_transform hL hh x
  rw [B_eq,real_inner_self_eq_norm_sq] at hb
  linarith

theorem sqrt_B (hL : long L) (hh : small h) :
    ∃ S : Signal L →L[ℝ] Signal L, Symm S ∧ (∀ x, 0 ≤ ⟪S x,x⟫) ∧
      ∀ x y, ⟪S x,S y⟫ = B L h x y := by
  obtain ⟨S,hs,hp,he⟩ := exists_positive_root (compressed_symm L h) (norm_compressed hL hh)
  exact ⟨S,hs,hp,fun x y => by rw [he,compression,B_eq]⟩

theorem sqrt_inverse (hL : long L) (hh : small h) {S : Signal L →L[ℝ] Signal L}
    (hs : Symm S) (hb : ∀ x y, ⟪S x,S y⟫ = B L h x y) :
    ∃ U : Signal L →L[ℝ] Signal L, Symm U ∧ (∀ x, U (S x) = x) ∧ ∀ x, S (U x) = x := by
  let U := S.comp (inverseB hL hh).toContinuousLinearMap
  have hsu (x : Signal L) : S (U x) = x := by
    apply ext_inner_right ℝ
    intro y
    rw [hs]
    exact (hb (inverseB hL hh x) y).trans (inverseB_apply hL hh x y)
  have hu : Symm U := by
    intro x y
    have he := hs (U x) (U y)
    rw [hsu,hsu] at he
    exact he.symm
  refine ⟨U,hu,?_,hsu⟩
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [hu,hs,hsu]

end SquareRoot

open SquareRoot

/-- A positive symmetric square root S of B, simultaneously for every
direction d in H, and a symmetric middle operator M of norm at most
10000 times the Hilbert norm of d. -/
theorem mixed_factorization {L : ℝ} {h : H} (hL : long L) (hh : tiny h) :
    ∃ S : Signal L →L[ℝ] Signal L,
      (∀ x y, ⟪S x,y⟫ = ⟪x,S y⟫) ∧ (∀ x, 0 ≤ ⟪S x,x⟫) ∧
      (∀ x y, ⟪S (S x),y⟫ = B L h x y) ∧
      ∀ d : H, ∃ M : Signal L →L[ℝ] Signal L,
        (∀ x y, ⟪M x,y⟫ = ⟪x,M y⟫) ∧ ‖M‖ ≤ 10000 * ‖d‖ ∧
        mixedOperator L h d = S.comp (M.comp S) := by
  obtain ⟨S,hs,hp,hb⟩ := sqrt_B hL hh.small
  obtain ⟨U,hu,hus,hsu⟩ := sqrt_inverse hL hh.small hs hb
  refine ⟨S,hs,hp,fun x y => (hs _ _).trans (hb x y),fun d => ?_⟩
  let M := U.comp ((mixedOperator L h d).comp U)
  have hM (x y : Signal L) : ⟪M x,y⟫ = ⟪mixedOperator L h d (U x),U y⟫ := hu _ _
  have hsym : Symm M := by
    intro x y
    rw [real_inner_comm (M y) x,hM,hM,mixed_symmetry]
  refine ⟨M,hsym,norm_bound hsym (by positivity) ?_,?_⟩
  · intro x
    have hx := (variation_bounds symbol_laws base_transform hL hh d (U x)).1
    rw [variation_mixed,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      ← hb,hsu,real_inner_self_eq_norm_sq] at hx
    rw [hM]
    linarith
  apply ContinuousLinearMap.ext
  intro x
  change _ = S (U (mixedOperator L h d (U (S x))))
  rw [hsu,hus]

end HeineShephard.Spectral
