module

public import HeineShephard.Planar.Products

/-! # Null coordinates for a singular four-body matrix

The two-dimensional space spanned by a null pair has a nonpositive
orthogonal complement. The determinant assumption makes the Gram form
on this complement have rank at most one. We obtain the coordinates
`h z' + z h' - x x'` directly, even if more than one dimension is lost.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {B : Mat 4}

structure NullFrame (B : Mat 4) where
  w : Vec 4
  v : Vec 4
  ww : B.toBilin'Aux w w = 0
  vv : B.toBilin'Aux v v = 0
  wv : B.toBilin'Aux w v = 1
  symm : B.IsSymm
  index : IndexOne B

namespace NullFrame
variable (P : NullFrame B)

theorem vw : B.toBilin'Aux P.v P.w = 1 := (pairing_symm P.symm _ _).trans P.wv

def perp (x : Vec 4) : Prop := B.toBilin'Aux P.w x = 0 ∧ B.toBilin'Aux P.v x = 0

def residual (x : Vec 4) :=
  x - B.toBilin'Aux P.v x • P.w - B.toBilin'Aux P.w x • P.v

theorem residual_perp (x : Vec 4) : P.perp (P.residual x) := by
  simp only [perp, residual, map_sub, map_smul, smul_eq_mul, P.ww, P.vv, P.wv, P.vw]
  simp

theorem residual_pair (x y : Vec 4) :
    B.toBilin'Aux (P.residual x) (P.residual y) = B.toBilin'Aux x y -
      (B.toBilin'Aux P.v x * B.toBilin'Aux P.w y +
        B.toBilin'Aux P.w x * B.toBilin'Aux P.v y) := by
  simp only [residual, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, pairing_symm P.symm x P.w, pairing_symm P.symm x P.v, P.ww, P.vv, P.wv, P.vw]
  ring

theorem nonpos {x : Vec 4} (hx : P.perp x) : B.toBilin'Aux x x ≤ 0 := by
  apply P.index.orth P.symm (x := P.w + P.v)
  · simp only [map_add, LinearMap.add_apply, P.ww, P.vv, P.wv, P.vw]
    norm_num
  · rw [map_add, LinearMap.add_apply, hx.1, hx.2, zero_add]

theorem dependent (hd : B.det = 0) {x y : Vec 4} (hx : P.perp x) (hy : P.perp y) :
    B.toBilin'Aux x x * B.toBilin'Aux y y = B.toBilin'Aux x y ^ 2 := by
  have hz : (gram B ![P.w,P.v,x,y]).det = 0 := by
    rw [gram_eq, det_mul, det_mul, hd, mul_zero, zero_mul]
  rw [Matrix.det_succ_row_zero] at hz
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three, submatrix_apply,
    gram_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, P.ww, P.wv, hx.1, hy.1, zero_mul,
    mul_zero, add_zero, zero_add] at hz
  norm_num [-Matrix.toBilin'Aux_eq, show (1 : Fin 4).succAbove 2 = 3 from rfl, P.vw, hx.2, hy.2, pairing_symm P.symm y x] at hz
  linarith

theorem negative_factor (hd : B.det = 0) :
    ∃ d : Vec 4 → ℝ, ∀ x y, P.perp x → P.perp y → B.toBilin'Aux x y = -(d x * d y) := by
  by_cases hn : ∃ u, P.perp u ∧ B.toBilin'Aux u u < 0
  · obtain ⟨u,hu,hu'⟩ := hn
    let a := Real.sqrt (-(B.toBilin'Aux u u))
    have ha : a ^ 2 = -(B.toBilin'Aux u u) := Real.sq_sqrt (neg_nonneg.mpr hu'.le)
    have hap : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hu')
    refine ⟨fun x => B.toBilin'Aux u x / a, fun x y hx hy => ?_⟩
    have hs : P.perp (x+y) := by simp only [perp, map_add, hx.1, hx.2, hy.1, hy.2, zero_add, and_self]
    have he := P.dependent hd hu hs
    simp only [map_add, LinearMap.add_apply, pairing_symm P.symm y x] at he
    field_simp
    rw [ha]
    linarith only [he, P.dependent hd hu hx, P.dependent hd hu hy]
  · push Not at hn
    refine ⟨fun _ => 0, fun x y hx hy => ?_⟩
    have hx' := le_antisymm (P.nonpos hx) (hn x hx)
    have hxy := P.dependent hd hx hy
    rw [hx', zero_mul] at hxy
    rw [eq_zero_of_pow_eq_zero hxy.symm]
    simp

end NullFrame

theorem null_coordinates (hb : B.IsSymm) (hi : IndexOne B) (hd : B.det = 0)
    (s j : Fin 4) (hs : B s s = 0) (hp : 0 < B s j) :
    ∃ z d : Vec 4, ∀ k l, B k l = B s k * z l + z k * B s l - d k * d l := by
  let v := (B s j)⁻¹ • unitVec j - (B j j / (2 * (B s j)^2)) • unitVec s
  have hv : B.toBilin'Aux v v = 0 := by
    simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      pairing_unitVec, symm_entry hb j s, hs]
    field_simp
    ring
  have hvs : B.toBilin'Aux (unitVec s) v = 1 := by
    simp only [v, map_sub, map_smul, smul_eq_mul, pairing_unitVec, hs]
    field_simp
    ring
  let P : NullFrame B := ⟨unitVec s,v,(pairing_unitVec _ _).trans hs,hv,hvs,hb,hi⟩
  obtain ⟨d,hd'⟩ := P.negative_factor hd
  refine ⟨fun k => B.toBilin'Aux P.v (unitVec k), fun k => d (P.residual (unitVec k)),
    fun k l => ?_⟩
  have h := hd' _ _ (P.residual_perp (unitVec k)) (P.residual_perp (unitVec l))
  rw [P.residual_pair, show P.w = unitVec s from rfl, pairing_unitVec, pairing_unitVec,
    pairing_unitVec] at h
  linarith only [h]

end HeineShephard.Planar
