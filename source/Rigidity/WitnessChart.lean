module
public import Rigidity.Chart
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Rigidity.OrbitPolynomial

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Axis
open Framework Matrix
open scoped RealInnerProductSpace
variable {d : ℕ}

def join (x : Space d) (w : ℝ) : Fin (d+1) → ℝ := Fin.snoc (fun k => x k) w

@[simp] theorem spatial_join (x : Space d) (w : ℝ) : spatialPart (join x w) = x := by
  ext; simp [join,spatialPart]

@[simp] theorem last_join (x : Space d) (w : ℝ) : join x w (Fin.last d) = w := by
  simp [join]

theorem join_parts (v : Fin (d+1) → ℝ) : join (spatialPart v) (v (Fin.last d)) = v := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [join,spatialPart]

theorem join_dot (x : Space d) (w : ℝ) (v : Fin (d+1) → ℝ) :
    join x w ⬝ᵥ v = ⟪x,spatialPart v⟫ + w * v (Fin.last d) := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  simp [join,spatialPart]

variable (h : Axis d) (c : Space d) (s : ℝ)

def transform : Module.End ℝ (Fin (d+1) → ℝ) where
  toFun v :=
    let x := spatialPart v - v (Fin.last d) • c
    join (s⁻¹ • h.proj x + v (Fin.last d) • h.e) ⟪h.e,x⟫
  map_add' := by
    intro v w
    have add : spatialPart (v+w) = spatialPart v + spatialPart w := rfl
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [add,add_smul,add_sub_add_comm,map_add,smul_add,join,inner_add_right,add_add_add_comm]
  map_smul' := by
    intro t v
    have scale : spatialPart (t • v) = t • spatialPart v := rfl
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [scale,join,inner_sub_right,real_inner_smul_right] <;> ring

def matrix : HomMatrix d := (h.transform c s).toMatrix'

theorem matrix_apply (v : Fin (d+1) → ℝ) :
    h.matrix c s *ᵥ v =
      join (s⁻¹ • h.proj (spatialPart v - v (Fin.last d) • c) + v (Fin.last d) • h.e)
        ⟪h.e,spatialPart v - v (Fin.last d) • c⟫ := by
  rw [matrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem matrix_det (hs : s ≠ 0) : (h.matrix c s).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w eq
  rw [matrix_apply, matrix_apply] at eq
  have spat := congrArg spatialPart eq
  simp only [spatial_join] at spat
  have last := congrArg (fun x => ⟪h.e,x⟫) spat
  simp only [inner_add_right, real_inner_smul_right, orth, unit, mul_zero, zero_add, mul_one] at last
  have ht := congrFun eq (Fin.last d)
  simp only [last_join] at ht
  rw [last] at ht spat
  have base := h.resolve (smul_right_injective _ (inv_ne_zero hs) (add_right_cancel spat)) ht
  rw [← join_parts v, ← join_parts w, last, sub_left_inj.mp base]

def normal (a : Space d) := s • h.proj a - h.e

theorem normal_ne (a : Space d) : h.normal s a ≠ 0 := by
  intro eq
  have := congrArg (fun v => ⟪h.e,v⟫) eq
  simp only [normal,inner_sub_right,real_inner_smul_right,orth,unit,mul_zero,
    inner_zero_right] at this
  norm_num at this

theorem normal_pullback (hs : s ≠ 0) (a : Space d) :
    (h.matrix c s).transpose *ᵥ join (h.normal s a) ⟪a,h.e⟫ =
      join a (-1 - ⟪a,c⟫) := by
  apply dotProduct_eq_iff.mp
  intro v
  rw [dotProduct_comm, dotProduct_transpose_mulVec, matrix_apply, join_dot,
    spatial_join, last_join, join_dot]
  let r := spatialPart v - v (Fin.last d) • c
  have proj : ⟪a,h.proj r⟫ = ⟪a,spatialPart v⟫ - v (Fin.last d) * ⟪a,c⟫ -
      ⟪h.e,r⟫ * ⟪a,h.e⟫ := by
    rw [proj_apply,inner_sub_right,real_inner_smul_right]
    simp only [r,inner_sub_right,real_inner_smul_right]
  unfold normal
  rw [inner_sub_left, real_inner_smul_left, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    paired, orth, orth', unit, proj]
  field_simp
  ring

variable {V F : Type*} (P : Framework d V F)

theorem denominator_matrix (i : V) :
    P.denominator (h.matrix c s) i = ⟪h.e,P.p i - c⟫ := by
  rw [denominator,matrix_apply,last_join]
  change ⟪h.e,spatialPart (join (P.p i) 1) - join (P.p i) 1 (Fin.last d) • c⟫ = _
  rw [spatial_join,last_join,one_smul]

theorem image_numerator (i : V) (hne : ⟪h.e,P.p i - c⟫ ≠ 0) :
    ⟪h.e,P.p i - c⟫ • (P.projectiveImage (h.matrix c s)).p i =
      s⁻¹ • h.proj (P.p i - c) + h.e := by
  ext k
  change ⟪h.e,P.p i-c⟫ * (((h.matrix c s) *ᵥ (join (P.p i) 1)) k.castSucc /
    P.denominator (h.matrix c s) i) = _
  rw [denominator_matrix, mul_div_cancel₀ _ hne, matrix_apply, spatial_join,last_join,one_smul,
    one_smul]
  simp [join]

theorem rawNormal_matrix (hs : s ≠ 0) (f : F) (a : Space d) (r : ℝ)
    (scale : P.a f = r • a) (one : ⟪P.p (P.root f)-c,a⟫ = 1) :
    P.rawNormal (h.matrix c s) f = r • h.normal s a := by
  let g := h.matrix c s
  let w := join (h.normal s a) ⟪a,h.e⟫
  have coeff : ⟪a,P.p (P.root f)⟫ = 1 + ⟪a,c⟫ := by
    rw [real_inner_comm, inner_sub_right] at one
    linarith
  have form : P.supportForm (P.a f) (P.root f) = r • (g.transpose *ᵥ w) := by
    rw [show g.transpose *ᵥ w = _ from h.normal_pullback c s hs a, scale]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [supportForm, join, real_inner_smul_left, coeff]
    ring
  change spatialPart (g⁻¹.transpose *ᵥ P.supportForm (P.a f) (P.root f)) = _
  rw [form, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← transpose_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.matrix_det c s hs)), transpose_one,
    Matrix.one_mulVec]
  change r • spatialPart (join (h.normal s a) ⟪a,h.e⟫) = _
  rw [spatial_join]

end ProjectiveRigidity.Axis
