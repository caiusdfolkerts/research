module
public import Rigidity.NormalVelocity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open scoped RealInnerProductSpace
open Module Matrix
variable {d : ℕ}

abbrev RotationData (d : ℕ) := (Σ i : Fin d, Fin i.val) → ℝ
abbrev RigidData (d : ℕ) := Space d × RotationData d

theorem rigidData_dimension (d : ℕ) : finrank ℝ (RigidData d) = (d+1).choose 2 := by
  simp only [RigidData, RotationData, Space, finrank_prod, finrank_euclideanSpace,
    finrank_pi, Fintype.card_fin, Fintype.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id,
    Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_two_right]

def rotationMatrix : RotationData d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun c := Matrix.of fun i j =>
    if h : j.val < i.val then c ⟨i,⟨j.val,h⟩⟩
    else if h : i.val < j.val then -c ⟨j,⟨i.val,h⟩⟩ else 0
  map_add' := by
    intro a b
    ext i j
    simp only [of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro r a
    ext i j
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

def rotation : RotationData d →ₗ[ℝ] Module.End ℝ (Space d) :=
  Matrix.toEuclideanLin.toLinearMap.comp rotationMatrix

theorem rotation_injective : Function.Injective (rotation (d := d)) := by
  intro a b h
  have eq : rotationMatrix a = rotationMatrix b := Matrix.toEuclideanLin.injective h
  funext ⟨i,j⟩
  have hj := congrArg (fun M => M i (⟨j.val, j.isLt.trans i.isLt⟩ : Fin d)) eq
  simp only [rotationMatrix, LinearMap.coe_mk, AddHom.coe_mk, of_apply, dite_eq_left j.isLt] at hj
  exact hj

theorem rotation_skew (c : RotationData d) (x y : Space d) :
    ⟪rotation c x,y⟫ = -⟪x,rotation c y⟫ := by
  have eq : (rotationMatrix c)ᴴ = -rotationMatrix c := by
    ext i j
    simp [rotationMatrix]
    split_ifs <;> first | rfl | simp | omega
  have ad : (rotation c).adjoint = -rotation c := by
    change (rotationMatrix c).toEuclideanLin.adjoint = -(rotationMatrix c).toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, eq, map_neg]
  rw [← LinearMap.adjoint_inner_right, ad, LinearMap.neg_apply, inner_neg_right]

theorem rotation_of_skew (A : Module.End ℝ (Space d))
    (skew : ∀ x y, ⟪A x,y⟫ = -⟪x,A y⟫) :
    ∃ c : RotationData d, rotation c = A := by
  let M := Matrix.toEuclideanLin.symm A
  have eq : M.toEuclideanLin = A := Matrix.toEuclideanLin.apply_symm_apply _
  have ad : -A = A.adjoint := by
    apply (LinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    simp [skew]
  have skewM : Mᴴ = -M := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, map_neg, eq, ad]
  have anti (i j : Fin d) : M j i = -M i j := by
    simpa using congrArg (fun N => N i j) skewM
  let c : RotationData d := fun ij => M ij.1 ⟨ij.2.val, ij.2.isLt.trans ij.1.isLt⟩
  have rep : rotationMatrix c = M := by
    ext i j
    simp only [rotationMatrix, LinearMap.coe_mk, AddHom.coe_mk, of_apply, c]
    split_ifs with h k
    · rfl
    · exact (anti j i).symm
    · have hji : j = i := Fin.ext (by omega)
      subst j
      linarith [anti i i]
  exact ⟨c, by change (rotationMatrix c).toEuclideanLin = A; rw [rep, eq]⟩

namespace Framework
variable {V F : Type*} (P : Framework d V F)

def rigidMotion : RigidData d →ₗ[ℝ] P.motions where
  toFun z := ⟨_, P.trivialMotion z.1 (rotation z.2) (rotation_skew z.2)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [add_add_add_comm]
  map_smul' := by
    intro r a
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [smul_add]

theorem rigidMotion_injective (h : P.ConvexRealization) :
    Function.Injective P.rigidMotion := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have fixed (i : V) : z.1 + rotation z.2 (P.p i) = 0 :=
    congrArg (fun v : P.motions => v.val.1 i) hz
  have le : vectorSpan ℝ (Set.range P.p) ≤ (rotation z.2).ker := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    change rotation z.2 (P.p i - P.p j) = 0
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel ((fixed i).trans (fixed j).symm)
  rw [← direction_affineSpan, h.2.1, AffineSubspace.direction_top] at le
  have rz : rotation z.2 = 0 := LinearMap.ker_eq_top.mp (top_unique le)
  have ex : Nonempty V := by
    by_contra! empty
    have e : Set.range P.p = ∅ := by simpa using empty
    exact bot_ne_top (((affineSpan_eq_bot ℝ).mpr e).symm.trans h.2.1)
  exact Prod.ext (by simpa [rz] using fixed (Classical.choice ex))
    (rotation_injective (rz.trans (map_zero rotation).symm))

variable [Fintype V] [Fintype F]

theorem nullity_lower (h : P.ConvexRealization) : (d+1).choose 2 ≤ P.nullity := by
  rw [← rigidData_dimension]
  exact LinearMap.finrank_le_finrank_of_injective (P.rigidMotion_injective h)

theorem nullity_iff_rigid (h : P.ConvexRealization) :
    P.nullity = (d+1).choose 2 ↔ Function.Surjective P.rigidMotion := by
  rw [← rigidData_dimension, ← LinearMap.range_eq_top]
  have eq := LinearMap.finrank_range_of_inj (P.rigidMotion_injective h)
  exact ⟨fun he => Submodule.eq_top_of_finrank_eq (eq.trans he.symm),
    fun ht => by rw [ht, finrank_top] at eq; exact eq⟩

end Framework
end ProjectiveRigidity
