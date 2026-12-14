module
public import Rigidity.PolarDivergence
public import Rigidity.PolarCriterion

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face}

/-- The vertex of the normalized section corresponding to a polar facet. -/
def site (i : Link S) := (height i)⁻¹ • b i

theorem height_site (i : Link S) : height i • site i = b i :=
  smul_inv_smul₀ (height_pos i).ne' _

theorem site_pair (i : Link S) (x : Space d) :
    ⟪site i,x⟫ = ⟪b i,x⟫ / height i := by
  rw [site,real_inner_smul_left,div_eq_inv_mul]

theorem site_on (i : Link S) {T : P.Face} (le : i.val ≤ T) :
    ⟪site i,point T - point S⟫ = 1 := by
  rw [site_pair,height_at i le, div_self (height_pos i).ne']

theorem height_pair (i : Link S) (x : Space d) : height i * ⟪site i,x⟫ = ⟪b i,x⟫ := by
  rw [← real_inner_smul_left,height_site]

def scale (x : Link S → ℝ) (i : Link S) := height i * x i

variable [Fintype V]

def Adj (i j : Link S) : Prop := ∃ U : Link i.val, other i U = j

/-- Linear restriction of support numbers to the tangent hyperplane at i. -/
def cut (i : Link S) (x : Link S → ℝ) (U : Link i.val) : ℝ :=
  (x (other i U) - cosine i U * x i) / sine i U

theorem cut_eval (i : Link S) (y : Space d) (U : Link i.val) :
    cut i (fun j => ⟪b j,y⟫) U = ⟪b U,y⟫ := (pair_upper i U y).symm

theorem cut_height (i : Link S) (U : Link i.val) {T : P.Face} (le : U.val ≤ T) :
    cut i height U = ⟪b U,point T - point S⟫ := (upper_height i U le).symm

theorem cut_smul (i : Link S) (c : ℝ) (x : Link S → ℝ) :
    cut i (fun j => c * x j) = fun U => c * cut i x U := by
  funext U
  unfold cut
  ring

theorem cut_sub (i : Link S) (x y : Link S → ℝ) :
    cut i (fun j => x j - y j) = fun U => cut i x U - cut i y U := by
  funext U
  unfold cut
  ring

/-- A form on the support numbers, with arbitrary codimension-two weights. -/
def form (w : P.Face → ℝ) (x : Link S → ℝ) (i : Link S) :=
  ∑ U : Link i.val, w U.val * cut i x U

def H (x : Link S → ℝ) : Link S → ℝ := form mass x

theorem form_symm (w : P.Face → ℝ) (x y : Link S → ℝ) :
    (∑ i, form w x i * y i) = ∑ i, form w y i * x i := by
  have swap := sum_reverse S (fun i U => w U.val * x i * y (other i U) / sine i U)
  simp only [back_val,other_back,sine_back] at swap
  have expand (u v : Link S → ℝ) (i : Link S) :
      form w u i * v i =
        (∑ U : Link i.val, w U.val * u (other i U) * v i / sine i U) -
        ∑ U : Link i.val, w U.val * cosine i U * u i * v i / sine i U := by
    rw [form,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold cut
    ring
  simp only [expand,Finset.sum_sub_distrib,swap]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun U _ => by ring

theorem H_symm (x y : Link S → ℝ) :
    (∑ i, H x i * y i) = ∑ i, H y i * x i := form_symm mass x y

theorem H_eval (y : Space d) (i : Link S) : H (fun j => ⟪b j,y⟫) i = 0 := by
  simp only [H,form,cut_eval,(balance i.val).scalar]

theorem H_height (i : Link S) : H height i = ((dim S : ℝ) - 1) * mass i.val := by
  rw [← dim_link_sub i,← mass_at (balance i.val) (point S)]
  exact Finset.sum_congr rfl fun U _ => by rw [cut_height i U le_rfl]

theorem H_height_pos (hd : 2 ≤ dim S) (i : Link S) : 0 < H height i := by
  rw [H_height]
  exact mul_pos (sub_pos.mpr (by exact_mod_cast (show 1 < dim S from hd))) (mass_pos _)

theorem H_sub (x y : Link S → ℝ) (i : Link S) :
    H (fun j => x j - y j) i = H x i - H y i := by
  simp only [H,form,cut_sub,mul_sub,Finset.sum_sub_distrib]

theorem H_smul (c : ℝ) (x : Link S → ℝ) (i : Link S) :
    H (fun j => c * x j) i = c * H x i := by
  simp only [H,form,cut_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ => by ring

theorem H_shift (x : Link S → ℝ) (y : Space d) (i : Link S) :
    H (fun j => x j - ⟪b j,y⟫) i = H x i := by rw [H_sub,H_eval,sub_zero]

theorem H_cut_height (i : Link S) (U : Link i.val) :
    H (cut i height) U = H height U := by
  have eq : cut i height = fun U => height U - ⟪b U,point S - point i.val⟫ := by
    funext W
    rw [cut_height i W le_rfl,height,← inner_sub_right,sub_sub_sub_cancel_right]
  rw [eq,H_shift]

theorem H_cut_pair (i : Link S) (x : Link S → ℝ) :
    (∑ U, H (cut i x) U * cut i height U) = ((dim S : ℝ) - 2) * H x i := by
  rw [H_symm]
  simp only [H_cut_height,H_height,dim_link_sub i,show (dim S : ℝ) - 1 - 1 =
    (dim S : ℝ) - 2 by ring,mul_assoc,← Finset.mul_sum]
  rfl

end ProjectiveRigidity.Polytope
