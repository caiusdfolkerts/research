module
public import Rigidity.GraphSquares
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.StressGraph
open Module
open scoped RealInnerProductSpace Classical
variable {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    (G : StressGraph I J)

/-- A symmetric operator between the two quadratic bounds can have
positive spectrum only at eigenvalue one. -/
theorem spectral_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : Module.End ℝ E) (sym : T.IsSymmetric) (e : E)
    (top : ∀ v, ⟪T v,v⟫ ≤ ⟪v,v⟫ ∧ (⟪T v,v⟫ = ⟪v,v⟫ → ∃ c : ℝ, v = c • e))
    (boch : ∀ v, ⟪T v,v⟫ ≤ ⟪T v,T v⟫)
    (x : E) (orth : ⟪x,e⟫ = 0) : ⟪T x,x⟫ ≤ 0 := by
  let b := sym.eigenvectorBasis (n := finrank ℝ E) rfl
  let ev := sym.eigenvalues (n := finrank ℝ E) rfl
  have eigen : ∀ i, T (b i) = ev i • b i := sym.apply_eigenvectorBasis rfl
  have unit (i) : ⟪b i,b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow]
  rw [← b.sum_inner_mul_inner (T x) x]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [sym x (b i),eigen,real_inner_smul_right,real_inner_comm (b i) x,mul_assoc]
  rcases le_or_gt (ev i) 0 with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg h (mul_self_nonneg _)
  have up := (top (b i)).1
  have low := boch (b i)
  simp only [eigen,real_inner_smul_left,real_inner_smul_right,unit,mul_one] at up low
  have eq : ev i = 1 := up.antisymm (by nlinarith)
  obtain ⟨c,hc⟩ := (top (b i)).2 (by rw [eigen,eq,one_smul])
  rw [hc,real_inner_smul_left,real_inner_comm x e,orth]
  simp

abbrev Hilbert (I : Type*) := EuclideanSpace ℝ I

def root (i : I) := Real.sqrt (G.m i)
def principal : Hilbert I := WithLp.toLp 2 G.root
def down (x : Hilbert I) (i : I) := x i / G.root i
def up (x : I → ℝ) : Hilbert I := WithLp.toLp 2 (fun i => G.root i * x i)

theorem root_pos (i : I) : 0 < G.root i := Real.sqrt_pos.mpr (G.mpos i)
theorem root_sq (i : I) : G.root i ^ 2 = G.m i := Real.sq_sqrt (G.mpos i).le

theorem down_up (x : I → ℝ) : G.down (G.up x) = x := by
  funext i
  exact mul_div_cancel_left₀ _ (G.root_pos i).ne'

theorem root_down (x : Hilbert I) (i : I) : G.root i * G.down x i = x i :=
  mul_div_cancel₀ _ (G.root_pos i).ne'

/-- Conjugate the graph form by the inverse square roots of its row sums. -/
def operator : Module.End ℝ (Hilbert I) where
  toFun x := WithLp.toLp 2 (fun i => G.A (G.down x) i / G.root i)
  map_add' x y := by
    have e : G.down (x + y) = fun i => G.down x i + G.down y i := by
      funext i
      simp only [down,PiLp.add_apply,add_div]
    ext i
    change G.A (G.down (x + y)) i / _ = G.A (G.down x) i / _ + G.A (G.down y) i / _
    rw [e,G.A_add,add_div]
  map_smul' c x := by
    have e : G.down (c • x) = fun i => c * G.down x i := by
      funext i
      simp only [down,PiLp.smul_apply,smul_eq_mul,mul_div_assoc]
    ext i
    change G.A (G.down (c • x)) i / _ = c * (G.A (G.down x) i / _)
    rw [e,G.A_mul,mul_div_assoc]

theorem operator_apply (x : Hilbert I) (i : I) :
    G.operator x i = G.A (G.down x) i / G.root i := rfl

theorem pair (x y : Hilbert I) : ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.inner_apply,mul_comm]

theorem operator_pair (x y : Hilbert I) :
    ⟪G.operator x,y⟫ = ∑ i, G.A (G.down x) i * G.down y i := by
  rw [pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [operator_apply,down,div_mul_eq_mul_div,mul_div_assoc]

theorem down_pair (x : Hilbert I) : ⟪x,x⟫ = ∑ i, G.m i * G.down x i ^ 2 := by
  rw [pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← G.root_sq,← mul_pow,G.root_down,pow_two]

theorem operator_symmetric : G.operator.IsSymmetric := by
  intro x y
  rw [G.operator_pair,real_inner_comm (G.operator y),G.operator_pair,G.symm]

theorem operator_top (x : Hilbert I) :
    ⟪G.operator x,x⟫ ≤ ⟪x,x⟫ ∧ (⟪G.operator x,x⟫ = ⟪x,x⟫ → ∃ c : ℝ, x = c • G.principal) := by
  rw [G.operator_pair,G.down_pair]
  refine ⟨(G.upper _).1,fun e => ?_⟩
  obtain ⟨c,hc⟩ := (G.upper (G.down x)).2 e
  refine ⟨c,?_⟩
  ext i
  change x i = c * G.root i
  rw [← G.root_down x i,hc,mul_comm]

theorem operator_bochner (boch : G.Bochner) (x : Hilbert I) :
    ⟪G.operator x,x⟫ ≤ ⟪G.operator x,G.operator x⟫ := by
  rw [G.operator_pair,pair]
  apply (boch (G.down x)).trans_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [operator_apply,← pow_two,div_pow,G.root_sq]

theorem neg_of_bochner (boch : G.Bochner) : G.Neg := by
  intro x hx
  have orth : ⟪G.up x,G.principal⟫ = 0 := by
    rw [pair,← hx,mean]
    refine Finset.sum_congr rfl fun i _ => ?_
    change G.root i * x i * G.root i = G.m i * x i
    rw [← G.root_sq]; ring
  have h := spectral_bound _ G.operator_symmetric _ G.operator_top
    (G.operator_bochner boch) _ orth
  rw [G.operator_pair,G.down_up] at h
  exact h

end ProjectiveRigidity.StressGraph
