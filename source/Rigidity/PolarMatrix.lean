module
public import Rigidity.PolarForm

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

/-- The symmetric stress in vertex coordinates is obtained by conjugating
the form on unit conormals by the diagonal of support heights. -/
def M (w : P.Face → ℝ) (i j : Link S) : ℝ :=
  form w (scale (Pi.single j 1)) i * height i

theorem form_single (w : P.Face → ℝ) (i : Link S) (x : Link S → ℝ) :
    (∑ j, form w x j * scale (Pi.single i 1) j) = form w x i * height i := by
  rw [Finset.sum_eq_single i]
  · simp [scale]
  · intro j _ ne
    simp [scale,Pi.single_eq_of_ne ne]
  · simp

theorem M_symm (w : P.Face → ℝ) (i j : Link S) : M w i j = M w j i := by
  rw [M,M,← form_single,form_symm,form_single]

theorem M_apply (w : P.Face → ℝ) (x : Link S → ℝ) (i : Link S) :
    (∑ j, M w i j * x j) = form w (scale x) i * height i := by
  rw [← form_single,form_symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M_symm,M,mul_assoc]
  rfl

theorem M_rows (w : P.Face → ℝ) (i : Link S) :
    (∑ j, M w i j) = form w height i * height i := by
  have e : scale (fun _ : Link S => 1) = height := by funext j; exact mul_one _
  simpa only [e,mul_one] using M_apply w (fun _ => 1) i

theorem M_support (w : P.Face → ℝ) (i j : Link S) (h : M w i j ≠ 0) : i = j ∨ Adj i j := by
  by_contra! hne
  apply h
  have ne (U : Link i.val) : other i U ≠ j := fun e => hne.2 ⟨U,e⟩
  simp only [M,form,cut,scale,Pi.single_eq_of_ne hne.1,Pi.single_eq_of_ne (ne _),
    mul_zero,sub_zero,zero_div,Finset.sum_const_zero,zero_mul]

theorem M_pair (w : P.Face → ℝ) (u : Link S → Space d) (i : Link S) (x : Space d) :
    ⟪stressAction (M w) u i,x⟫ = form w (fun j => ⟪height j • u j,x⟫) i * height i := by
  simp only [stressAction,sum_inner,real_inner_smul_left,M_apply]
  rfl

theorem M_equilibrium (w : P.Face → ℝ)
    (kill : ∀ (i : Link S) (x : Space d), form w (fun j => ⟪b j,x⟫) i = 0)
    (i : Link S) : stressAction (M w) site i = 0 := by
  apply ext_inner_right ℝ
  intro x
  simp only [M_pair,height_site,kill,zero_mul,inner_zero_left]

theorem M_mass_equilibrium (i : Link S) : stressAction (M mass) site i = 0 :=
  M_equilibrium mass (fun j x => H_eval x j) i

theorem M_energy (x : Link S → ℝ) :
    energy (M mass) x = ∑ i, H (scale x) i * scale x i := by
  unfold energy
  simp only [M_apply,mul_assoc]
  rfl

theorem M_balance (x : Link S → ℝ) :
    balanced (M mass) x ↔ ∑ i, H height i * scale x i = 0 := by
  unfold balanced
  simp only [M_rows,mul_assoc]
  rfl

theorem M_work (w : P.Face → ℝ)
    (kill : ∀ (i : Link S) (x : Space d), form w (fun j => ⟪b j,x⟫) i = 0)
    (u : Link S → Space d) (hu : BarField site u Adj) :
    ∑ i, form w height i * ⟪b i,u i⟫ = 0 := by
  have bar (i j : Link S) (ne : M w i j ≠ 0) : ⟪site i-site j,u i-u j⟫ = 0 := by
    rcases M_support w i j ne with rfl | e
    · simp
    · exact hu i j e
  simpa only [M_rows,mul_assoc,height_pair] using
    stressWork site u (M w) (M_symm w) (M_equilibrium w kill) bar

end ProjectiveRigidity.Polytope
