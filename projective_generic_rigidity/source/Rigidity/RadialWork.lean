module
public import Rigidity.PolarMatrix

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

/-- Virtual changes in the codimension-two weights, given compatible
changes of support numbers on the rank-three intervals. -/
def variation (y : P.Face → Space d) (U : P.Face) : ℝ :=
  ∑ W : Link U, mass W.val * ⟪b W,y W.val⟫

theorem variation_eq (i : Link S) (y z : P.Face → Space d)
    (x : Link S → ℝ)
    (eq : ∀ (U : Link i.val) (W : Link U.val), cut i x U = ⟪b U,z W.val⟫) :
    form (variation y) x i =
      ∑ U : Link i.val, ∑ W : Link U.val,
        mass W.val * ⟪b U,y W.val⟫ * ⟪b W,z W.val⟫ := by
  rw [← wedge_scalar i.val z y mass]
  unfold form variation
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [eq U W]
  ring

theorem variation_kill (y : P.Face → Space d)
    (eq : ∀ (i : Link S) (U : Link i.val) (W : Link U.val), ⟪b U,y W.val⟫ = ⟪b U,y U.val⟫)
    (i : Link S) (x : Space d) :
    form (variation y) (fun j => ⟪b j,x⟫) i = 0 := by
  rw [variation_eq i y (fun _ => x) _ (fun U _ => cut_eval i x U)]
  -- Cancellation for virtual changes needs the local compatibility of y.
  refine Finset.sum_eq_zero fun U _ => ?_
  rw [← zero_mul ⟪b U,y U.val⟫,← (balance U.val).scalar x,Finset.sum_mul]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [eq i U W]
  ring

theorem cut_of_matches (x : Link S → ℝ) (i : Link S) (U : Link i.val)
    {T : P.Face} (le : U.val ≤ T) {y : Space d}
    (matchT : ∀ j, j.val ≤ T → x j = ⟪b j,y⟫) :
    cut i x U = ⟪b U,y⟫ := by
  rw [cut,matchT _ ((other_le i U).trans le),matchT _ (U.property.1.trans le),pair_upper]

omit [Fintype V] in
theorem dim_two_steps (i : Link S) (U : Link i.val) :
    (dim U.val : ℝ) = (dim S : ℝ) - 2 := by
  rw [dim_link_sub U,dim_link_sub i]; ring

theorem variation_rows (x : Link S → ℝ) (y : P.Face → Space d)
    (hy : ∀ T (i : Link S), i.val ≤ T → x i = ⟪b i,y T⟫) (i : Link S) :
    form (variation y) height i = ((dim S : ℝ) - 2) * H x i := by
  rw [variation_eq i y (fun T => point T - point S) _
    (fun U W => cut_height i U W.property.1),H,form,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← mul_assoc,← dim_two_steps i U,← mass_at (balance U.val) (point S),Finset.sum_mul]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [cut_of_matches x i U W.property.1 (hy W.val)]
  ring

theorem radial_work (hd : 3 ≤ dim S) (u : Link S → Space d) (hu : BarField site u Adj)
    (linear : ∀ T : P.Face, dim T = 0 → ∃ y : Space d, ∀ i : Link S, i.val ≤ T →
      ⟪site i,u i⟫ = ⟪site i,y⟫) :
    energy (M mass) (fun i => ⟪site i,u i⟫) = 0 := by
  let x (i : Link S) := ⟪b i,u i⟫
  have compatible (T : P.Face) : ∃ y : Space d, ∀ i : Link S, i.val ≤ T → x i = ⟪b i,y⟫ := by
    obtain ⟨F,le,hF⟩ := reaches_top T
    obtain ⟨y,hy⟩ := linear F hF
    refine ⟨y,fun i hi => ?_⟩
    rw [show x i = height i * ⟪site i,u i⟫ from (height_pair i _).symm,
      hy i (hi.trans le),height_pair]
  choose y hy using compatible
  have same (i : Link S) (U : Link i.val) (W : Link U.val) : ⟪b U,y W.val⟫ = ⟪b U,y U.val⟫ :=
    (cut_of_matches x i U W.property.1 (hy W.val)).symm.trans
      (cut_of_matches x i U le_rfl (hy U.val))
  have work := M_work (variation y) (variation_kill y same) u hu
  simp only [variation_rows x y hy,mul_assoc,← Finset.mul_sum] at work
  have pos : 2 < (dim S : ℝ) := by exact_mod_cast (show 2 < dim S from hd)
  have ex : scale (fun i => ⟪site i,u i⟫) = x := funext fun i => height_pair i _
  rw [M_energy,ex]
  exact (mul_eq_zero.mp work).resolve_left (sub_pos.mpr pos).ne'

end ProjectiveRigidity.Polytope
