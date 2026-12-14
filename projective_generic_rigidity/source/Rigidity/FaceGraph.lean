module
public import Rigidity.FaceAngles

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

/-- The whole polar face or its section by a higher face. -/
def Region (D : P.Face → Prop) : Prop :=
  (∀ T, D T) ∨ ∃ W, ∀ T, D T ↔ T ≤ W

omit [Fintype V] in
theorem Region.down {D : P.Face → Prop} (dreg : Region D) {R T : P.Face} (le : R ≤ T)
    (ht : D T) : D R := by
  rcases dreg with all | ⟨W,h⟩
  · exact all R
  · exact (h R).mpr (le.trans ((h T).mp ht))

omit [Fintype V] in
theorem improve_iff (i : Link S) (x : Space d) (m : ℝ) (v : V) (hn : v ∉ i.val.val) :
    m < ratio i.val v (x - m • (point i.val - point S)) ↔ m < ratio S v x := by
  have hv : v ∉ S.val := fun h => hn (i.property.1 h)
  rw [ratio,ratio,lt_div_iff₀ (slack_pos hn),lt_div_iff₀ (slack_pos hv),
    inner_sub_right,real_inner_smul_right,inner_sub_right,slack,slack]
  constructor <;> intro h <;> linarith

/-- Move from i along an edge in the prescribed section to increase a
linear functional. This also handles a negative value at i. -/
theorem improving_neighbor (hd : 2 ≤ dim S) {D : P.Face → Prop} (reg : Region D)
    {i j : Link S} (hi : D i.val) (hj : D j.val) {x : Space d} (hx : x ∈ tangent S)
    (better : ⟪b i,x⟫ / height i < ⟪b j,x⟫ / height j) :
    ∃ U : Link i.val, D U.val ∧ ⟪b i,x⟫ / height i < ⟪b (other i U),x⟫ / height (other i U) := by
  let m := ⟪b i,x⟫ / height i
  let y := x - m • (point i.val - point S)
  have hy : y ∈ tangent i.val := by
    apply (step_tangent i ((tangent S).sub_mem hx
      ((tangent S).smul_mem _ (point_sub_mem i.property.1)))).mpr
    rw [inner_sub_right,real_inner_smul_right,height_at i le_rfl]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (height_pos i).ne').symm
  have ne : j ≠ i := by rintro rfl; exact lt_irrefl _ better
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp (incomparable ne)
  have good : m < ratio i.val v y := by
    rw [improve_iff i x m v hn,ratio_step j hv (fun h => hn (i.property.1 h)) hx]
    exact better
  have step : ∃ U : Link i.val, D U.val ∧ m < ⟪b U,y⟫ / height U := by
    rcases reg with all | ⟨W,hW⟩
    · by_cases hz : y = 0
      · obtain ⟨U⟩ := link_nonempty (S := i.val) (by have := i.property.dim_eq; omega)
        refine ⟨U,all _,?_⟩
        simpa [ratio,hz] using good
      obtain ⟨U,_,hm⟩ := first_contact hy hz
      exact ⟨U,all _,good.trans_le (hm v hn)⟩
    · have lt : i.val < W := lt_of_le_not_ge ((hW _).mp hi)
        (fun le => hn (le (((hW _).mp hj) hv)))
      obtain ⟨U,hU,hm⟩ := maximizing_link lt hy
      exact ⟨U,(hW _).mpr hU,good.trans_le (hm v ⟨((hW _).mp hj) hv,hn⟩)⟩
  obtain ⟨U,hU,hm⟩ := step
  obtain ⟨k,hk,hki⟩ := Set.not_subset.mp (incomparable (other_ne i U))
  rw [← ratio_step U (other_le i U hk) hki hy,improve_iff i x m k hki,
    ratio_step (other i U) hk (fun h => hki (i.property.1 h)) hx] at hm
  exact ⟨U,hU,hm⟩

/-- Connectivity in the form used for propagating linear functions and
the equality condition in the maximum principle. -/
theorem propagate (hd : 2 ≤ dim S) {D : P.Face → Prop} (reg : Region D)
    (A : Link S → Prop) (start : ∃ i, D i.val ∧ A i)
    (step : ∀ i, D i.val → A i → ∀ U : Link i.val, D U.val → A (other i U))
    (j : Link S) (hj : D j.val) : A j := by
  let x := point j.val - point S
  let f (i : Link S) := ⟪b i,x⟫ / height i
  obtain ⟨i,⟨di,ai⟩,max⟩ := Set.exists_max_image {i : Link S | D i.val ∧ A i} f
    (Set.toFinite _) start
  by_cases eq : i = j
  · exact eq ▸ ai
  have better : f i < f j := by
    have e : f j = 1 := div_self (height_pos j).ne'
    rw [e]
    exact (div_lt_one (height_pos i)).mpr (step_strict eq)
  obtain ⟨U,hU,lt⟩ := improving_neighbor hd reg di hj (point_sub_mem j.property.1) better
  exact False.elim (lt.not_ge (max _ ⟨reg.down (other_le i U) hU,step i di ai U hU⟩))

end ProjectiveRigidity.Polytope
