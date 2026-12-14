module
public import Rigidity.PolarWeights

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face}

theorem dim_link (i : Link S) : (dim i.val : ℝ) + 1 = dim S := by
  exact_mod_cast i.property.dim_eq

theorem dim_link_sub (i : Link S) : (dim i.val : ℝ) = (dim S : ℝ) - 1 :=
  eq_sub_iff_add_eq.mpr (dim_link i)

variable [Fintype V]

theorem one_dim_pair (hd : dim S = 1) (i j : Link S) (ne : j ≠ i) :
    Finset.univ = {i,j} := by
  ext k
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact or_iff_not_imp_left.mpr fun e => distinct_normals
    ((one_dim_normals hd i k e).trans (one_dim_normals hd i j ne).symm)

theorem balance_one (hd : dim S = 1) : Balance S := by
  obtain ⟨i⟩ := link_nonempty (show 0 < dim S by omega)
  obtain ⟨j,ne⟩ := opposite_exists i
  have zero (k : Link S) : dim k.val = 0 := by have := k.property.dim_eq; omega
  unfold Balance
  rw [one_dim_pair hd i j ne,Finset.sum_pair ne.symm,mass_zero (zero i),mass_zero (zero j),
    one_dim_normals hd i j ne,one_smul,one_smul,add_neg_cancel]

theorem balance_step (hd : dim S ≠ 1) (ih : ∀ i : Link S, Balance i.val) : Balance S := by
  unfold Balance
  apply ext_inner_right ℝ
  intro u
  rw [sum_inner,inner_zero_left]
  simp only [real_inner_smul_left]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show (dim S : ℝ) ≠ 1 by exact_mod_cast hd))
  rw [mul_zero,Finset.mul_sum]
  calc
    _ = ∑ i : Link S, ∑ U : Link i.val,
        mass U.val * ⟪b i,u⟫ * ⟪b U,point U.val - point S⟫ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← dim_link_sub i,← mul_assoc,← mass_at (ih i) (point S),Finset.sum_mul]
      exact Finset.sum_congr rfl fun U _ => by ring
    _ = _ := by
      rw [wedge_scalar S (fun _ => u) (fun T => point T - point S) mass]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← mul_zero (height i),← (ih i).scalar u,Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [height_at i U.property.1]
      ring

theorem center_projected (i : Link S) (div : Divergence i.val) :
    ((dim S : ℝ) * mass i.val) • center i.val =
      mass i.val • (point S + height i • b i) +
        ∑ U : Link i.val, (mass U.val * ⟪b U,point U.val - point S⟫) • center U.val := by
  have hx : point S + height i • b i - point i.val ∈ tangent i.val := by
    rw [show point S + height i • b i - point i.val =
      -(point i.val - point S - height i • b i) by abel]
    exact (tangent i.val).neg_mem (remove_normal i (point_sub_mem i.property.1))
  have h := center_at div hx
  rw [dim_link] at h
  have eq (U : Link i.val) :
      ⟪b U,point U.val - (point S + height i • b i)⟫ = ⟪b U,point U.val - point S⟫ := by
    rw [← sub_sub,inner_sub_right,real_inner_smul_right,real_inner_comm (b i),
      upper_orth,mul_zero,sub_zero]
  simpa only [eq] using h

theorem divergence_step (hd : dim S ≠ 0) (bal : Balance S)
    (ih : ∀ i : Link S, Divergence i.val) : Divergence S := by
  intro u hu
  have swap := wedge_sum S (fun _ => u) (fun T => point T - point S)
    (fun T => mass T • center T)
  have lower (i : Link S) :
      (∑ U : Link i.val, (⟪b i,point U.val - point S⟫ * ⟪b U,u⟫) •
        (mass U.val • center U.val)) =
        (mass i.val * height i) • (u - ⟪b i,u⟫ • b i) := by
    have e := ih i _ (remove_normal i hu)
    have orth (U : Link i.val) : ⟪b U,b i⟫ = 0 := by rw [real_inner_comm,upper_orth]
    simp only [inner_sub_right,real_inner_smul_right,orth,mul_zero,sub_zero] at e
    rw [mul_comm (mass i.val),← smul_smul,← e,Finset.smul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [height_at i U.property.1,smul_smul,smul_smul]
    congr 1
    ring
  have upper (i : Link S) :
      (dim S : ℝ) • ((mass i.val * ⟪b i,u⟫) • center i.val) =
        (mass i.val * ⟪b i,u⟫) • point S +
        (mass i.val * height i) • (⟪b i,u⟫ • b i) +
        ∑ U : Link i.val, (⟪b i,u⟫ * ⟪b U,point U.val - point S⟫) •
          (mass U.val • center U.val) := by
    rw [smul_smul,← mul_assoc,mul_comm _ ⟪b i,u⟫,← smul_smul,center_projected i (ih i),
      smul_add,Finset.smul_sum]
    congr 1
    · module
    · refine Finset.sum_congr rfl fun U _ => ?_
      rw [smul_smul,smul_smul]
      congr 1
      ring
  apply smul_right_injective (Space d) (show (dim S : ℝ) ≠ 0 by exact_mod_cast hd)
  dsimp only
  rw [Finset.smul_sum]
  simp only [upper,Finset.sum_add_distrib,swap,lower]
  rw [← Finset.sum_smul,bal.scalar,zero_smul,zero_add]
  simp only [smul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_smul,mass_rec,← smul_smul (dim S : ℝ) (mass S),add_sub_cancel]

theorem face_identities (S : P.Face) : Balance S ∧ Divergence S := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    have bal : Balance S := by
      by_cases h : dim S = 1
      · exact balance_one h
      exact balance_step h fun i => (ih i.val (dim_lt i.property.lt)).1
    refine ⟨bal,?_⟩
    by_cases h : dim S = 0
    · have : IsEmpty (Link S) := ⟨no_link h⟩
      intro u hu
      have z := link_total hu (fun i => (no_link h i).elim)
      simp [z]
    exact divergence_step h bal fun i => (ih i.val (dim_lt i.property.lt)).2

theorem balance (S : P.Face) : Balance S := (face_identities S).1
theorem divergence (S : P.Face) : Divergence S := (face_identities S).2


theorem reaches_top (S : P.Face) : ∃ T : P.Face, S ≤ T ∧ dim T = 0 := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    by_cases h : dim S = 0
    · exact ⟨S,le_rfl,h⟩
    obtain ⟨i⟩ := link_nonempty (Nat.pos_of_ne_zero h)
    obtain ⟨T,le,e⟩ := ih i.val (dim_lt i.property.lt)
    exact ⟨T,i.property.1.trans le,e⟩

/-- An affine equation valid at all polar vertices of a face holds at its
centroid. The proof uses the first moment identity within the face. -/
theorem center_eval (S : P.Face) (x : Space d) (c : ℝ)
    (h : ∀ T : P.Face, S ≤ T → dim T = 0 → ⟪point T,x⟫ = c) :
    ⟪center S,x⟫ = c := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    by_cases hd : dim S = 0
    · rw [center_zero hd,h S le_rfl hd]
    have eq (i : Link S) : ⟪center i.val,x⟫ = c :=
      ih i.val (dim_lt i.property.lt) fun T le => h T (i.property.1.trans le)
    have vanish (u : Space d) (hu : u ∈ tangent S) : ⟪u,x⟫ = 0 := by
      have e := congrArg (fun y => ⟪y,x⟫) (divergence S u hu)
      simp only [sum_inner, real_inner_smul_left,eq,← Finset.sum_mul,
        (balance S).scalar,zero_mul] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (mass_pos S).ne'
    obtain ⟨i⟩ := link_nonempty (Nat.pos_of_ne_zero hd)
    have z := vanish _ ((tangent S).sub_mem (center_mem S) (center_sub_mem i.property.1))
    rwa [sub_sub_sub_cancel_right,inner_sub_left,eq,sub_eq_zero] at z

end ProjectiveRigidity.Polytope
