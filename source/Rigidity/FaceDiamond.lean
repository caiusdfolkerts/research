module
public import Rigidity.FaceSpan

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} (i : Link S) (U : Link i.val)

theorem upper_orth : ⟪b i,b U⟫ = 0 := perp (b_flat i) (b_tan U)

theorem upper_mem : b U ∈ tangent S := tangent_anti i.property.1 (b_tan U)

theorem expand_two {v : Space d} (hv : v ∈ sectionSpace S U.val) :
    v = ⟪b i,v⟫ • b i + ⟪b U,v⟫ • b U := by
  have mem : v - ⟪b i,v⟫ • b i ∈ sectionSpace i.val U.val :=
    ⟨remove_normal i hv.1, (flat U.val).sub_mem hv.2
      ((flat U.val).smul_mem _ (flat_mono U.property.1 (b_flat i)))⟩
  have e := along_step U mem
  rw [inner_sub_right,real_inner_smul_right,real_inner_comm (b i) (b U),
    upper_orth,mul_zero,sub_zero] at e
  exact (sub_eq_iff_eq_add'.mp e)

theorem incomparable {i j : Link S} (ne : j ≠ i) : ¬ j.val ≤ i.val :=
  fun le => ne (Subtype.ext (eq_of_rank le (by rw [i.property.2,j.property.2])))

theorem other_positive {j : Link S} (le : j.val ≤ U.val) (ne : j ≠ i) :
    0 < ⟪b U,b j⟫ := by
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp (incomparable ne)
  have e₁ := ratio_step U (le hv) hn (b_tan U)
  rw [b_unit,ratio] at e₁
  have pos := (div_eq_iff (slack_pos hn).ne').mp e₁
  have k : v ∉ S.val := fun h => hn (i.property.1 h)
  have e₂ := ratio_step j hv k (upper_mem i U)
  rw [ratio,pos] at e₂
  rw [real_inner_comm, (eq_div_iff (height_pos j).ne').mp e₂ |>.symm]
  exact mul_pos (div_pos (mul_pos (one_div_pos.mpr (height_pos U)) (slack_pos hn))
    (slack_pos k)) (height_pos j)

theorem other_unique {j k : Link S}
    (jle : j.val ≤ U.val) (jne : j ≠ i) (kle : k.val ≤ U.val) (kne : k ≠ i) : j = k := by
  have bound (l m : Link S) (hl : l.val ≤ U.val) (nl : l ≠ i)
      (hm : m.val ≤ U.val) (nm : m ≠ i) (diff : l ≠ m) :
      ⟪b i,b m⟫ / ⟪b U,b m⟫ < ⟪b i,b l⟫ / ⟪b U,b l⟫ := by
    let x := point U.val - point m.val
    have pos (j : Link S) (hj : j.val ≤ U.val) (nj : j ≠ m) : 0 < ⟪b j,x⟫ := by
      have e := height_at j hj
      have h := step_strict nj
      unfold x
      rw [inner_sub_right]
      rw [inner_sub_right] at e h
      linarith
    have expand (j : Link S) (h : j.val ≤ U.val) :
        ⟪b j,x⟫ = ⟪b i,b j⟫ * ⟪b i,x⟫ + ⟪b U,b j⟫ * ⟪b U,x⟫ := by
      conv_lhs => rw [expand_two i U (v := b j) ⟨b_tan j,flat_mono h (b_flat j)⟩]
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    have pm := perp (b_flat m) (point_sub_mem hm)
    change ⟪b m,x⟫ = 0 at pm
    have pl := pos l hl diff
    rw [expand m hm] at pm
    rw [expand l hl] at pl
    apply lt_of_mul_lt_mul_right _ (pos i U.property.1 nm.symm).le
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    have e : ⟪b i,b m⟫ * ⟪b i,x⟫ / ⟪b U,b m⟫ = -⟪b U,x⟫ := by
      rw [div_eq_iff (other_positive i U hm nm).ne']
      linarith
    rw [e,lt_div_iff₀ (other_positive i U hl nl)]
    linarith
  by_contra h
  exact lt_asymm (bound j k jle jne kle kne h) (bound k j kle kne jle jne (Ne.symm h))

variable [Fintype V]

theorem other_exists : ∃ j : Link S, j.val ≤ U.val ∧ j ≠ i := by
  obtain ⟨j,le,top⟩ := maximizing_link (i.property.lt.trans U.property.lt) (upper_mem i U)
  obtain ⟨v,hv,hn⟩ := new_label U.property.lt
  refine ⟨j,le,?_⟩
  intro e
  subst j
  have nonpos := top v ⟨hv,fun h => hn (i.property.1 h)⟩
  rw [upper_orth,zero_div,ratio,div_le_iff₀ (slack_pos (fun h => hn (i.property.1 h))),
    zero_mul] at nonpos
  have q := ratio_step U hv hn (b_tan U)
  rw [b_unit,ratio] at q
  exact (div_nonpos_of_nonpos_of_nonneg nonpos (slack_pos hn).le).not_gt
    (q.symm ▸ one_div_pos.mpr (height_pos U))

/-- The second intermediate face in the rank-two interval [S,U]. -/
def other : Link S := (other_exists i U).choose

theorem other_le : (other i U).val ≤ U.val := (other_exists i U).choose_spec.1
theorem other_ne : other i U ≠ i := (other_exists i U).choose_spec.2

theorem other_eq {j : Link S} (le : j.val ≤ U.val) (ne : j ≠ i) : other i U = j :=
  other_unique i U (other_le i U) (other_ne i U) le ne

def back : Link (other i U).val :=
  ⟨U.val,other_le i U,by rw [U.property.2,i.property.2,(other i U).property.2]⟩

@[simp] theorem back_val : (back i U).val = U.val := rfl

@[simp] theorem other_back : other (other i U) (back i U) = i :=
  other_eq _ _ U.property.1 (other_ne i U).symm

theorem intermediate {j : Link S} (le : j.val ≤ U.val) : j = i ∨ j = other i U :=
  or_iff_not_imp_left.mpr fun ne => (other_eq i U le ne).symm

abbrev Flags (S : P.Face) := Σ i : Link S, Link i.val

def reverseFlag (e : Flags S) : Flags S := ⟨other e.1 e.2, back e.1 e.2⟩

omit [Fintype V] in
theorem flag_ext {x y : Flags S} (e : x.1 = y.1) (e' : x.2.val = y.2.val) : x = y := by
  obtain ⟨i,U⟩ := x
  obtain ⟨j,W⟩ := y
  change i = j at e
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext e')

theorem reverse_involutive : Function.Involutive (reverseFlag (S := S)) := by
  rintro ⟨i,U⟩
  exact flag_ext (other_back i U) rfl

theorem sum_reverse {A : Type*} [AddCommMonoid A] (S : P.Face)
    (f : ∀ i : Link S, Link i.val → A) :
    ∑ i : Link S, ∑ U : Link i.val, f (other i U) (back i U) =
      ∑ i : Link S, ∑ U : Link i.val, f i U := by
  let e := (reverse_involutive (S := S)).toPerm
  have eq := Equiv.sum_comp e (fun x : Flags S => f x.1 x.2)
  simp only [Fintype.sum_sigma] at eq
  exact eq

end ProjectiveRigidity.Polytope
