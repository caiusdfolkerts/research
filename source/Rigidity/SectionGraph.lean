module
public import Rigidity.SectionFrame

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} {W : Third S}

variable [Fintype V] (i : Node W) (e : Side i)

def firstSide := Classical.choice (side_nonempty i)
def sideWeight := coeff i.val e.val / delta e
def vertexWeight :=
  height i.val * sine e.val (peak e) / (delta e * delta (turn i e))

theorem sideWeight_pos : 0 < sideWeight i e := div_pos (coeff_pos _ _) (delta_pos _)
theorem vertexWeight_pos : 0 < vertexWeight i e :=
  div_pos (mul_pos (height_pos _) (sine_pos _ _)) (mul_pos (delta_pos _) (delta_pos _))

@[simp] theorem sideWeight_reverse :
    sideWeight (across i e) (returning i e) = sideWeight i e := by
  change coeff (other i.val e.val) (back i.val e.val) / delta e = _
  rw [coeff_back]; rfl

/-- The equilibrium form of the section, in coordinates centered at its
vertex average. -/
def sectionGraph (W : Third S) : StressGraph (Node W) Side where
  dst i e := across i e
  w i e := sideWeight i e
  m i := vertexWeight i (firstSide i)
  wpos i e := sideWeight_pos i e
  mpos i := vertexWeight_pos i _
  flip f := by
    have eq := sum_darts W (fun j u => sideWeight j u * f j (across j u))
    simpa only [sideWeight_reverse,across_return] using eq.symm
  connected := section_connected

theorem sideWeight_pair (x : Space d) (hi : ⟪b i.val,x⟫ = 0) :
    sideWeight i e * (⟪relative (across i e),x⟫ - ⟪relative i,x⟫) =
      height i.val * ⟪b e.val,x⟫ / delta e := by
  rw [relative,relative,inner_sub_left,inner_sub_left,sub_sub_sub_cancel_right,
    site_pair,site_pair,hi,zero_div,sub_zero]
  change sideWeight i e * (⟪b (other i.val e.val),x⟫ / height (other i.val e.val)) = _
  rw [pair_other,hi,mul_zero,zero_add,sideWeight,coeff]
  have hs := sine_pos i.val e.val
  have hh := height_pos (other i.val e.val)
  have he := delta_pos e
  field_simp

theorem section_orthogonal (x : Space d) (hi : ⟪b i.val,x⟫ = 0) :
    (sectionGraph W).A (fun k => ⟪relative k,x⟫) i = 0 := by
  let a := firstSide i
  change vertexWeight i a * ⟪relative i,x⟫ +
    ∑ u : Side i, sideWeight i u * (⟪relative (across i u),x⟫ - ⟪relative i,x⟫) = 0
  rw [side_pair i a,Finset.sum_pair (turn_ne i a).symm,sideWeight_pair i a x hi,
    sideWeight_pair i (turn i a) x hi,relative,inner_sub_left,site_pair,hi,zero_div,
    zero_sub,vertexWeight]
  have h₁ := delta_pos a
  have h₂ := delta_pos (turn i a)
  have h₃ := height_pos i.val
  have eq := turn_pair i a x hi
  field_simp
  rw [eq]
  ring

theorem section_equilibrium (x : Space d) (i : Node W) :
    (sectionGraph W).A (fun k => ⟪relative k,x⟫) i = 0 := by
  let y := x - (⟪b i.val,x⟫ / height i.val) • tip W
  have hi : ⟪b i.val,y⟫ = 0 := by
    unfold y tip
    rw [inner_sub_right,real_inner_smul_right,height_at i.val i.property,
      div_mul_cancel₀ _ (height_pos i.val).ne',sub_self]
  have eq (k : Node W) : ⟪relative k,y⟫ = ⟪relative k,x⟫ := by
    unfold y
    rw [inner_sub_right,real_inner_smul_right,relative_tip,mul_zero,sub_zero]
  simpa only [eq] using section_orthogonal i y hi

theorem section_polygon (W : Third S) : Polygon (sectionGraph W) relative where
  degree i := by
    let a := firstSide i
    refine ⟨a,turn i a,(turn_ne i a).symm,?_⟩
    rw [side_pair i a]
    ext; simp
  distinct i u := across_ne i u
  reverse i u := ⟨returning i u,across_return i u⟩
  vertex := relative_vertex
  edge := relative_edge
  planar := relative_plane W
  equilibrium := section_equilibrium

end ProjectiveRigidity.Polytope
