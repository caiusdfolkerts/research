module
public import Rigidity.StressSignature
public import Rigidity.FaceGraph
public import Rigidity.GraphSpectrum
public import Rigidity.PolygonSign

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face}

theorem site_strict (i : Link S) {T : P.Face} (le : S ≤ T) (hn : ¬ i.val ≤ T) :
    ⟪site i,point T - point S⟫ < 1 := by
  obtain ⟨v,hv,he⟩ := Set.not_subset.mp hn
  have ne : v ∉ S.val := fun h => he (le h)
  rw [site_pair,← ratio_step i hv ne (point_sub_mem le),ratio,div_lt_one (slack_pos ne),
    inner_sub_right,slack,sub_lt_sub_iff_right]
  exact below he

theorem site_vertex_support (i : Link S) :
    Supports site i i (point i.val - point S) := by
  have eq := site_on i le_rfl
  refine ⟨eq,eq,fun k ne _ => ?_⟩
  rw [site_pair,div_lt_one (height_pos k)]
  exact step_strict ne

variable [Fintype V]

theorem site_edge_support (i : Link S) (U : Link i.val) :
    Supports site i (other i U) (point U.val - point S) := by
  refine ⟨site_on i U.property.1,site_on _ (other_le i U),fun k hi hj => ?_⟩
  exact site_strict k (i.property.1.trans U.property.1) fun le =>
    (intermediate i U le).elim hi hj

def coeff (i : Link S) (U : Link i.val) :=
  height i * height (other i U) / sine i U

theorem coeff_pos (i : Link S) (U : Link i.val) : 0 < coeff i U :=
  div_pos (mul_pos (height_pos _) (height_pos _)) (sine_pos _ _)

@[simp] theorem coeff_back (i : Link S) (U : Link i.val) :
    coeff (other i U) (back i U) = coeff i U := by
  rw [coeff,other_back,sine_back,mul_comm]
  rfl

/-- Stress in the coordinates of the section, with the heights scaled to one. -/
def graph (hd : 2 ≤ dim S) : StressGraph (Link S) (fun i => Link i.val) where
  dst i U := other i U
  w i U := mass U.val * coeff i U
  m i := height i * H height i
  wpos i U := mul_pos (mass_pos _) (coeff_pos _ _)
  mpos i := mul_pos (height_pos i) (H_height_pos hd i)
  flip f := by
    have e := sum_reverse S (fun i U => mass U.val * coeff i U * f i (other i U))
    simpa only [back_val,coeff_back,other_back] using e.symm
  connected B st step i := by
    exact propagate hd (D := fun _ => True) (.inl (fun _ => trivial)) B
      (st.imp fun _ h => ⟨trivial,h⟩) (fun j _ hj U _ => step j hj U) i trivial

theorem graph_apply (hd : 2 ≤ dim S) (x : Link S → ℝ) (i : Link S) :
    (graph hd).A x i = height i * H (scale x) i := by
  change height i * H height i * x i + ∑ U : Link i.val,
    mass U.val * coeff i U * (x (other i U) - x i) = _
  unfold H form
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  unfold coeff cut scale
  ring

theorem graph_Q (hd : 2 ≤ dim S) (x : Link S → ℝ) :
    (graph hd).Q x = ∑ i, H (scale x) i * scale x i := by
  unfold StressGraph.Q
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [graph_apply]
  change _ = _ * (height i * x i)
  ring

theorem graph_mean (hd : 2 ≤ dim S) (x : Link S → ℝ) :
    (graph hd).mean x = ∑ i, H height i * scale x i := by
  unfold StressGraph.mean
  refine Finset.sum_congr rfl fun i _ => ?_
  change height i * H height i * x i = _ * (height i * x i)
  ring

theorem graph_equilibrium (hd : 2 ≤ dim S) (v : Space d) (i : Link S) :
    (graph hd).A (fun j => ⟪site j,v⟫) i = 0 := by
  rw [graph_apply,show scale (fun j : Link S => ⟪site j,v⟫) =
    (fun j => ⟪b j,v⟫) from funext (fun j => height_pair j v),H_eval,mul_zero]

theorem signature_of_graph (hd : 2 ≤ dim S) (neg : (graph hd).Neg)
    (ker : ∀ x, (∀ i, (graph hd).A x i = 0) → ∃ t : Space d, ∀ i, x i = ⟪site i,t⟫) :
    Signature S := by
  have := link_nonempty (show 0 < dim S by omega)
  intro x hz
  let f (i : Link S) := x i / height i
  have eq : scale f = x := funext fun i => mul_div_cancel₀ _ (height_pos i).ne'
  have mean : (graph hd).mean f = 0 := by rw [graph_mean,eq,hz]
  rw [← eq,← graph_Q hd]
  refine ⟨neg f mean,fun h => ?_⟩
  obtain ⟨t,ht⟩ := ker _ ((graph hd).radical neg f mean h)
  exact ⟨t,fun i => by rw [scale,ht,height_pair]⟩

end ProjectiveRigidity.Polytope
