module
public import Rigidity.WitnessChart
public import Rigidity.CenteredFramework
public import Rigidity.OrbitPencil

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Axis
open Framework
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} [Fintype V] (h : Axis d) (s : ℝ) (P : Framework d V F)

abbrev poleImage := P.projectiveImage (h.matrix P.centroid s)

def pull : (h.poleImage s P).motions →ₗ[ℝ] V → Space d where
  toFun v i := ⟪h.e,P.centered i⟫ •
    (s⁻¹ • h.proj (v.val.1 i) - ⟪(h.poleImage s P).p i,v.val.1 i⟫ • h.e)
  map_add' := by
    intro v w
    funext i
    simp [inner_add_right, add_smul, smul_add, add_sub_add_comm]
  map_smul' := by
    intro t v
    funext i
    simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, Pi.smul_apply,
      map_smul, real_inner_smul_right, RingHom.id_apply]
    rw [mul_smul, smul_comm s⁻¹ t, ← smul_sub, smul_comm _ t]

variable (avoid : ∀ i, ⟪h.e,P.centered i⟫ ≠ 0)
include avoid

theorem point_pair (j : V) (w : Space d) :
    ⟪h.e,P.centered j⟫ * ⟪(h.poleImage s P).p j,w⟫ =
      s⁻¹ * ⟪P.centered j,h.proj w⟫ + ⟪h.e,w⟫ := by
  rw [← real_inner_smul_left]
  have eq : ⟪h.e,P.centered j⟫ • (h.poleImage s P).p j =
      s⁻¹ • h.proj (P.centered j) + h.e :=
    h.image_numerator P.centroid s P j (avoid j)
  rw [eq, inner_add_left, real_inner_smul_left, h.symmetric]

theorem pull_pair (v : (h.poleImage s P).motions) (i j : V) :
    ⟪P.centered j,h.pull s P v i⟫ = ⟪h.e,P.centered i⟫ *
      (⟪h.e,P.centered j⟫ * ⟪(h.poleImage s P).p j - (h.poleImage s P).p i,v.val.1 i⟫ -
        ⟪h.e,v.val.1 i⟫) := by
  simp only [pull,LinearMap.coe_mk,AddHom.coe_mk,real_inner_smul_right,inner_sub_right,
    inner_sub_left, mul_sub, h.point_pair s P avoid, real_inner_comm h.e (P.centered j)]
  ring

theorem radial_pair (v : (h.poleImage s P).motions) (i : V) :
    ⟪P.centered i,h.pull s P v i⟫ = -(⟪h.e,P.centered i⟫ * ⟪h.e,v.val.1 i⟫) := by
  rw [h.pull_pair s P avoid v i i]
  simp

theorem pull_bar (v : (h.poleImage s P).motions) :
    BarField P.centered (h.pull s P v) P.edge := by
  intro i j e
  have bar : ⟪(h.poleImage s P).p i - (h.poleImage s P).p j,v.val.1 i - v.val.1 j⟫ = 0 :=
    v.property.1 i j e
  rw [inner_sub_right] at bar
  rw [inner_sub_left,inner_sub_right,inner_sub_right, h.radial_pair s P avoid,
    h.radial_pair s P avoid, h.pull_pair s P avoid, h.pull_pair s P avoid,
    ← neg_sub ((h.poleImage s P).p i), inner_neg_left, sub_eq_zero.mp bar]
  ring

theorem pull_inverse (hs : s ≠ 0) (v : (h.poleImage s P).motions) (i : V) :
    s • h.proj (h.pull s P v i) - ⟪P.centered i,h.pull s P v i⟫ • h.e =
      ⟪h.e,P.centered i⟫ • v.val.1 i := by
  rw [h.radial_pair s P avoid]
  simp only [pull,LinearMap.coe_mk,AddHom.coe_mk,map_smul,map_sub,proj_proj,proj_e,smul_zero,
    sub_zero,neg_smul,sub_neg_eq_add]
  rw [smul_comm s,smul_inv_smul₀ hs, mul_smul, ← smul_add, decompose]

theorem pull_equation (hs : s ≠ 0) (v : (h.poleImage s P).motions) (i : V) (a : Space d) :
    ⟪P.centered i,h.pull s P v i⟫ + s^2 * ⟪a,h.proj (h.pull s P v i)⟫ =
      ⟪h.e,P.centered i⟫ * ⟪h.normal s a,v.val.1 i⟫ := by
  conv_rhs => rw [← real_inner_smul_right]
  rw [← h.pull_inverse s P avoid hs, normal, inner_sub_left,
    inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    paired, orth, orth', unit]
  ring

variable (realized : P.ConvexRealization) (hs : s ≠ 0)
include realized hs

omit avoid in
theorem raw_nonzero (f : F) :
    P.rawNormal (h.matrix P.centroid s) f ≠ 0 := by
  rw [h.rawNormal_matrix P.centroid s P hs f _ _ (P.normal_scale realized f)
    (P.outward_eq realized f _ (P.root_incident f))]
  exact smul_ne_zero (P.height_pos realized f).ne' (h.normal_ne s _)

omit avoid in
theorem pole_normal (f : F) : ∃ k : ℝ, k ≠ 0 ∧
    (h.poleImage s P).a f = k • h.normal s (P.outward f) := by
  let g := h.matrix P.centroid s
  refine ⟨‖P.rawNormal g f‖⁻¹ * P.height f, mul_ne_zero
    (inv_ne_zero (norm_ne_zero_iff.mpr (h.raw_nonzero s P realized hs f)))
    (P.height_pos realized f).ne', ?_⟩
  rw [poleImage, P.image_normal, mul_smul]
  exact congrArg (‖P.rawNormal g f‖⁻¹ • ·)
    (h.rawNormal_matrix P.centroid s P hs f _ _ (P.normal_scale realized f)
      (P.outward_eq realized f _ (P.root_incident f)))

omit hs in
theorem face_value (f : F) (i : V) (hi : P.incident f i) (w : Space d) (k : ℝ) :
    ⟪h.e,P.centered i⟫ * (k - ⟪w,(h.poleImage s P).p i⟫) =
      ⟪P.centered i,k • h.e - s⁻¹ • h.proj w - ⟪h.e,w⟫ • P.outward f⟫ := by
  rw [mul_sub, real_inner_comm ((h.poleImage s P).p i), h.point_pair s P avoid,
    inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,P.outward_eq realized f i hi,real_inner_comm h.e (P.centered i)]
  ring

theorem pull_facet (v : (h.poleImage s P).motions) :
    FacetLinear P.centered P.incident (fun f i =>
      ⟪P.centered i,h.pull s P v i⟫ + s^2 * ⟪P.outward f,h.proj (h.pull s P v i)⟫) := by
  intro f
  obtain ⟨r,hr,scale⟩ := h.pole_normal s P realized hs f
  let w := v.val.2 f
  let q := (h.poleImage s P).p
  let k := ⟪(h.poleImage s P).a f,v.val.1 (P.root f)⟫ + ⟪w,q (P.root f)⟫
  refine ⟨r⁻¹ • (k • h.e - s⁻¹ • h.proj w - ⟪h.e,w⟫ • P.outward f),fun i hi => ?_⟩
  have eq : ⟪(h.poleImage s P).a f,v.val.1 i⟫ = k - ⟪w,q i⟫ := by
    have e : ⟪(h.poleImage s P).a f,v.val.1 i - v.val.1 (P.root f)⟫ +
        ⟪w,q i - q (P.root f)⟫ = 0 := v.property.2.1 f i hi
    rw [inner_sub_right,inner_sub_right] at e
    unfold k
    linarith
  dsimp only
  rw [h.pull_equation s P avoid hs, real_inner_smul_right,
    ← h.face_value s P avoid realized f i hi w k, ← eq, scale, real_inner_smul_left]
  field_simp

theorem pull_injective : Function.Injective (h.pull s P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have zero (i : V) : v.val.1 i = 0 := by
    have eq := h.pull_inverse s P avoid hs v i
    rw [hv] at eq
    simpa [avoid i] using eq.symm
  apply Subtype.ext
  refine Prod.ext (funext zero) (funext fun f => ?_)
  let w := v.val.2 f
  let q := (h.poleImage s P).p
  let k := ⟪w,q (P.root f)⟫
  have eq : k • h.e - s⁻¹ • h.proj w - ⟪h.e,w⟫ • P.outward f = 0 := by
    apply P.centered_facet_total realized f
    intro i hi
    rw [← h.face_value s P avoid realized f i hi w k]
    have e : ⟪(h.poleImage s P).a f,v.val.1 i - v.val.1 (P.root f)⟫ +
        ⟪w,q i - q (P.root f)⟫ = 0 := v.property.2.1 f i hi
    rw [zero,zero,sub_zero,inner_zero_right,zero_add,inner_sub_right] at e
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (sub_eq_zero.mp e).symm)
  obtain ⟨r,hr,scale⟩ := h.pole_normal s P realized hs f
  have ortho : ⟪h.normal s (P.outward f),w⟫ = 0 := by
    have e : ⟪(h.poleImage s P).a f,w⟫ = 0 := v.property.2.2 f
    rw [scale,real_inner_smul_left] at e
    exact (mul_eq_zero.mp e).resolve_left hr
  have proj := congrArg (fun x => s • h.proj x) eq
  simp only [map_sub,map_smul,proj_proj,proj_e,smul_zero,zero_sub,smul_sub,smul_neg,
    smul_inv_smul₀ hs,map_zero] at proj
  have par : w = (-⟪h.e,w⟫) • h.normal s (P.outward f) := by
    rw [← h.decompose w] at ⊢
    rw [inner_add_right,orth,real_inner_smul_right,unit,zero_add,mul_one,
      normal,smul_sub,neg_smul,neg_smul,sub_neg_eq_add,smul_comm _ s]
    exact congrArg (· + ⟪h.e,w⟫ • h.e) (neg_eq_iff_eq_neg.mp (sub_eq_zero.mp proj))
  change w = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  conv_lhs => lhs; rw [par]
  rw [real_inner_smul_left,ortho,mul_zero]

theorem pole_nullity
    (rigid : ∀ u, BarField P.centered u P.edge →
      FacetLinear P.centered P.incident
        (fun f i => ⟪P.centered i,u i⟫ + s^2 * ⟪P.outward f,h.proj (u i)⟫) →
      u ∈ LinearMap.range (vertexMotion P.centered)) :
    (h.poleImage s P).nullity ≤ (d+1).choose 2 := by
  have le : LinearMap.range (h.pull s P) ≤ LinearMap.range (vertexMotion P.centered) := by
    rintro _ ⟨v,rfl⟩
    exact rigid _ (h.pull_bar s P avoid v) (h.pull_facet s P avoid realized hs v)
  rw [← rigidData_dimension, nullity,
    ← LinearMap.finrank_range_of_inj (h.pull_injective s P avoid realized hs)]
  exact (Submodule.finrank_mono le).trans (LinearMap.finrank_range_le _)

end ProjectiveRigidity.Axis

namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F] [Nonempty V]

/-- Transfer the polar stress criterion to the full vertex and unit-normal
rigidity system on the admissible orbit. -/
theorem generic_of_polar (P : Framework d V F) (realized : P.ConvexRealization)
    (nz : ∀ i, P.centered i ≠ 0)
    (C : PolarCertificate P.centered P.outward P.edge P.incident) :
    P.GenericOrbitRigidity := by
  obtain ⟨h,avoid⟩ := Axis.avoiding P.centered nz
  obtain ⟨t,ht,rigid⟩ := OrbitPencil.witness h C avoid
  let s := Real.sqrt t
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  let g := h.matrix P.centroid s
  apply P.orbit_of_cleared_witness realized g
  have den (i : V) : P.denominator g i ≠ 0 := by
    rw [show g = h.matrix P.centroid s from rfl, h.denominator_matrix]
    exact avoid i
  rw [P.cleared_nullity (h.matrix_det P.centroid s hs) den (h.raw_nonzero s P realized hs)]
  apply h.pole_nullity s P avoid realized hs
  rwa [show s^2 = t from Real.sq_sqrt ht.le]

end ProjectiveRigidity.Framework
