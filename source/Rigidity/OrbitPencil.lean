module
public import Rigidity.PolarCriterion
public import Rigidity.RelativePerturbation

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Filter Module
open scoped RealInnerProductSpace Topology
variable {d : ℕ} {V F : Type*}

def vertexMotion (p : V → Space d) : RigidData d →ₗ[ℝ] V → Space d where
  toFun z i := z.1 + rotation z.2 (p i)
  map_add' := by intros; funext; simp [add_add_add_comm]
  map_smul' := by intros; funext; simp [smul_add]

namespace OrbitPencil
variable (p : V → Space d) (a : F → Space d) (edge : V → V → Prop)
    (inc : F → V → Prop) (h : Axis d)

abbrev Rows (V F : Type*) := (V → V → ℝ) × (F → V → ℝ)

def allowed : Submodule ℝ (Rows V F) where
  carrier := {r | (∀ i j, edge i j → r.1 i j = 0) ∧ FacetLinear p inc r.2}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ => ⟨0,fun _ _ => by simp⟩⟩
  add_mem' := by
    rintro u v ⟨hu,fu⟩ ⟨hv,fv⟩
    refine ⟨fun i j e => by simp [hu i j e,hv i j e], ?_⟩
    intro f
    obtain ⟨x,hx⟩ := fu f
    obtain ⟨y,hy⟩ := fv f
    exact ⟨x+y,fun i e => by simp [inner_add_right,hx i e,hy i e]⟩
  smul_mem' := by
    rintro t u ⟨hu,fu⟩
    refine ⟨fun i j e => by simp [hu i j e], ?_⟩
    intro f
    obtain ⟨x,hx⟩ := fu f
    exact ⟨t • x,fun i e => by simp [real_inner_smul_right,hx i e]⟩

def limitRows (F : Type*) : (V → Space d) →ₗ[ℝ] Rows V F where
  toFun u := (fun i j => ⟪p i-p j,u i-u j⟫,fun _ i => ⟪p i,u i⟫)
  map_add' := by intros; ext <;> simp [add_sub_add_comm, inner_add_right]
  map_smul' := by intros; ext <;> simp [← smul_sub,real_inner_smul_right]

def variation (V : Type*) : (V → Space d) →ₗ[ℝ] Rows V F where
  toFun u := (0, fun f i => ⟪a f,h.proj (u i)⟫)
  map_add' := by intros; ext <;> simp [inner_add_right]
  map_smul' := by intros; ext <;> simp [real_inner_smul_right]

variable {p a edge inc} [Fintype V] (C : PolarCertificate p a edge inc)
include C

theorem trivial (z : RigidData d) :
    limitRows p F (vertexMotion p z) ∈ allowed p edge inc ∧
    variation a h V (vertexMotion p z) ∈ allowed p edge inc := by
  have skew (x : Space d) : ⟪x,rotation z.2 x⟫ = 0 := by
    have eq := rotation_skew z.2 x x
    rw [real_inner_comm] at eq
    linarith
  refine ⟨⟨?_,?_⟩, ⟨fun _ _ _ => rfl, ?_⟩⟩
  · intro i j _
    change ⟪p i - p j,z.1 + rotation z.2 (p i) - (z.1 + rotation z.2 (p j))⟫ = 0
    rw [add_sub_add_left_eq_sub, ← map_sub, skew]
  · intro f
    refine ⟨z.1,fun i _ => ?_⟩
    change ⟪p i,z.1 + rotation z.2 (p i)⟫ = _
    rw [inner_add_right, skew, add_zero]
  · intro f
    refine ⟨⟪a f,h.proj z.1⟫ • a f - rotation z.2 (h.proj (a f)),fun i e => ?_⟩
    change ⟪a f,h.proj (z.1 + rotation z.2 (p i))⟫ = _
    rw [map_add, inner_add_right, inner_sub_right, real_inner_smul_right, C.plane _ _ e,
      mul_one, ← h.symmetric (a f) (rotation z.2 _), real_inner_comm (rotation z.2 _),
      rotation_skew, sub_eq_add_neg]

theorem transverse (avoid : ∀ i, ⟪h.e,p i⟫ ≠ 0) [Nonempty V] (u v : V → Space d)
    (hu : limitRows p F u ∈ allowed p edge inc)
    (hv : variation a h V u - limitRows p F v ∈ allowed p edge inc) :
    u ∈ LinearMap.range (vertexMotion p) := by
  obtain ⟨t,cone⟩ := C.removeTranslation u hu.1 hu.2
  let w (i : V) := u i - t
  have zero : ∑ i, ⟪stressAction C.M w i,h.proj (w i)⟫ = 0 := by
    apply C.angular w cone _ (fun i => ⟪p i,v i⟫)
    intro f
    obtain ⟨y,hy⟩ := hv.2 f
    refine ⟨y - ⟪a f,h.proj t⟫ • a f, fun i e => ?_⟩
    have eq : ⟪a f,h.proj (u i)⟫ - ⟪p i,v i⟫ = ⟪p i,y⟫ := hy i e
    dsimp only [w]
    rw [map_sub,inner_sub_right, inner_sub_right, real_inner_smul_right, C.plane _ _ e]
    linarith
  obtain ⟨c,hc⟩ := C.cone_rotation w cone (C.cone_stress_zero w cone h avoid zero)
  refine ⟨(t,c),funext fun i => ?_⟩
  change t + rotation c (p i) = u i
  rw [← hc]
  exact add_sub_cancel _ _

/-- Injectivity of the perturbed equations modulo Euclidean motions. -/
theorem witness [Fintype F] [Nonempty V] (avoid : ∀ i, ⟪h.e,p i⟫ ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ u, BarField p u edge →
      FacetLinear p inc (fun f i => ⟪p i,u i⟫ + t * ⟪a f,h.proj (u i)⟫) →
      u ∈ LinearMap.range (vertexMotion p) := by
  have ev := relativePerturbation (limitRows p F) (variation a h V)
    (LinearMap.range (vertexMotion p)) (allowed p edge inc)
    (by rintro _ ⟨z,rfl⟩; exact trivial h C z) (transverse h C avoid)
  obtain ⟨t,ht,good⟩ := (eventually_mem_nhdsWithin.and (ev.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).exists
  refine ⟨t,ht, fun u bar linear => good (ne_of_gt ht) u ?_⟩
  refine ⟨?_,linear⟩
  intro i j e
  change ⟪p i-p j,u i-u j⟫ + t * 0 = 0
  rw [bar i j e, mul_zero, add_zero]

end OrbitPencil
end ProjectiveRigidity
