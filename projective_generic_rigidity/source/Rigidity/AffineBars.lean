module
public import Rigidity.Pencil
public import Rigidity.Polarization
public import Mathlib.LinearAlgebra.Pi

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Homogeneous
open Matrix Module
abbrev AffineLift := Vec3 × ℝ
def lifted (p : Vec3) : AffineLift := (p,1)

/-- The homogeneous covector (u,−p·u) lifted from an ordinary vertex velocity. -/
def velocityForm (p u : Vec3) : Dual ℝ AffineLift where
  toFun y := u ⬝ᵥ y.1 - y.2 * (u ⬝ᵥ p)
  map_add' := by intro a b; simp [dotProduct_add, add_mul]; ring
  map_smul' := by intro t a; simp [dotProduct_smul]; ring

theorem liftedBarIff {V : Type*} (p u : V → Vec3) (edge : V → V → Prop) :
    (fun i => velocityForm (p i) (u i)) ∈ bars (fun i => lifted (p i)) edge ↔
    ∀ i j, edge i j → (u i-u j) ⬝ᵥ (p i-p j) = 0 := by
  change ((∀ i, _ = 0) ∧ _) ↔ _
  simp only [velocityForm,LinearMap.coe_mk,AddHom.coe_mk,lifted,one_mul,
    sub_self,sub_dotProduct,dotProduct_sub]
  constructor
  · rintro ⟨_, h⟩ i j e
    linarith [h i j e]
  · intro h
    refine ⟨fun _ => True.intro, ?_⟩
    intro i j e
    linarith [h i j e]

/-- The coefficients of the spatial restriction of a homogeneous covector. -/
def spatial (a : Dual ℝ AffineLift) : Vec3 := fun k => a ((fun j => if k = j then 1 else 0),0)

theorem recoverVelocity (p : Vec3) (a : Dual ℝ AffineLift) (hp : a (lifted p) = 0) :
    velocityForm p (spatial a) = a := by
  let l := a.comp (LinearMap.inl ℝ Vec3 ℝ)
  have lx (x : Vec3) : a (x,0) = spatial a ⬝ᵥ x := by
    simpa [l,spatial,dotProduct,mul_comm] using l.pi_apply_eq_sum_univ x
  have split (x : Vec3) (t : ℝ) : a (x,t) = a (x,0) + t * a (0,1) := by
    have eq : (x,t) = (x,0) + t • ((0,1) : AffineLift) := by simp
    conv_lhs => rw [eq, map_add, map_smul]
    rfl
  change a (p,1) = 0 at hp
  rw [split,lx,one_mul] at hp
  apply LinearMap.ext
  rintro ⟨x,t⟩
  change spatial a ⬝ᵥ x - t*(spatial a ⬝ᵥ p) = a (x,t)
  rw [split,lx]
  linear_combination -t * hp

end ProjectiveRigidity.Homogeneous
