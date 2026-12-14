module
public import Rigidity.FaceLabels
public import Rigidity.StressSignature
public import Rigidity.ReindexCertificate
public import Rigidity.WitnessTransport

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

theorem Signature.radical (hs : Signature S) (x : Link S → ℝ)
    (hz : balanced (M mass) x) (eq : energy (M mass) x = 0) :
    ∃ t : Space d, ∀ i, x i = ⟪site i,t⟫ := by
  obtain ⟨t,ht⟩ := (hs (scale x) ((M_balance x).mp hz)).2 ((M_energy x).symm.trans eq)
  refine ⟨t,fun i => ?_⟩
  apply mul_left_cancel₀ (height_pos i).ne'
  rw [height_pair]
  exact ht i

theorem site_star (i : Link P.origin) (x : Space d)
    (vanish : ∀ j, i = j ∨ Adj i j → ⟪x,site j⟫ = 0) : x = 0 := by
  have zero (j : Link P.origin) (h : i = j ∨ Adj i j) : ⟪b j,x⟫ = 0 := by
    rw [← height_pair,real_inner_comm x,vanish j h,mul_zero]
  exact link_star_total i (by simp) (zero i (.inl rfl)) (fun U => zero _ (.inr ⟨U,rfl⟩))

end ProjectiveRigidity.Polytope

namespace ProjectiveRigidity.Framework
open Module Set Polytope
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V F : Type*} [Fintype V] (P : Framework d V F)

variable (hd : 3 ≤ d) (h : P.ConvexRealization)

def base (hd : 3 ≤ d) (h : P.ConvexRealization) :=
  P.polarBase (lt_of_lt_of_le (by decide : 0 < 3) hd) h

/-- All the geometric identities are independent of the signature argument. -/
def certificate_of_signature (sig : Signature (P.base hd h).origin) :
    PolarCertificate P.centered P.outward P.edge P.incident := by
  let Q := P.base hd h
  let inc (f : F) (i : Link Q.origin) := P.incident f (Q.vertexEquiv.symm i)
  have dim3 : 3 ≤ dim Q.origin := by rw [dim_origin]; exact hd
  have top (T : Q.Face) (hz : dim T = 0) :
      ∃ f : F, point T - point Q.origin = P.outward f ∧
        ∀ i : Link Q.origin, i.val ≤ T → inc f i := by
    obtain ⟨f,eq,labels⟩ := P.base_facet _ h T hz
    refine ⟨f,by rw [point_origin,sub_zero]; exact eq,?_⟩
    intro i hi
    change Q.vertexEquiv.symm i ∈ P.facetLabels f
    rw [← labels,← vertex_le,Q.vertexEquiv.apply_symm_apply]
    exact hi
  have plane (f : F) (i : Link Q.origin) (hi : inc f i) : ⟪site i,P.outward f⟫ = 1 := by
    obtain ⟨k,rfl⟩ := Q.vertexEquiv.surjective i
    simp only [inc,Equiv.symm_apply_apply] at hi
    rw [site_vertex]
    exact P.outward_eq h f k hi
  let C : PolarCertificate (site (S := Q.origin)) P.outward Adj inc := {
    M := M mass
    symm := M_symm mass
    support := M_support mass
    equilibrium := M_mass_equilibrium
    nonpositive := fun z hz => by
      rw [M_energy]
      exact (sig _ ((M_balance z).mp hz)).1
    radical := sig.radical
    star_span := site_star
    plane := plane
    radial := fun u hu lin => by
      apply radial_work dim3 u hu
      intro T hz
      obtain ⟨f,_,hi⟩ := top T hz
      obtain ⟨y,hy⟩ := lin f
      exact ⟨y,fun i le => hy i (hi i le)⟩
    angular := fun u hu q β lin => by
      apply angular_work u hu (fun i => by simp) q β
      intro T hz
      obtain ⟨f,eq,hi⟩ := top T hz
      obtain ⟨y,hy⟩ := lin f
      rw [eq]
      exact ⟨y,fun i le => hy i (hi i le)⟩
  }
  exact C.reindex Q.vertexEquiv P.centered P.edge P.incident
    (fun i => site_vertex i) (P.base_edge _ h) (fun f i => by simp [inc])

theorem generic_of_signature [Fintype F] (sig : Signature (P.base hd h).origin) :
    P.GenericOrbitRigidity := by
  have := P.has_vertices h
  exact P.generic_of_polar h (P.base hd h).vertex_ne_zero (P.certificate_of_signature hd h sig)

end ProjectiveRigidity.Framework
