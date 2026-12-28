module
public import Rigidity.AffineBars
public import Rigidity.PolarKernel

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.PolarBoundary
open Matrix Module Homogeneous
open scoped RealInnerProductSpace
variable {V F : Type*} [Fintype V] (P : PolarBoundary V F)

def incident (f : F) (i : V) := ∃ j, P.face i j = f

def axis : AffineLift := (0,1)

def facetForm (n : Vec3) : Dual ℝ AffineLift where
  toFun y := n ⬝ᵥ y.1-y.2
  map_add' := by intros; simp [dotProduct_add]; ring
  map_smul' := by intros; simp [dotProduct_smul]; ring

/-- A dependence among rays on a support-one plane is already an affine
dependence. -/
theorem sum_zero_of_ray_dependence (one : P.Support) (ho : ∀ i, one.value i = 1)
    (f : F) (l : P.labels f → ℝ) (hl : ∑ i, l i • P.p i.val = 0) : ∑ i, l i = 0 := by
  have unit (i : P.labels f) : one.corner f ⬝ᵥ P.p i.val = 1 := by
    obtain ⟨j,hj⟩ := i.property
    rw [dotProduct_comm]
    simpa only [hj,ho] using one.compatible i.val j
  have h := congrArg (fun w : Vec3 => one.corner f ⬝ᵥ w) hl
  simpa [dotProduct_sum,dotProduct_smul,unit] using h

def extend {f : F} (l : P.labels f → ℝ) (i : V) : ℝ := by
  classical exact if e : P.incident f i then l ⟨i,e⟩ else 0

theorem extend_sum {W : Type*} [AddCommGroup W] [Module ℝ W]
    {f : F} (l : P.labels f → ℝ) (w : V → W) :
    (∑ i, P.extend l i • w i) = ∑ i, l i • w i.val := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (P.incident f) (fun i => P.extend l i • w i)]
  have pos (j : {j // P.incident f j}) : P.extend l j = l ⟨j,j.property⟩ := by
    simp [extend,j.property]
  have neg (j : {j // ¬P.incident f j}) : P.extend l j = 0 := by simp [extend,j.property]
  simp only [pos,neg,zero_smul,Finset.sum_const_zero,add_zero]
  congr 1
  apply congrArg (@Finset.univ (P.labels f))
  exact Subsingleton.elim _ _

def affineDependence (one : P.Support) (ho : ∀ i, one.value i = 1)
    (f : F) (l : P.labels f → ℝ) (hl : ∑ i, l i • P.p i.val = 0) :
    dependencies (K := ℝ) (fun i => lifted (P.p i)) P.incident f := by
  refine ⟨P.extend l, fun i hn => by simp [extend,hn], ?_⟩
  rw [P.extend_sum]
  apply Prod.ext
  · simpa [lifted, Prod.fst_sum] using hl
  · simpa [lifted, Prod.snd_sum] using P.sum_zero_of_ray_dependence one ho f l hl

/-- Forward direction of the rank-one identification: every limiting kernel
representative has a compatible vector of radial velocities. -/
theorem radialCompatibility (one : P.Support) (ho : ∀ i, one.value i = 1)
    (u : V → Vec3)
    (a : bars (K := ℝ) (fun i => lifted (P.p i)) P.edge)
    (ha : ∀ i, a.val i = velocityForm (P.p i) (u i))
    (ker : pencil (fun i => lifted (P.p i)) P.edge P.incident (fun f => facetForm (one.corner f))
      (rankOne axis) (classOf _ _ a) = 0) :
    ∀ f (l : P.labels f → ℝ), ∑ i, l i • P.p i.val = 0 →
      ∑ i, l i*(u i.val ⬝ᵥ P.p i.val) = 0 := by
  intro f l hl
  have nz (g : F) : facetForm (one.corner g) axis ≠ 0 := by simp [facetForm,axis]
  have eq := (rankOneKernel _ _ _ _ axis nz a).mp ker f (P.affineDependence one ho f l hl)
  change ∑ i, P.extend l i * a.val i axis = 0 at eq
  simp only [ha, velocityForm,axis,LinearMap.coe_mk,AddHom.coe_mk,dotProduct_zero,one_mul,
    zero_sub,mul_neg,Finset.sum_neg_distrib,neg_eq_zero] at eq
  exact (P.extend_sum l (fun i => u i ⬝ᵥ P.p i)).symm.trans eq

/-- If the radial velocities are given by a single translation, every
homogeneous facet dependence kills them. This includes every coned motion. -/
theorem translationInKernel (one : P.Support)
    (a : bars (K := ℝ) (fun i => lifted (P.p i)) P.edge)
    (t : Vec3) (ht : ∀ i, a.val i axis = t ⬝ᵥ P.p i) :
    pencil (fun i => lifted (P.p i)) P.edge P.incident (fun f => facetForm (one.corner f))
      (rankOne axis) (classOf _ _ a) = 0 := by
  apply (rankOneKernel _ _ _ _ axis (fun f => by simp [facetForm,axis]) a).mpr
  intro f l
  have h := congrArg (fun y : AffineLift => t ⬝ᵥ y.1) l.property.2
  simpa [ht, lifted, Prod.fst_sum, dotProduct_sum, dotProduct_smul] using h

/-- Every class in the limiting kernel has a coned velocity representative,
assuming the spectral equality case for the polar matrix. -/
theorem limitingCone (one : P.Support) (ho : ∀ i, one.value i = 1)
    (a : bars (K := ℝ) (fun i => lifted (P.p i)) P.edge)
    (ker : pencil (fun i => lifted (P.p i)) P.edge P.incident (fun f => facetForm (one.corner f))
      (rankOne axis) (classOf _ _ a) = 0)
    (spectrum : ∀ z : V → ℝ, (∑ i, (∑ j, P.stress one i j)*z i) = 0 →
      (∑ i, (∑ j, P.stress one i j*z j)*z i) = 0 →
        ∃ t : Space 3, ∀ i, z i = ⟪WithLp.toLp 2 (P.p i),t⟫) :
    ∃ t : Space 3,
      (∀ i, ⟪WithLp.toLp 2 (P.p i), WithLp.toLp 2 (spatial (a.val i)) - t⟫ = 0) ∧
      ∀ i j, P.edge i j →
        ⟪WithLp.toLp 2 (P.p i) - WithLp.toLp 2 (P.p j),
         (WithLp.toLp 2 (spatial (a.val i)) - t) - (WithLp.toLp 2 (spatial (a.val j)) - t)⟫ = 0 := by
  let u := fun i => spatial (a.val i)
  have ha (i : V) : a.val i = velocityForm (P.p i) (u i) :=
    (recoverVelocity _ _ (a.property.1 i)).symm
  have eq : (fun i => velocityForm (P.p i) (u i)) = a.val := funext fun i => (ha i).symm
  have bars' := (liftedBarIff P.p u P.edge).mp (by rw [eq]; exact a.property)
  apply P.coneRepresentative one ho _ _ _ spectrum
  · intro i j e
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using bars' i j e
  · simpa [EuclideanSpace.inner_eq_star_dotProduct] using P.radialCompatibility one ho u a ha ker

end ProjectiveRigidity.PolarBoundary
