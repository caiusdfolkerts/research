module
public import Rigidity.Main
public import Rigidity.HomogeneousOpen

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open Matrix MvPolynomial Set
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

theorem scale_admissible {g : HomMatrix d} (hg : P.Admissible g)
    {t : ℝ} (ht : 0 < t) : P.Admissible (t • g) := by
  constructor
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht.ne') hg.1
  intro i
  rw [denominator,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  exact mul_pos ht (hg.2 i)

/-- The positive representative of a projective transformation may be
rescaled freely, including in the normalization of all facet normals. -/
theorem image_scale {g : HomMatrix d} (hg : P.Admissible g) {t : ℝ} (ht : 0 < t) :
    P.projectiveImage (t • g) = P.projectiveImage g := by
  have inv : (t • g)⁻¹ = t⁻¹ • g⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.1),
      inv_smul_smul₀ ht.ne']
  have raw (f : F) : P.rawNormal (t • g) f = t⁻¹ • P.rawNormal g f := by
    rw [rawNormal,inv,transpose_smul,smul_mulVec]
    rfl
  have normal (f : F) : (P.projectiveImage (t • g)).a f = (P.projectiveImage g).a f := by
    rw [image_normal,raw,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
      _root_.mul_inv_rev,_root_.inv_inv,smul_smul,mul_assoc,mul_inv_cancel₀ ht.ne',mul_one,image_normal]
  have pt (i : V) : (P.projectiveImage (t • g)).p i = (P.projectiveImage g).p i := by
    ext k
    simp only [projectiveImage,denominator,smul_mulVec,WithLp.ofLp_toLp,
      Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ht.ne']
  change {P with p := (P.projectiveImage (t • g)).p, a := (P.projectiveImage (t • g)).a} = _
  rw [funext pt,funext normal]
  rfl

variable [Fintype V] [Fintype F]

omit [Fintype F] in
/-- Every neighborhood of every admissible representative meets any
nonempty principal open of matrix space inside the admissible region. -/
theorem nonvanishing_near (p : MvPolynomial (Parameters d) ℝ) (hp : p ≠ 0)
    (g : HomMatrix d) (hg : P.Admissible g) (U : Set (HomMatrix d)) (hU : IsOpen U) (hu : g ∈ U) :
    ∃ k ∈ U, P.Admissible k ∧ eval (entries k) p ≠ 0 := by
  have hw : ∃ w, eval w p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext (by simpa using h))
  obtain ⟨w,hw⟩ := hw
  let mat (v : Parameters d → ℝ) : HomMatrix d := fun i j => v (i,j)
  have hc : Continuous mat := continuous_pi fun i => continuous_pi fun j => continuous_apply (i,j)
  obtain ⟨x,hx,hpx⟩ := admissibleWitness p (entries g) w hw (mat ⁻¹' (U ∩ {k | P.Admissible k}))
    ((hU.inter P.admissibleOpen).preimage hc) ⟨hu,hg⟩
  exact ⟨mat x,hx.1,hx.2,hpx⟩

/-- A homogeneous exceptional polynomial on matrix representatives.
Its nonvanishing is independent of every nonzero scalar factor. -/
theorem projective_open (hd : 3 ≤ d) (h : P.ConvexRealization) :
    ∃ (n : ℕ) (q : MvPolynomial (Parameters d) ℝ), q.IsHomogeneous n ∧ q ≠ 0 ∧
      (∀ (g : HomMatrix d) (t : ℝ), t ≠ 0 →
        (eval (entries (t • g)) q ≠ 0 ↔ eval (entries g) q ≠ 0)) ∧
      (∀ g, P.Admissible g → eval (entries g) q ≠ 0 →
        (P.projectiveImage g).nullity = (d+1).choose 2) ∧
      ∀ g, P.Admissible g → ∀ U : Set (HomMatrix d), IsOpen U → g ∈ U →
        ∃ k ∈ U, P.Admissible k ∧ eval (entries k) q ≠ 0 := by
  obtain ⟨p,hp,rigid⟩ := P.generic_orbit hd h
  obtain ⟨n,q,hq,hn,scale,choose⟩ := homogeneous_open p hp
  refine ⟨n,q,hq,hn,?_,?_,P.nonvanishing_near q hn⟩
  · intro g t ht
    change eval (fun i => t * entries g i) q ≠ 0 ↔ _
    rw [scale]
    simp only [ne_eq,mul_eq_zero,pow_ne_zero n ht,or_false]
  · intro g hg he
    obtain ⟨t,ht,good⟩ := choose (entries g) he
    rw [← P.image_scale hg ht]
    exact rigid _ (P.scale_admissible hg ht) good

end ProjectiveRigidity.Framework
