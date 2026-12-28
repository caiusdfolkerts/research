module
public import Rigidity.ImageConvex
public import Rigidity.EuclideanMotions
public import Rigidity.Scaling
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Framework
open Matrix MvPolynomial
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

abbrev Parameters (d : ℕ) := Fin (d+1) × Fin (d+1)
abbrev entries (g : HomMatrix d) : Parameters d → ℝ := fun ij => g ij.1 ij.2

def variableMatrix (d : ℕ) :
    Matrix (Fin (d+1)) (Fin (d+1)) (MvPolynomial (Parameters d) ℝ) :=
  Matrix.of fun i j => X (i,j)

theorem eval_matrix (g : HomMatrix d) :
    (variableMatrix d).map (eval (entries g)) = g := by
  ext i j
  simp [entries, variableMatrix]

theorem eval_adjugate (g : HomMatrix d) :
    (variableMatrix d).adjugate.map (eval (entries g)) = g.adjugate := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, eval_matrix]

def rawNormal (g : HomMatrix d) (f : F) : Space d :=
  spatialPart (g⁻¹.transpose *ᵥ P.supportForm (P.a f) (P.root f))

theorem image_normal (g : HomMatrix d) (f : F) :
    (P.projectiveImage g).a f = ‖P.rawNormal g f‖⁻¹ • P.rawNormal g f := rfl

theorem adjugate_normal {g : HomMatrix d} (hd : g.det ≠ 0) (f : F) :
    spatialPart (g.adjugate.transpose *ᵥ P.supportForm (P.a f) (P.root f)) =
      (g.det * ‖P.rawNormal g f‖) • (P.projectiveImage g).a f := by
  have eq : g.adjugate = g.det • g⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_inv_smul₀ hd]
  rw [eq, transpose_smul, smul_mulVec, P.image_normal, mul_smul]
  have cancel (x : Space d) : ‖x‖ • ‖x‖⁻¹ • x = x := by
    by_cases h : x = 0
    · simp [h]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x
  rw [cancel]
  rfl

variable [Fintype V]

/-- A common denominator for all transformed points and the adjugate for
all supporting forms keep the rigidity matrix polynomial in the entries. -/
def polynomialImage : Coordinates d V F → MvPolynomial (Parameters d) ℝ := by
  classical
  let v (i : V) := variableMatrix d *ᵥ (C ∘ P.homogeneous i)
  let a (f : F) := (variableMatrix d).adjugate.transpose *ᵥ
    (C ∘ P.supportForm (P.a f) (P.root f))
  exact fun ij => match ij with
    | (.inl i,k) => (∏ j ∈ Finset.univ.erase i, v j (Fin.last d)) * v i k.castSucc
    | (.inr f,k) => a f k.castSucc

def clearedImage (g : HomMatrix d) : Framework d V F :=
  P.atCoordinates (eval (entries g) ∘ P.polynomialImage)

theorem cleared_eq {g : HomMatrix d} (hd : g.det ≠ 0)
    (hs : ∀ i, P.denominator g i ≠ 0) :
    P.clearedImage g = (P.projectiveImage g).rescale (∏ i, P.denominator g i)
      (fun f => g.det * ‖P.rawNormal g f‖) := by
  classical
  have pt (i : V) : (P.clearedImage g).p i =
      (∏ j, P.denominator g j) • (P.projectiveImage g).p i := by
    ext k
    have comp (j : V) : eval (entries g) ∘ (C ∘ P.homogeneous j) = P.homogeneous j := by
      ext; simp
    simp only [clearedImage, atCoordinates, Function.comp_apply, polynomialImage,
      WithLp.ofLp_toLp, map_mul, map_prod, RingHom.map_mulVec, eval_matrix, comp,
      PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    have hi := hs i
    unfold denominator at hi
    simp [projectiveImage, denominator, mul_div_cancel₀ _ hi]
  have normal (f : F) : (P.clearedImage g).a f =
      (g.det * ‖P.rawNormal g f‖) • (P.projectiveImage g).a f := by
    rw [← P.adjugate_normal hd]
    have comp (v : Fin (d+1) → ℝ) : eval (entries g) ∘ (C ∘ v) = v := by ext; simp
    ext k
    simp only [clearedImage, atCoordinates, Function.comp_apply, polynomialImage,
      WithLp.ofLp_toLp, RingHom.map_mulVec, Matrix.transpose_map, eval_adjugate, comp,
      spatialPart]
  change {P with p := (P.clearedImage g).p, a := (P.clearedImage g).a} = _
  rw [funext pt, funext normal]
  rfl

variable [Fintype F]

theorem cleared_nullity {g : HomMatrix d} (hd : g.det ≠ 0)
    (hs : ∀ i, P.denominator g i ≠ 0) (hn : ∀ f, P.rawNormal g f ≠ 0) :
    (P.clearedImage g).nullity = (P.projectiveImage g).nullity := by
  rw [P.cleared_eq hd hs]
  exact rescale_nullity _ (Finset.prod_ne_zero_iff.mpr fun i _ => hs i)
    (fun f => mul_ne_zero hd (norm_ne_zero_iff.mpr (hn f)))

theorem cleared_admissible (h : P.ConvexRealization) {g : HomMatrix d} (hg : P.Admissible g) :
    (P.clearedImage g).nullity = (P.projectiveImage g).nullity := by
  apply P.cleared_nullity hg.1 (fun i => (hg.2 i).ne')
  intro f hz
  have unit := ((P.image_convex h hg).2.2.2.2.2.1 f).1
  simp [P.image_normal, hz] at unit

/-- A single algebraic witness, possibly outside the admissible region,
suffices for generic rigidity on the convex orbit. -/
theorem orbit_of_cleared_witness (h : P.ConvexRealization) (g₀ : HomMatrix d)
    (witness : (P.clearedImage g₀).nullity ≤ (d+1).choose 2) :
    P.GenericOrbitRigidity := by
  obtain ⟨p,hp,cert⟩ := P.nullityMinor (eval (entries g₀) ∘ P.polynomialImage)
  let q := bind₁ P.polynomialImage p
  have eq (g : HomMatrix d) : eval (entries g) q =
      eval (eval (entries g) ∘ P.polynomialImage) p := by
    exact aeval_bind₁ (entries g) P.polynomialImage p
  refine ⟨q, ?_, ?_⟩
  · intro hz
    apply hp
    rw [← eq, hz, map_zero]
  · intro g hg hq
    have le : (P.clearedImage g).nullity ≤ (P.clearedImage g₀).nullity :=
      cert _ ((eq g) ▸ hq)
    rw [P.cleared_admissible h hg] at le
    exact le_antisymm (le.trans witness) (nullity_lower _ (P.image_convex h hg))

theorem orbit_iff_witness (h : P.ConvexRealization) :
    P.GenericOrbitRigidity ↔ ∃ g, P.Admissible g ∧
      (P.projectiveImage g).nullity ≤ (d+1).choose 2 := by
  constructor
  · intro ho
    obtain ⟨g,_,hg,he⟩ := P.orbitRigidNearIdentity ho Set.univ isOpen_univ (Set.mem_univ _)
    exact ⟨g,hg,he.le⟩
  · rintro ⟨g,hg,he⟩
    exact P.orbit_of_cleared_witness h g ((P.cleared_admissible h hg).le.trans he)

end ProjectiveRigidity.Framework
