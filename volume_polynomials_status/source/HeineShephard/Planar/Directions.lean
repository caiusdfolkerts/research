module

public import HeineShephard.Planar.MixedArea
public import HeineShephard.Planar.Probe
public import VolumePolynomials.FiniteRepresentedPolygons

/-! # Common oriented directions for polygonal realizations

An oriented direction d is tested by the supporting covector
(x₀,x₁) ↦ d₁x₀ − d₀x₁. Non-singleton exposed faces include both
orientations of a segment. A point contributes no edge.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarEdges VolumePolynomials.PolytopeGeometry
open scoped Pointwise
namespace HeineShephard.Planar

variable {n k s t : ℕ} {B : Mat n}

def faceValue (d x : Space 2) : ℝ := d 1 * x 0 - d 0 * x 1

/-- There is a common list of at most k oriented boundary directions. -/
def HasCommonDirections (K : Fin n → Body 2) (k : ℕ) : Prop :=
  ∃ E : Finset (Space 2), E.card ≤ k ∧
    ∀ i (d : Space 2), d ≠ 0 →
      (∃ p ∈ K i, ∃ q ∈ K i, p ≠ q ∧ ∀ x ∈ K i,
        faceValue d x ≤ faceValue d p ∧ faceValue d x ≤ faceValue d q) →
      ∃ f ∈ E, ∃ a : ℝ, 0 < a ∧ f = a • d

def PolygonWitness (B : Mat n) (k : ℕ) : Prop :=
  ∃ K : Fin n → Body 2, (∀ t, (∀ i, 0 ≤ t i) → quad B t = volumeFunction K t) ∧
    (∀ i, IsFiniteHull (K i : Set (Space 2))) ∧ HasCommonDirections K k

/-- Finite representations give finite hulls. Thicken once by a polytope to
apply the full-dimensional summand theorem also for points and segments. -/
theorem finiteHull_of_representation {ι : Type*} [Fintype ι] {P : PlanarBody}
    {e : ι → Point} (h : Represents P e) : IsFiniteHull (P : Set Point) := by
  obtain ⟨v, hv⟩ := h.triangleSum_eq_translate
  have hp := finiteHull_translateBody (triangleSum e) (-v) (triangleSum_finiteHull e)
  rw [hv, translateBody_translate, neg_add_cancel, translateBody_zero] at hp
  obtain ⟨Q, hQ, hQint⟩ := exists_finiteHull_with_zero_interior (E := Point)
  apply finiteHull_of_fullDimensional_sum P (boundingRectangle P + Q)
  · rw [← add_assoc]
    exact hp.add hQ
  · rw [← add_assoc]
    obtain ⟨p, hmem⟩ := (P + boundingRectangle P).nonempty
    have hsub : p +ᵥ (Q : Set Point) ⊆ (↑(P + boundingRectangle P + Q) : Set Point) := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨p, hmem, q, hq, rfl⟩
    refine ⟨p, interior_mono hsub ?_⟩
    rw [interior_vadd]
    exact ⟨0, hQint, add_zero _⟩

theorem mem_fromPlane {P : PlanarBody} {x : Space 2} :
    x ∈ fromPlane P ↔ coord x ∈ P := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro h
    exact ⟨coord x, h, coord.symm_apply_apply x⟩

def directions {m : Vec n} (L : Track m s) (U : Track m t) : Slots s t → Point :=
  Sum.elim (fun u => (1, L.r u)) (fun u => (-1, U.r u))

theorem edge_smul_direction {m : Vec n} (L : Track m s) (U : Track m t)
    (i : Fin n) (j : Slots s t) :
    ∃ b : ℝ, 0 ≤ b ∧ edgeFamily L U i j = b • directions L U j := by
  cases j with
  | inl u =>
    refine ⟨L.a u i, L.nonneg u i, ?_⟩
    ext <;> simp [edgeFamily, Track.edge, step, directions]
  | inr u =>
    refine ⟨U.a u i, U.nonneg u i, ?_⟩
    ext <;> simp [edgeFamily, Track.edge, step, directions]

theorem common_of_tracks {m : Vec n} (L : Track m s) (U : Track m t)
    {K : Tuple n} (h : ∀ i, Represents (K i) (edgeFamily L U i)) (hk : s+t+2 ≤ k) :
    HasCommonDirections (fromPlane ∘ K) k := by
  classical
  let E (j : Slots s t) := coord.symm (directions L U j)
  refine ⟨univ.image E, card_image_le.trans ?_, ?_⟩
  · simp only [card_univ, Slots, Fintype.card_sum, Fintype.card_fin]
    omega
  intro i d hd
  rintro ⟨p, hp, q, hq, hne, hface⟩
  have hface' : ∀ x ∈ K i, normal (coord d) x ≤ normal (coord d) (coord p) ∧
      normal (coord d) x ≤ normal (coord d) (coord q) := by
    intro x hx
    have hm : coord.symm x ∈ fromPlane (K i) := ⟨x, hx, rfl⟩
    have ha := hface (coord.symm x) hm
    change normal (coord d) (coord (coord.symm x)) ≤ normal (coord d) (coord p) ∧
      normal (coord d) (coord (coord.symm x)) ≤ normal (coord d) (coord q) at ha
    rwa [coord.apply_symm_apply] at ha
  have hdz : coord d ≠ 0 := fun he => hd (coord.injective (he.trans (map_zero _).symm))
  obtain ⟨u, a, ha, he⟩ := represented_direction (h i) hdz
    (mem_fromPlane.mp hp) (mem_fromPlane.mp hq) (coord.injective.ne hne) hface'
  obtain ⟨b, hb, hs⟩ := edge_smul_direction L U i u
  rw [hs] at he
  have hb' : 0 < b := hb.lt_of_ne (by
    intro hz
    rw [← hz, zero_smul] at he
    exact (smul_ne_zero ha.ne' hdz) he.symm)
  refine ⟨E u, mem_image_of_mem E (mem_univ u), a / b, div_pos ha hb', ?_⟩
  apply coord.injective
  rw [map_smul, show coord (E u) = directions L U u from coord.apply_symm_apply _]
  calc
    _ = b⁻¹ • (b • directions L U u) := (inv_smul_smul₀ hb'.ne' _).symm
    _ = _ := by rw [he, smul_smul, div_eq_mul_inv, mul_comm]

theorem Boundary.polygonWitness (P : Boundary B s t) (hk : s + t + 2 ≤ k) :
    PolygonWitness B k := by
  obtain ⟨K, hr, hK⟩ := P.realize
  exact ⟨fromPlane ∘ K, realize_fromPlane hK,
    fun i => (finiteHull_of_representation (hr i)).linear_image coord.symm.toLinearMap,
    common_of_tracks P.lo P.hi hr hk⟩

/-- The sharpened common-direction bound in Theorem 3.2. -/
theorem OrderedGram.polygon_rank (h : OrderedGram B) (hne : B ≠ 0) :
    PolygonWitness B (R B.rank) := by
  obtain ⟨_, _, _, ⟨P⟩⟩ := h.boundary
  obtain ⟨_, _, hk, ⟨Q⟩⟩ := P.compress hne
  exact Q.polygonWitness hk

/-- Includes the zero matrix. -/
theorem OrderedGram.polygon (h : OrderedGram B) (hn : 0 < n) : PolygonWitness B (R n) := by
  obtain ⟨_, _, hs, ⟨P⟩⟩ := h.boundary
  exact P.polygonWitness (by rw [← N_add_two hn]; omega)

theorem four_body_bound {B : Mat 4} (hb : B.IsSymm) (h : IsMixedArea B) :
    PolygonWitness B 15 :=
  ((ordered_gram_criterion (by decide) hb).mp h).polygon (by decide)

end HeineShephard.Planar
