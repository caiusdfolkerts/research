module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

@[expose] public section

/-!
# Outer approximation by a bounded lattice

Floor and ceiling in each coordinate place a point of the body in the convex
hull of lattice corners, including when some of the coordinates lie on the
boundary of the box. Taking the hull of all such nearby grid points gives the
simultaneous outer approximation.
-/

open Set
open scoped Pointwise BigOperators

namespace Diagonal.Geometry

/-- Executable rational grid, including all boundary vertices. -/
def rationalGridPoints (d m : ℕ) : Finset (Fin d → ℚ) :=
  Finset.univ.image (fun a : Fin d → Fin (2*m+1) => fun i => (a i : ℚ) / m)

/-- The finite list of admissible choices of a vertex set for one lattice polytope. -/
def rationalVertexChoices (d m : ℕ) : Finset (Finset (Fin d → ℚ)) :=
  (rationalGridPoints d m).powerset.erase ∅

theorem mem_rationalVertexChoices {d m : ℕ} (V : Finset (Fin d → ℚ)) :
    V ∈ rationalVertexChoices d m ↔ V.Nonempty ∧ V ⊆ rationalGridPoints d m := by
  simp [rationalVertexChoices, Finset.nonempty_iff_ne_empty]

noncomputable section

/-- All lattice vertices in the closed box `[0,2]^d` at mesh `1/m`. -/
def gridPoints (d m : ℕ) : Finset (Fin d → ℝ) := by
  classical
  exact Finset.univ.image (fun a : Fin d → Fin (2*m+1) => fun i => (a i : ℝ) / m)

/-- Real space and the rational enumeration have exactly the same grid vertices. -/
theorem mem_gridPoints_iff {d m : ℕ} (x : Fin d → ℝ) :
    x ∈ gridPoints d m ↔ ∃ q ∈ rationalGridPoints d m, (fun i => (q i : ℝ)) = x := by
  classical
  constructor
  · intro hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨fun i => (a i : ℚ) / m, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ?_⟩
    funext i
    simp
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
    funext i
    simp

/-- Every nonempty vertex set used by the outer rounding is the real image
of a nonempty member of the executable rational enumeration. -/
theorem exists_rational_vertex_choice {d m : ℕ} {V : Finset (Fin d → ℝ)}
    (hne : V.Nonempty) (hV : V ⊆ gridPoints d m) :
    ∃ U ∈ rationalVertexChoices d m, U.image (fun q i => (q i : ℝ)) = V := by
  classical
  let U := (rationalGridPoints d m).filter (fun q => (fun i => (q i : ℝ)) ∈ V)
  have heq : U.image (fun q i => (q i : ℝ)) = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hq).2
    · intro hx
      obtain ⟨q, hq, hqx⟩ := (mem_gridPoints_iff x).mp (hV hx)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqx ▸ hx⟩, hqx⟩
  have hU : U.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨q, hq, _⟩ := Finset.mem_image.mp (heq ▸ hx)
    exact ⟨q, hq⟩
  exact ⟨U, (mem_rationalVertexChoices U).mpr ⟨hU, Finset.filter_subset _ _⟩, heq⟩

/-- The closed box of sup-norm radius `1/m`. -/
def gridErrorBox (d m : ℕ) : Set (Fin d → ℝ) :=
  Icc (fun _ => -1 / (m : ℝ)) (fun _ => 1 / (m : ℝ))

private theorem exists_coordinate_bracket {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Icc 0 2) :
    ∃ a b : Fin (2*m+1),
        (a : ℝ) / m ≤ x ∧ x ≤ (b : ℝ) / m ∧
        x - 1 / m ≤ (a : ℝ) / m ∧ (b : ℝ) / m ≤ x + 1 / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hnon : 0 ≤ x * m := mul_nonneg hx.1 hp.le
  have hbound : x * m ≤ (↑(2*m) : ℝ) := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hx.2 hp.le)
  have hlo : ⌊x * m⌋₊ ≤ 2*m := Nat.floor_le_of_le hbound
  have hhi : ⌈x * m⌉₊ ≤ 2*m := Nat.ceil_le.mpr hbound
  refine ⟨⟨_, Nat.lt_succ_of_le hlo⟩, ⟨_, Nat.lt_succ_of_le hhi⟩, ?_⟩
  change (⌊x * m⌋₊ : ℝ) / m ≤ x ∧ x ≤ (⌈x * m⌉₊ : ℝ) / m ∧
    x - 1 / m ≤ (⌊x * m⌋₊ : ℝ) / m ∧ (⌈x * m⌉₊ : ℝ) / m ≤ x + 1 / m
  have hf := Nat.floor_le hnon
  have hc := Nat.le_ceil (x * m)
  have hcf : (⌈x * m⌉₊ : ℝ) ≤ (⌊x * m⌋₊ : ℝ) + 1 := by
    exact_mod_cast Nat.ceil_le_floor_add_one (x * m)
  constructor
  · exact (div_le_iff₀ hp).mpr hf
  constructor
  · exact (le_div_iff₀ hp).mpr hc
  constructor
  · apply (le_div_iff₀ hp).mpr
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [Nat.lt_floor_add_one (x * m)]
  · apply (div_le_iff₀ hp).mpr
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith

private theorem exists_grid_corners {d m : ℕ} (hm : 0 < m) {x : Fin d → ℝ}
    (hx : x ∈ Icc 0 2) :
    ∃ S : Set (Fin d → ℝ), x ∈ convexHull ℝ S ∧
      ∀ y ∈ S, y ∈ gridPoints d m ∧ y - x ∈ gridErrorBox d m := by
  classical
  choose a b hlo hhi hfarlo hfarhi using fun i : Fin d =>
    exists_coordinate_bracket hm (x := x i) ⟨hx.1 i, hx.2 i⟩
  let corners (i : Fin d) : Set ℝ := {(a i : ℝ) / m, (b i : ℝ) / m}
  refine ⟨Set.univ.pi corners, mem_convexHull_pi ?_, ?_⟩
  · intro i _
    change x i ∈ convexHull ℝ {(a i : ℝ) / m, (b i : ℝ) / m}
    rw [convexHull_pair, segment_eq_Icc ((hlo i).trans (hhi i))]
    exact ⟨hlo i, hhi i⟩
  · intro y hy
    have hc (i : Fin d) : y i = (a i : ℝ) / m ∨ y i = (b i : ℝ) / m := by
      exact hy i (Set.mem_univ _)
    have hgrid : y ∈ gridPoints d m := by
      let g : Fin d → Fin (2*m+1) := fun i => if y i = (a i : ℝ) / m then a i else b i
      apply Finset.mem_image.mpr
      refine ⟨g, Finset.mem_univ _, ?_⟩
      funext i
      dsimp [g]
      split_ifs with he
      · exact he.symm
      · exact ((hc i).resolve_left he).symm
    refine ⟨hgrid, ?_, ?_⟩
    · intro i
      change -1 / (m : ℝ) ≤ y i - x i
      rw [neg_div]
      rcases hc i with he | he <;> rw [he] <;> linarith [hfarlo i, hhi i, hfarhi i,
        (show 0 ≤ (1 : ℝ) / m by positivity)]
    · intro i
      change y i - x i ≤ 1 / (m : ℝ)
      rcases hc i with he | he <;> rw [he] <;> linarith [hfarlo i, hlo i, hfarhi i]

/-- Every convex body in the box has an outer finite grid hull, within one
mesh in every coordinate. -/
theorem exists_outer_grid_hull {d m : ℕ} (hm : 0 < m) (K : ConvexBody (Fin d → ℝ))
    (hK : (K : Set (Fin d → ℝ)) ⊆ Icc 0 2) :
    ∃ V : Finset (Fin d → ℝ), V.Nonempty ∧ V ⊆ gridPoints d m ∧
      (K : Set (Fin d → ℝ)) ⊆ convexHull ℝ (V : Set (Fin d → ℝ)) ∧
      convexHull ℝ (V : Set (Fin d → ℝ)) ⊆ (K : Set (Fin d → ℝ)) + gridErrorBox d m := by
  classical
  let V := (gridPoints d m).filter (fun y => ∃ x ∈ K, y - x ∈ gridErrorBox d m)
  have hinner : (K : Set (Fin d → ℝ)) ⊆ convexHull ℝ (V : Set (Fin d → ℝ)) := by
    intro x hx
    obtain ⟨S, hxS, hS⟩ := exists_grid_corners hm (hK hx)
    apply convexHull_mono ?_ hxS
    intro y hy
    exact Finset.mem_filter.mpr ⟨(hS y hy).1, x, hx, (hS y hy).2⟩
  refine ⟨V, Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp (K.nonempty.mono hinner)),
    Finset.filter_subset _ _, hinner, ?_⟩
  apply convexHull_min _ (K.convex.add (convex_Icc _ _))
  intro y hy
  obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp (show y ∈ V from hy)).2
  exact ⟨x, hx, y-x, he, add_sub_cancel _ _⟩

/-- A bundled polytope version of the same sandwich. -/
theorem exists_outer_grid_body {d m : ℕ} (hm : 0 < m) (K : ConvexBody (Fin d → ℝ))
    (hK : (K : Set (Fin d → ℝ)) ⊆ Icc 0 2) :
    ∃ (V : Finset (Fin d → ℝ)) (P : ConvexBody (Fin d → ℝ)), V.Nonempty ∧
      V ⊆ gridPoints d m ∧ (P : Set (Fin d → ℝ)) = convexHull ℝ (V : Set (Fin d → ℝ)) ∧
      K ≤ P ∧ (P : Set (Fin d → ℝ)) ⊆ (K : Set (Fin d → ℝ)) + gridErrorBox d m := by
  obtain ⟨V, hV, hgrid, hinner, houter⟩ := exists_outer_grid_hull hm K hK
  let P : ConvexBody (Fin d → ℝ) :=
    ⟨convexHull ℝ (V : Set (Fin d → ℝ)), convex_convexHull _ _,
      V.finite_toSet.isCompact_convexHull ℝ, (Finset.coe_nonempty.mpr hV).convexHull⟩
  exact ⟨V, P, hV, hgrid, rfl, hinner, houter⟩

/-- A common inner cube absorbs the sum of all rounding errors.  The translation
is determined by the center of the inner cube; the sharp dilation bound here
retains the mesh, dimension, and number of summands explicitly. -/
theorem outer_sum_dilation {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (L P : Fin n → Set (Fin d → ℝ)) (hconv : Convex ℝ (∑ i, L i))
    (hcube : ∃ a : Fin d → ℝ, ∀ x ∈ Icc (0 : Fin d → ℝ) (fun _ => (d : ℝ)⁻¹),
        a + x ∈ ∑ i, L i)
    (hP : ∀ i, P i ⊆ L i + gridErrorBox d m) :
    ∃ t : Fin d → ℝ, ∀ x ∈ ∑ i, P i,
      x - t ∈ (1 + 2 * (d : ℝ) * n / m) • (∑ i, L i) := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨a, ha⟩ := hcube
  let r := 2 * (d : ℝ) * n / m
  let b := (2 * (d : ℝ))⁻¹
  let c : Fin d → ℝ := a + fun _ => b
  have hr : 0 < r := by dsimp [r]; positivity
  have hrb : b * r = (n : ℝ) / m := by
    dsimp [r, b]
    field_simp
  have hbb : b + b = (d : ℝ)⁻¹ := by
    dsimp [b]
    field_simp
    ring
  refine ⟨-(r • c), ?_⟩
  intro x hx
  obtain ⟨p, hp, hsum⟩ := (Set.mem_fintype_sum P x).mp hx
  choose v hv e he hve using fun i => hP i (hp i)
  let E : Fin d → ℝ := ∑ i, e i
  have hxsplit : (∑ i, v i) + E = x := by
    rw [← hsum]
    dsimp [E]
    simpa only [← Finset.sum_add_distrib] using Finset.sum_congr rfl (fun i _ => hve i)
  have hecoord (j : Fin d) : -(n : ℝ) / m ≤ E j ∧ E j ≤ (n : ℝ) / m := by
    change -(n : ℝ) / m ≤ (∑ i, e i) j ∧ (∑ i, e i) j ≤ (n : ℝ) / m
    rw [Finset.sum_apply]
    have hlow := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show -1 / (m : ℝ) ≤ e i j from (he i).1 j)
    have hhigh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show e i j ≤ 1 / (m : ℝ) from (he i).2 j)
    constructor
    · simpa [div_eq_mul_inv, mul_assoc] using hlow
    · simpa [div_eq_mul_inv, mul_assoc] using hhigh
  let u := c + r⁻¹ • E
  have hu : u ∈ ∑ i, L i := by
    have hu_eq : u = a + fun j => b + E j / r := by
      funext j
      simp only [u, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hu_eq]
    apply ha
    constructor
    · intro j
      change 0 ≤ b + E j / r
      have h := (le_div_iff₀ hr).2 (show -b * r ≤ E j by
        rw [neg_mul, hrb, ← neg_div]
        exact (hecoord j).1)
      linarith
    · intro j
      change b + E j / r ≤ (d : ℝ)⁻¹
      have h := (div_le_iff₀ hr).2 (show E j ≤ b * r by rw [hrb]; exact (hecoord j).2)
      linarith
  have hvs : ∑ i, v i ∈ ∑ i, L i := (Set.mem_fintype_sum L _).mpr ⟨v, hv, rfl⟩
  have hmem : (∑ i, v i) + r • u ∈ (1+r) • (∑ i, L i) := by
    rw [hconv.add_smul (by norm_num : (0 : ℝ) ≤ 1) hr.le, one_smul]
    exact ⟨_, hvs, _, ⟨u, hu, rfl⟩, rfl⟩
  have hru : r • u = r • c + E := by
    simp only [u, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  change x - -(r • c) ∈ (1+r) • (∑ i, L i)
  convert hmem using 1
  rw [hru, ← hxsplit]
  abel

end

end Diagonal.Geometry
