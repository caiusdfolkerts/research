module

public import Diagonal.Geometry.Domination
public import Diagonal.GridBounds

@[expose] public section

/-! # The finite geometric grid maxima and their explicit error bounds -/

open Set Filter VolumePolynomials
open scoped BigOperators Topology

noncomputable section

namespace Diagonal.Geometry

/-- Ordinary monomial coefficients, normalized by the total Minkowski volume. -/
def ordinarySlice (n d : ℕ) : Set (Coefficients n d) :=
  {c | c ∈ VolumeLocus n d ∧ ∑ α, c α = 1}

/-- Normalized nonzero arrays of all tuples of grid polytopes at this mesh. -/
def ordinaryGridSlice (n d m : ℕ) : Set (Coefficients n d) :=
  {q | ∃ (P : Fin n → Body d) (e : Coefficients n d),
    IsGridTuple m P ∧ Realizes P e ∧ 0 < ∑ α, e α ∧ q = (∑ α, e α)⁻¹ • e}

theorem ordinaryGridSlice_subset (n d m : ℕ) (hd : 0 < d) :
    ordinaryGridSlice n d m ⊆ ordinarySlice n d := by
  rintro _ ⟨P, e, _, he, hpos, rfl⟩
  refine ⟨smul_mem_volumeLocus hd ⟨P, he⟩ (inv_nonneg.mpr hpos.le), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']

theorem isCompact_ordinarySlice (n d : ℕ) (hd : 0 < d) :
    IsCompact (ordinarySlice n d) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : Coefficients n d) 1) isCompact_Icc
  · exact (isClosed_volumeLocus n d hd).inter
      (isClosed_eq (continuous_coefficientSum n d) continuous_const)
  · intro c hc
    have hpos := volumeLocus_coefficients_nonnegative hc.1
    refine ⟨hpos, fun α => ?_⟩
    change c α ≤ 1
    rw [← hc.2]
    exact Finset.single_le_sum (f := c) (fun i _ => hpos i) (Finset.mem_univ _)

theorem ordinarySlice_nonempty (n d : ℕ) (hn : 0 < n) :
    (ordinarySlice n d).Nonempty := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let K : Fin n → Body d := fun j => if i = j then unitCube d else 0
  obtain ⟨c, hc⟩ := exists_volume_polynomial K
  refine ⟨c, ⟨K, hc⟩, ?_⟩
  rw [hc.sum_coefficients]
  simp [K]

/-- Every vertex-choice tuple determines its bodies by their hulls and their
coefficients by uniqueness of the realizing polynomial. -/
theorem finite_ordinaryGridSlice (n d m : ℕ) : (ordinaryGridSlice n d m).Finite := by
  classical
  let A := ↥(gridPoints d m).powerset
  let bodyOf (U : A) : Body d :=
    if h : U.val.Nonempty then
      ⟨convexHull ℝ (U.val : Set (Space d)), convex_convexHull _ _,
        U.val.finite_toSet.isCompact_convexHull ℝ, (Finset.coe_nonempty.mpr h).convexHull⟩
    else 0
  let coeff (U : Fin n → A) := Classical.epsilon (Realizes (fun i => bodyOf (U i)))
  let array (U : Fin n → A) : Coefficients n d := (∑ α, coeff U α)⁻¹ • coeff U
  apply (Set.finite_range array).subset
  rintro _ ⟨P, e, hg, he, _, rfl⟩
  choose V hV hsub hHull using hg
  let U : Fin n → A := fun i => ⟨V i, Finset.mem_powerset.mpr (hsub i)⟩
  have heq : (fun i => bodyOf (U i)) = P := by
    funext i
    apply ConvexBody.ext
    simpa [bodyOf, U, hV i] using (hHull i).symm
  have hreal : Realizes P (coeff U) := by
    change Realizes P (Classical.epsilon (Realizes (fun i => bodyOf (U i))))
    rw [heq]
    exact Classical.epsilon_spec ⟨e, he⟩
  have hec := hreal.unique he
  exact ⟨U, by simp only [array, hec]⟩

theorem ordinary_grid_round {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    {p : Coefficients n d} (hp : p ∈ ordinarySlice n d) :
    ∃ q ∈ ordinaryGridSlice n d m, ∀ i, p i ≤ meshRho n d m * q i := by
  obtain ⟨P,e,hg,he,hs,h⟩ := exists_dominating_grid hn hd hm hp.1 hp.2
  refine ⟨(∑ α, e α)⁻¹ • e, ⟨P,e,hg,he,hs,rfl⟩, ?_⟩
  intro i
  simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using h i

theorem ordinary_grid_bracket {n d m : ℕ} [Nonempty (MultiIndex n d)]
    (hn : 0 < n) (hd : 0 < d) (hm : 0 < m) {h ℓ : Coefficients n d}
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i) :
    GridBounds.best h ℓ (ordinaryGridSlice n d m) ≤ GridBounds.best h ℓ (ordinarySlice n d) ∧
    GridBounds.best h ℓ (ordinarySlice n d) ≤
      (1 + (GridBounds.errorCoefficient h : ℝ) * (meshRho n d m - 1))^2 *
        GridBounds.best h ℓ (ordinaryGridSlice n d m) :=
  GridBounds.best_bracket (isCompact_ordinarySlice n d hd) (ordinarySlice_nonempty n d hn)
    (finite_ordinaryGridSlice n d m) (ordinaryGridSlice_subset n d m hd) hh hℓ
    (fun _ hp => volumeLocus_coefficients_nonnegative hp.1) (fun _ hp => hp.2)
    (one_le_meshRho n d m) (fun _ hp => ordinary_grid_round hn hd hm hp)

theorem ordinary_grid_limits {n d : ℕ} [Nonempty (MultiIndex n d)]
    (hn : 0 < n) (hd : 0 < d) {h ℓ : Coefficients n d}
    (hh : ∀ i, 0 < h i) (hℓ : ∀ i, 0 ≤ ℓ i) :
    Tendsto (fun m => GridBounds.best h ℓ (ordinaryGridSlice n d (m+1))) atTop
      (𝓝 (GridBounds.best h ℓ (ordinarySlice n d))) ∧
    Tendsto (fun m => (1 + (GridBounds.errorCoefficient h : ℝ) * (meshRho n d (m+1) - 1))^2 *
      GridBounds.best h ℓ (ordinaryGridSlice n d (m+1))) atTop
        (𝓝 (GridBounds.best h ℓ (ordinarySlice n d))) := by
  have hρ (m : ℕ) : meshRho n d (m+1) = GridBounds.meshInflation n d m := by
    simp [meshRho, GridBounds.meshInflation]
  apply GridBounds.tendsto_of_bracket (Nat.cast_nonneg _) (fun m => one_le_meshRho n d (m+1))
  · simpa only [hρ] using GridBounds.tendsto_meshInflation n d
  · intro m
    exact ordinary_grid_bracket hn hd (Nat.succ_pos m) hh hℓ

end Diagonal.Geometry
