module

public import volume_polynomials
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# The compact section of geometric mixed-volume rays

The imported volume-polynomial development defines `Realizes K c` by equality with
Lebesgue volume of the weighted Minkowski sum, for all nonnegative real weights.
Here the coordinates of the section are the mixed entries, before multinomial factors.
-/

open Set
open scoped BigOperators

namespace Diagonal.Geometry

open VolumePolynomials

/-- Number of ordered lists of labels with the multiplicities prescribed by `α`. -/
def multiplicity {n d : ℕ} (α : MultiIndex n d) : ℕ :=
  Nat.multinomial Finset.univ (fun i => (α.val i : ℕ))

theorem multiplicity_pos {n d : ℕ} (α : MultiIndex n d) :
    0 < multiplicity α := Nat.multinomial_pos _ _

/-- Turn raw mixed volumes into ordinary monomial coefficients. -/
def ordinary {n d : ℕ} (v : Coefficients n d) : Coefficients n d :=
  fun α => (multiplicity α : ℝ) * v α

@[simp] theorem ordinary_zero (n d : ℕ) : ordinary (0 : Coefficients n d) = 0 := by
  funext α
  simp [ordinary]

def mixedLocus (n d : ℕ) : Set (Coefficients n d) :=
  ordinary ⁻¹' VolumeLocus n d

theorem mem_mixedLocus {n d : ℕ} {v : Coefficients n d} :
    v ∈ mixedLocus n d ↔ ∃ K : Fin n → Body d, Realizes K (ordinary v) :=
  Iff.rfl

theorem mixedLocus_nonneg {n d : ℕ} {v : Coefficients n d} (hv : v ∈ mixedLocus n d)
    (α : MultiIndex n d) : 0 ≤ v α := by
  have h := volumeLocus_coefficients_nonnegative hv α
  have hp : (0 : ℝ) < multiplicity α := by exact_mod_cast multiplicity_pos α
  exact nonneg_of_mul_nonneg_right h hp

theorem isClosed_mixedLocus (n d : ℕ) (hd : 0 < d) : IsClosed (mixedLocus n d) :=
  (isClosed_volumeLocus n d hd).preimage (by unfold ordinary; fun_prop)

theorem zero_mem_mixedLocus (n d : ℕ) (hd : 0 < d) : 0 ∈ mixedLocus n d := by
  change ordinary (0 : Coefficients n d) ∈ VolumeLocus n d
  rw [ordinary_zero]
  exact zero_mem_volumeLocus hd

theorem ordinary_smul {n d : ℕ} (a : ℝ) (v : Coefficients n d) :
    ordinary (a • v) = a • ordinary v := by
  funext α
  simp only [ordinary, Pi.smul_apply, smul_eq_mul]
  ring

theorem smul_mem_mixedLocus {n d : ℕ} (hd : 0 < d) {v : Coefficients n d}
    (hv : v ∈ mixedLocus n d) {a : ℝ} (ha : 0 ≤ a) : a • v ∈ mixedLocus n d := by
  change ordinary (a • v) ∈ VolumeLocus n d
  rw [ordinary_smul]
  exact smul_mem_volumeLocus hd hv ha

/-- The projective section obtained by taking the sum of *mixed* entries to be one. -/
def mixedSlice (n d : ℕ) : Set (Coefficients n d) :=
  {v | v ∈ mixedLocus n d ∧ ∑ α, v α = 1}

theorem mixedSlice_nonneg {n d : ℕ} {v : Coefficients n d} (hv : v ∈ mixedSlice n d)
    (α : MultiIndex n d) : 0 ≤ v α := mixedLocus_nonneg hv.1 α

theorem mixedSlice_sum {n d : ℕ} {v : Coefficients n d} (hv : v ∈ mixedSlice n d) :
    ∑ α, v α = 1 := hv.2

theorem isCompact_mixedSlice (n d : ℕ) (hd : 0 < d) : IsCompact (mixedSlice n d) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : Coefficients n d) 1) isCompact_Icc
  · exact (isClosed_mixedLocus n d hd).inter
      (isClosed_eq (continuous_coefficientSum n d) continuous_const)
  · intro v hv
    refine ⟨fun α => mixedSlice_nonneg hv α, fun α => ?_⟩
    change v α ≤ 1
    rw [← mixedSlice_sum hv]
    exact Finset.single_le_sum (f := v) (fun i _ => mixedSlice_nonneg hv i) (Finset.mem_univ α)

theorem sum_pos_of_nonzero {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hn : ∀ i, 0 ≤ v i) (hv : v ≠ 0) : 0 < ∑ i, v i := by
  classical
  by_contra! h
  have he := le_antisymm h (Finset.sum_nonneg fun i _ => hn i)
  apply hv
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp he i (Finset.mem_univ _)

theorem normalized_mem_mixedSlice {n d : ℕ} (hd : 0 < d) {v : Coefficients n d}
    (hv : v ∈ mixedLocus n d) (hs : 0 < ∑ α, v α) :
    (∑ α, v α)⁻¹ • v ∈ mixedSlice n d := by
  refine ⟨smul_mem_mixedLocus hd hv (inv_nonneg.mpr hs.le), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']

theorem mixedSlice_nonempty (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (mixedSlice n d).Nonempty := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let K : Fin n → Body d := fun j => if i = j then unitCube d else 0
  obtain ⟨c, hc⟩ := exists_volume_polynomial K
  have hsum : ∑ α, c α = 1 := by
    rw [hc.sum_coefficients]
    simp [K]
  let v : Coefficients n d := fun α => c α / (multiplicity α : ℝ)
  have he : ordinary v = c := by
    funext α
    have hp : (multiplicity α : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos α).ne'
    change (multiplicity α : ℝ) * (c α / (multiplicity α : ℝ)) = c α
    field_simp
  have hv : v ∈ mixedLocus n d := by
    change ordinary v ∈ VolumeLocus n d
    rw [he]
    exact ⟨K, hc⟩
  have hv0 : v ≠ 0 := by
    intro hz
    have hcz : c = 0 := by simpa [hz] using he.symm
    simp [hcz] at hsum
  exact ⟨_, normalized_mem_mixedSlice hd hv (sum_pos_of_nonzero (mixedLocus_nonneg hv) hv0)⟩

end Diagonal.Geometry
