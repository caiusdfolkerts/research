module

public import Diagonal.Geometry.OuterGrid
public import volume_polynomials

@[expose] public section

/-! # The volume distortion of an outer lattice approximation -/

open Set VolumePolynomials
open scoped BigOperators Pointwise

namespace Diagonal.Geometry

/-- Rounding all summands outwards increases their total volume by at most
this explicit factor, in coordinates containing the specified inner cube. -/
theorem outer_tuple_volume_le {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (L P : Fin n → Body d)
    (hcube : ∃ a : Space d, ∀ x ∈ Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹),
      a + x ∈ ∑ i, L i)
    (hP : ∀ i, (P i : Set (Space d)) ⊆ (L i : Set (Space d)) + gridErrorBox d m) :
    bodyVolume (∑ i, P i) ≤ (1 + 2 * (d : ℝ) * n / m)^d * bodyVolume (∑ i, L i) := by
  let S := ∑ i, L i
  have hL : (S : Set (Space d)) = ∑ i, (L i : Set (Space d)) := coe_sum_body _ L
  have hcube' : ∃ a : Space d, ∀ x ∈ Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹),
      a + x ∈ ∑ i, (L i : Set (Space d)) := by
    rw [← hL]
    exact hcube
  obtain ⟨t, h⟩ := outer_sum_dilation hn hd hm (fun i => (L i : Set (Space d)))
    (fun i => (P i : Set (Space d))) (hL ▸ S.convex) hcube' hP
  let s := 1 + 2 * (d : ℝ) * n / m
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hbound : (∑ i, P i) ≤ translateBody t (s • S) := by
    intro x hx
    apply (mem_translateBody _ _ _).mpr
    have hx' : x ∈ ∑ i, (P i : Set (Space d)) := by
      rw [← coe_sum_body]
      exact hx
    change x-t ∈ s • (S : Set (Space d))
    rw [hL]
    exact h x hx'
  exact (bodyVolume_mono hbound).trans_eq (by rw [bodyVolume_translate, bodyVolume_smul S hs])

end Diagonal.Geometry
