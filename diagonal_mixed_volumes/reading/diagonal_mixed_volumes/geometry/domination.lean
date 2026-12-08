module

public import Diagonal.Geometry.Core
public import Diagonal.Geometry.Monotonicity
public import Diagonal.Geometry.Normalize
public import Diagonal.Geometry.VolumeBound

@[expose] public section

/-! # A single outer grid tuple dominates every normalized ordinary coefficient -/

open Set VolumePolynomials
open scoped BigOperators

noncomputable section

namespace Diagonal.Geometry

def IsGridTuple {n d : ℕ} (m : ℕ) (P : Fin n → Body d) : Prop :=
  ∀ i, ∃ V : Finset (Space d), V.Nonempty ∧ V ⊆ gridPoints d m ∧
    (P i : Set (Space d)) = convexHull ℝ (V : Set (Space d))

def meshRho (n d m : ℕ) : ℝ := (1 + 2 * (d : ℝ) * n / m)^d

theorem one_le_meshRho (n d m : ℕ) : 1 ≤ meshRho n d m := by
  apply one_le_pow₀
  exact le_add_of_nonneg_right (by positivity)

theorem exists_dominating_grid {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    {c : Coefficients n d} (hc : c ∈ VolumeLocus n d) (hc1 : ∑ α, c α = 1) :
    ∃ (P : Fin n → Body d) (e : Coefficients n d), IsGridTuple m P ∧
      Realizes P e ∧ 0 < ∑ α, e α ∧
      ∀ α, c α ≤ meshRho n d m * (e α / ∑ β, e β) := by
  classical
  obtain ⟨K, hK⟩ := hc
  have hvol : 0 < bodyVolume (∑ i, K i) := by rw [← hK.sum_coefficients, hc1]; norm_num
  obtain ⟨L, r, hr, hL, hbox, hcube⟩ := exists_lattice_normalization hd hK hvol
  choose V P hV using fun i => exists_outer_grid_body hm (L i) (hbox i)
  have hgrid : IsGridTuple m P := fun i =>
    ⟨V i, (hV i).1, (hV i).2.1, (hV i).2.2.1⟩
  have hLP : ∀ i, L i ≤ P i := fun i => (hV i).2.2.2.1
  obtain ⟨e, he⟩ := exists_volume_polynomial P
  have hlvol : bodyVolume (∑ i, L i) = r := by
    rw [← hL.sum_coefficients]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hc1, mul_one]
  have hsle : (∑ α, e α) ≤ meshRho n d m * r := by
    rw [he.sum_coefficients, ← hlvol]
    exact outer_tuple_volume_le hn hd hm L P hcube (fun i => (hV i).2.2.2.2)
  have hspos : 0 < ∑ α, e α := by
    rw [he.sum_coefficients]
    exact hr.trans_le (hlvol ▸ bodyVolume_mono (sum_body_mono hLP))
  refine ⟨P, e, hgrid, he, hspos, fun α => ?_⟩
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hspos).mpr
  calc
    c α * (∑ β, e β) ≤ c α * (meshRho n d m * r) :=
      mul_le_mul_of_nonneg_left hsle (hK.coefficients_nonnegative α)
    _ = meshRho n d m * (r * c α) := by ring
    _ ≤ meshRho n d m * e α :=
      mul_le_mul_of_nonneg_left (ordinary_coefficients_mono hd hL he hLP α)
        (zero_le_one.trans (one_le_meshRho n d m))

end Diagonal.Geometry
