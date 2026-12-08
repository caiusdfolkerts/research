module

public import Diagonal.Geometry.Core

@[expose] public section

/-! # The zero-dimensional and empty-tuple conventions -/

open Set VolumePolynomials
open scoped BigOperators

namespace Diagonal.Geometry

def zeroIndex (n : ℕ) : MultiIndex n 0 := ⟨0, by simp⟩

theorem zeroIndex_unique {n : ℕ} (i : MultiIndex n 0) : i = zeroIndex n := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  omega

theorem volume_zero_dim (K : Body 0) : bodyVolume K = 1 := by
  have he : K = unitCube 0 := by
    apply ConvexBody.ext
    ext x
    constructor
    · intro _
      obtain ⟨y, hy⟩ := (unitCube 0).nonempty
      exact Subsingleton.elim y x ▸ hy
    · intro _
      obtain ⟨y, hy⟩ := K.nonempty
      exact Subsingleton.elim y x ▸ hy
  rw [he, bodyVolume_unitCube]

theorem volumeLocus_zero_dim (n : ℕ) (c : Coefficients n 0) :
    c ∈ VolumeLocus n 0 ↔ c (zeroIndex n) = 1 := by
  let _ : Unique (MultiIndex n 0) := ⟨⟨zeroIndex n⟩, zeroIndex_unique⟩
  have hm (i : MultiIndex n 0) (j : Fin n) : (i.val j : ℕ) = 0 := by omega
  constructor
  · rintro ⟨K, hK⟩
    have hs := hK.sum_coefficients.trans (volume_zero_dim _)
    exact (Fintype.sum_unique _).symm.trans hs
  · intro hc
    refine ⟨fun _ => 0, fun t _ => ?_⟩
    unfold evaluate volumeFunction
    rw [volume_zero_dim]
    simpa [hm, Fintype.sum_unique, zeroIndex_unique (default : MultiIndex n 0)] using hc

theorem volumeLocus_no_labels {d : ℕ} (hd : 0 < d) (c : Coefficients 0 d) :
    c ∈ VolumeLocus 0 d ↔ c = 0 := by
  have hzero : c = 0 := by
    funext α
    have ha := α.2
    simp at ha
    omega
  exact ⟨fun _ => hzero, fun he => he ▸ zero_mem_volumeLocus hd⟩

end Diagonal.Geometry
