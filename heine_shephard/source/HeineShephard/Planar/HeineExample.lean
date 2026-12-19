module

public import HeineShephard.Planar.ThreeSegments

/-! # Heine's obstruction from the introduction

The signature is computed by counting the eigenvalues of the Hessian.
The obstruction can also be read off from the lower bound with three probes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Matrix VolumePolynomials
namespace HeineShephard.Planar

def heineMatrix (c : ℝ) : Mat 4 := Matrix.of fun i j => if i = j then 0 else c

def heineQuadratic (x : Vec 4) := ∑ i, ∑ j, if i < j then x i * x j else 0

theorem heineMatrix_symm (c : ℝ) : (heineMatrix c).IsSymm :=
  Matrix.IsSymm.ext fun i j => by simp [heineMatrix,eq_comm]

theorem heineMatrix_nonnegative {c : ℝ} (hc : 0 ≤ c) : Nonnegative (heineMatrix c) := by
  intro i j
  simp only [heineMatrix,Matrix.of_apply]
  split
  · exact le_rfl
  · exact hc

theorem heine_eval (c : ℝ) (x : Vec 4) : quad (heineMatrix c) x = 2*c*heineQuadratic x := by
  norm_num [quad,heineQuadratic,heineMatrix,Fin.sum_univ_four]
  ring

theorem heine_hessian (x y : Vec 4) :
    heineQuadratic (x+y) - heineQuadratic x - heineQuadratic y =
      (heineMatrix 1).toBilin'Aux x y := by
  rw [pairing_sum]
  norm_num [heineQuadratic,heineMatrix,Fin.sum_univ_four]
  ring

theorem heine_index : IndexOne (heineMatrix 1) := by
  refine ⟨∑ i : Fin 4, LinearMap.proj i,fun x hx => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.proj_apply,Fin.sum_univ_four] at hx
  rw [pairing_sum]
  norm_num [heineMatrix,Fin.sum_univ_four]
  nlinarith only [congrArg (fun t : ℝ => t^2) hx,sq_nonneg (x 0),sq_nonneg (x 1),
    sq_nonneg (x 2),sq_nonneg (x 3)]

theorem heine_signature :
    ∃ h : (heineMatrix 1).IsHermitian, (univ.filter fun i => 0 < h.eigenvalues i).card = 1 ∧
      (univ.filter fun i => h.eigenvalues i < 0).card = 3 := by
  obtain ⟨h,hc⟩ := (indexOne_iff (heineMatrix_symm _)).mp heine_index
  have hd : (heineMatrix 1).det = -3 := by
    rw [Probes.probe_det (heineMatrix_symm _) (by simp [ThreeProbes,heineMatrix])]
    norm_num [D,Q,X,Y,Z,heineMatrix]
  have hn (i : Fin 4) : h.eigenvalues i ≠ 0 := by
    intro hi
    rw [← eigen_prod h,prod_eq_zero (mem_univ i) hi] at hd
    norm_num at hd
  have hp : ∃ i, 0 < h.eigenvalues i := by
    by_contra! hh
    have hn' (i) := lt_of_le_of_ne (hh i) (hn i)
    have ht := eigen_sum_nonneg h (heineMatrix_nonnegative zero_le_one)
    rw [Fin.sum_univ_four] at ht
    linarith [hn' 0,hn' 1,hn' 2,hn' 3]
  obtain ⟨i,hi⟩ := hp
  have he := le_antisymm hc (Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  refine ⟨h,he,?_⟩
  have h' := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => 0 < h.eigenvalues i)
  have he' : (univ.filter fun i => ¬ 0 < h.eigenvalues i) =
      univ.filter fun i => h.eigenvalues i < 0 := by
    ext i
    simp only [Finset.mem_filter,mem_univ,true_and,not_lt]
    exact ⟨fun hl => lt_of_le_of_ne hl (hn i),le_of_lt⟩
  rw [he,he',Finset.card_univ,Fintype.card_fin] at h'
  omega

theorem heine_unrealizable : ¬ IsMixedArea (heineMatrix (1/2)) := by
  rw [three_segments (heineMatrix_symm _) (heineMatrix_nonnegative (by norm_num))
    (by simp [ThreeProbes,heineMatrix]) (by norm_num [D,heineMatrix])]
  norm_num [ProbeBounds,Q,D,X,Y,Z,heineMatrix]

theorem heine_obstruction :
    ¬ ∃ K : Fin 4 → Body 2, ∀ t : Vec 4, (∀ i, 0 ≤ t i) →
        heineQuadratic t = volumeFunction K t := by
  rintro ⟨K,hK⟩
  apply heine_unrealizable
  exact ⟨K,fun t ht => by rw [heine_eval]; norm_num [hK t ht]⟩

end HeineShephard.Planar
