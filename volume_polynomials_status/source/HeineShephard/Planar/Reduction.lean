module

public import HeineShephard.Planar.Interlace

/-! # Reduction of a failure to three directions

Preserve two balance equations and the value of the offending linear
functional at once. Conic reduction in ℝ³ leaves at most three edge
vectors, all in the original directions. Zero padding cannot survive
in a counterexample, by the segment case.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Module
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar.Plucker

variable {ι : Type} [Fintype ι] {e : ι → Point} {A B C D : PlanarBody}

def score (B C D : PlanarBody) (u : Point) :=
  edgeSupport B u * M C D - (edgeSupport C u * M B D + edgeSupport D u * M B C)

def aug (B C D : PlanarBody) (u : Point) : Point × ℝ := (u, score B C D u)

theorem aug_hom (B C D : PlanarBody) (u : Point) {r : ℝ} (hr : 0 ≤ r) :
    aug B C D (r • u) = r • aug B C D u := by
  refine Prod.ext rfl ?_
  simp only [aug, score, Prod.smul_snd, smul_eq_mul, edgeSupport_smul _ _ hr]
  ring

theorem aug_zero (B C D : PlanarBody) : aug B C D 0 = 0 := by
  simpa using aug_hom B C D 0 (show (0:ℝ) ≤ 0 from le_rfl)

theorem bad_iff (ha : Represents A e) :
    Bad A B C D ↔ 0 < ∑ i, score B C D (e i) := by
  unfold Bad score
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
    ← M_rep ha, ← M_rep ha, ← M_rep ha, M_comm B A, M_comm C A, M_comm D A, sub_pos]

theorem reduce_score (e : ι → Point) (hb : ∑ i, e i = 0)
    (hp : 0 < ∑ i, score B C D (e i)) :
    ∃ g : Three, (∑ i, g i = 0) ∧ (0 < ∑ i, score B C D (g i)) ∧
      ∀ j, g j ≠ 0 → ∃ i, Along (e i) (g j) := by
  classical
  let F := aug B C D
  obtain ⟨v,hv,hcard,hvsum⟩ := conic_reduce (fun i => F (e i)) (fun _ => (1:ℝ))
    (fun _ => zero_le_one)
  let S := univ.filter fun i => 0 < v i
  have hS : Fintype.card S ≤ Fintype.card (Fin 3) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    simpa [Point] using hcard
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hS
  let g : Three := Function.extend j (fun i : S => v i.val • e i.val) 0
  have hgin (i : S) : g (j i) = v i.val • e i.val := j.injective.extend_apply _ _ _
  have hgout (k : Fin 3) (hk : k ∉ Set.range j) : g k = 0 :=
    Function.extend_apply' _ _ _ hk
  have hf : (∑ k, F (g k)) = ∑ i, F (e i) := by
    calc
      _ = ∑ i : S, v i.val • F (e i.val) := by
        symm
        apply Fintype.sum_of_injective j j.injective
        · intro k hk
          rw [hgout k hk]
          exact aug_zero _ _ _
        · intro i
          rw [hgin i]
          exact (aug_hom _ _ _ _ (hv i.val)).symm
      _ = ∑ i ∈ S, v i • F (e i) := Finset.sum_attach S (fun i => v i • F (e i))
      _ = ∑ i, v i • F (e i) := by
        apply sum_subset (subset_univ _)
        intro i _ hi
        have hz : v i = 0 := le_antisymm
          (not_lt.mp fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)) (hv _)
        rw [hz, zero_smul]
      _ = _ := by simpa only [one_smul] using hvsum
  refine ⟨g, ?_, ?_, ?_⟩
  · simpa only [Prod.fst_sum, F, aug, hb] using congrArg Prod.fst hf
  · have hh := congrArg Prod.snd hf
    simp only [Prod.snd_sum, F, aug] at hh
    rwa [hh]
  · intro k hk
    obtain ⟨i,rfl⟩ : k ∈ Set.range j := by
      by_contra he
      exact hk (hgout _ he)
    exact ⟨i.val, v i.val, (mem_filter.mp i.property).2, hgin i⟩

theorem realize_score (e : ι → Point) (hb : ∑ i, e i = 0)
    (hp : 0 < ∑ i, score B C D (e i)) (hc : Polygon C) (hd : Polygon D) :
    ∃ A : PlanarBody, ∃ g : Three, Represents A g ∧ Bad A B C D ∧
      ∀ j, ∃ i, Along (e i) (g j) := by
  obtain ⟨g,hg,hgp,hdir⟩ := reduce_score e hb hp
  have hg' : Balanced (fun _ : Fin 1 => g) := by
    intro _
    exact ⟨by rw [← Prod.fst_sum, hg]; rfl, by rw [← Prod.snd_sum, hg]; rfl⟩
  obtain ⟨K, hK, _⟩ := hg'.realize
  have hbad : Bad (K 0) B C D := (bad_iff (hK 0)).mpr hgp
  have ht := hbad.triple (hK 0) hc hd
  refine ⟨K 0, g, hK 0, hbad, fun j => hdir j ?_⟩
  have hj : j ≠ (if j = 0 then 1 else 0) := by split <;> omega
  intro he
  exact ht.indep _ _ hj (by simp [he, determinant])

theorem Bad.sparsify (h : Bad A B C D) (ha : Polygon A) (hc : Polygon C) (hd : Polygon D) :
    ∃ A' : PlanarBody, ∃ g : Three, Represents A' g ∧ Bad A' B C D := by
  obtain ⟨_, e, he⟩ := ha
  obtain ⟨A',g,hg,h',_⟩ :=
    realize_score e (rep_balance he) ((bad_iff he).mp h) hc hd
  exact ⟨A',g,hg,h'⟩

end HeineShephard.Planar.Plucker
