module

public import HeineShephard.Arithmetic.Cubic
public import HeineShephard.Arithmetic.Triple
public import VolumePolynomials.HigherLiftSupport

/-! Recovering a prescribed trilinear table and squarefree segment
variables from *any* realization of its ordinary coefficient array. -/

@[expose] public section
noncomputable section

open Module VolumePolynomials MeasureTheory

namespace HeineShephard.Arithmetic

variable {ι : Type*} {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def bodyTable (K : ι → ConvexBody E) : Table ι ℝ :=
  fun i j k => triple (K i) (K j) (K k)

theorem bodyTable_symm (K : ι → ConvexBody E) : TableSymm (bodyTable K) :=
  ⟨fun _ _ _ => triple_swap _ _ _, fun _ _ _ => triple_flip _ _ _⟩

theorem evaluate_bodyTable (hdim : finrank ℝ E = 3) (u : Fin n ≃ ι)
    (K : ι → ConvexBody E) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    evaluate (cubic u (bodyTable K)) t = volume.real (mix (K ∘ u) t : Set E) := by
  have h := mixedVolume_weighted_sum_expansion volume (d := 3) (K ∘ u) t ht
  rw [mixedVolume_diagonal _ hdim] at h
  rw [evaluate_cubic]
  refine (Finset.sum_congr rfl ?_).trans h.symm
  intro p _
  have hv : ![K (u (p 0)), K (u (p 1)), K (u (p 2))] =
      (fun j : Fin 3 => (K ∘ u) (p j)) := by
    funext j
    fin_cases j <;> rfl
  rw [bodyTable, triple, mixedVolume3, hv, mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)]

theorem cubic_locus (hdim : finrank ℝ E = 3) (u : Fin n ≃ ι)
    {T : Table ι ℝ} (K : ι → ConvexBody E)
    (h : ∀ i j k, triple (K i) (K j) (K k) = T i j k) :
    cubic u T ∈ VolumeLocus n 3 := by
  have he : bodyTable K = T := funext fun i => funext fun j => funext fun k => h i j k
  rw [← he]
  apply locus_of_product (by norm_num) hdim (K ∘ u) (a := 1) zero_lt_one
  intro t ht
  rw [one_mul]
  exact evaluate_bodyTable hdim _ _ _ (fun i => (ht i).le)

theorem cubic_recovers (u : Fin n ≃ ι) {T : Table ι ℝ} (hT : TableSymm T)
    {K : Fin n → Body 3} (h : Realizes K (cubic u T)) :
    ∀ i j k, triple (K (u.symm i)) (K (u.symm j)) (K (u.symm k)) = T i j k := by
  have hr : Realizes K (cubic u (bodyTable (K ∘ u.symm))) := by
    intro t ht
    rw [evaluate_bodyTable (by simp [Space]) _ _ _ ht]
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    rfl
  have he := cubic_injective u (bodyTable_symm _) hT (hr.unique h)
  intro i j k
  change bodyTable (K ∘ u.symm) i j k = _
  rw [he]

theorem cubic_full (u : Fin n ≃ ι) {T : Table ι ℝ} (hT : TableSymm T)
    {K : Fin n → Body 3} (h : Realizes K (cubic u T))
    {i j k : ι} (hp : 0 < T i j k) : 0 < bodyVolume (∑ a, K a) := by
  let p := ![u.symm i,u.symm j,u.symm k]
  have hc : 0 < cubic u T (counts p) := by
    rw [cubic_counts hT]
    exact mul_pos (multiplicity_pos _) (div_pos (by simpa [p]) (by norm_num))
  have hn := h.coefficients_nonnegative
  rw [← h.sum_coefficients]
  exact hc.trans_le (Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ _))

theorem centered_cubic (u : Fin n ≃ ι) {T : Table ι ℝ} (hT : TableSymm T)
    {i j k : ι} (hp : 0 < T i j k) (hc : cubic u T ∈ VolumeLocus n 3) :
    ∃ K : ι → Body 3, (∀ i, (0 : Space 3) ∈ K i) ∧
      (∀ i j k, triple (K i) (K j) (K k) = T i j k) ∧
      (∀ i, (∀ j, T i i j = 0) → ∃ a b : Space 3, K i = segmentBody a b) := by
  obtain ⟨L,hL⟩ := hc
  choose p hp' using fun i => (L i).nonempty
  let D (i : Fin n) := translateBody (-(p i)) (L i)
  have hD : Realizes D (cubic u T) := hL.translate (fun i => -p i)
  have h₀ (i : Fin n) : (0 : Space 3) ∈ D i := zero_mem_translateBody_neg (hp' i)
  refine ⟨D ∘ u.symm, fun i => h₀ _, cubic_recovers u hT hD, ?_⟩
  intro z hz
  have hfull := cubic_full u hT hD hp
  obtain ⟨α,hα,he,-⟩ := degree_dimension hD hfull {u.symm z}
  have hsf := cubic_squarefree (u := u) hT hz α hα.ne'
  simp only [partialExponent, partialBodySum, Finset.sum_singleton,
    HigherLift.affineDimension_eq_linearHull _ (h₀ _)] at he
  obtain ⟨a,b,-,-,hab⟩ := exists_segment_of_finrank_linearHull_le_one _ (h₀ (u.symm z))
    (he ▸ hsf)
  exact ⟨a,b,body_eq_segmentBody hab⟩

end HeineShephard.Arithmetic
