module

public import HeineShephard.Arithmetic.CommonFrame
public import HeineShephard.Arithmetic.Transport
public import HeineShephard.Arithmetic.Shift

/-! Coordinates for a realization with a prescribed range of exponents. -/

@[expose] public section
noncomputable section
open Module MeasureTheory Set VolumePolynomials
open scoped BigOperators Pointwise

namespace HeineShephard.Arithmetic

variable {n d k : ℕ}

/-- Erase the distinguished summand by replacing it with a point. -/
def rest (K : Fin n → Body d) (i : Fin n) : Fin n → Body d :=
  fun j => if j = i then 0 else K j

theorem rest_centered {K : Fin n → Body d} (hK : ∀ j, (0 : Space d) ∈ K j)
    (i j : Fin n) : (0 : Space d) ∈ rest K i j := by
  unfold rest
  split
  · exact rfl
  · exact hK j

theorem rest_sum (K : Fin n → Body d) (i : Fin n) :
    ∑ j, rest K i j = partialBodySum K ({i}ᶜ : Finset (Fin n)) := by
  rw [partialBodySum, ← Fintype.sum_ite_mem ({i}ᶜ : Finset (Fin n)) K]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [rest, hj]

theorem mix_rest (K : Fin n → Body d) (i : Fin n) (t : Fin n → ℝ) :
    mix K t = mix (rest K i) t + t i • K i := by
  rw [← mix_add_single]
  congr 1
  funext j
  by_cases h : j = i <;> simp [rest, h]

theorem mix_mem_linearHull_sum {K : Fin n → Body d} (hK : ∀ j, (0 : Space d) ∈ K j)
    (t : Fin n → ℝ) {x : Space d} (hx : x ∈ mix K t) :
    x ∈ linearHull (∑ j, K j) := by
  obtain ⟨p, hp, rfl⟩ := (mem_sum_body (fun j => t j • K j) x).mp hx
  apply Submodule.sum_mem
  intro j _
  have hj : p j ∈ t j • (K j : Set (Space d)) := hp j
  obtain ⟨u, hu, he⟩ := hj
  rw [← he]
  exact Submodule.smul_mem _ _ (mem_linearHull (body_le_sum_of_zero_mem K hK j hu))

/-- A linear frame suffices for every realization of a nonzero stabilized
array after translating each body to contain zero. -/
theorem shifted_frame {K : Fin n → Body (d+1+k)}
    {c : Coefficients n (d+1)} {i : Fin n} (hi : SquarefreeAt i c)
    (hK : Realizes K (shifted i k c))
    (h0 : ∀ j, (0 : Space (d+1+k)) ∈ K j)
    (hfull : 0 < bodyVolume (∑ j, K j)) :
    ∃ T : Space (d+1+k) ≃L[ℝ] (ℝ × Space d × Space k),
      (∀ t : Fin n → ℝ, ∀ x ∈ mix (rest K i) t, (T x).2.2 = 0) ∧
      (∀ x ∈ K i, (T x).2.1 = 0) := by
  let W := linearHull (∑ j, rest K i j)
  let H := linearHull (K i)
  have hW0 := zero_mem_sum_body (rest K i) (rest_centered h0 i)
  have hH : finrank ℝ H ≤ k + 1 := by
    obtain ⟨β, hp, he, _⟩ := degree_dimension hK hfull {i}
    obtain ⟨α, rfl, ha⟩ := shifted_support i k c hp.ne'
    simp only [partialExponent, partialBodySum, Finset.sum_singleton,
      HigherLift.affineDimension_eq_linearHull _ (h0 i), shift_apply, ite_true] at he
    dsimp only [H]
    have h := hi α ha
    omega
  have hW : finrank ℝ W ≤ d + 1 := by
    obtain ⟨β, hp, he, _⟩ := degree_dimension hK hfull ({i}ᶜ : Finset (Fin n))
    obtain ⟨α, rfl, _⟩ := shifted_support i k c hp.ne'
    have he' := Finset.sum_add_sum_compl ({i} : Finset (Fin n))
      (fun j => ((shift i k α).1 j : ℕ))
    rw [(shift i k α).2, Finset.sum_singleton, shift_apply, ite_eq_left rfl] at he'
    rw [← rest_sum, HigherLift.affineDimension_eq_linearHull _ hW0] at he
    dsimp only [W]
    unfold partialExponent at he
    omega
  have ht : H ⊔ W = ⊤ := by
    have h := (bodyVolume_pos_iff_linearHull_eq_top (zero_mem_sum_body K h0)).mp hfull
    rw [← partialBodySum_add_compl K {i}, ← rest_sum,
      show partialBodySum K {i} = K i by simp [partialBodySum],
      linearHull_add (h0 i) hW0] at h
    exact h
  obtain ⟨T, hT, hU⟩ := common_frame (by simp [Space]) W H hW hH ht
  exact ⟨T, fun t x hx => hT x (mix_mem_linearHull_sum (rest_centered h0 i) t hx),
    fun x hx => hU x (mem_linearHull hx)⟩

end HeineShephard.Arithmetic
