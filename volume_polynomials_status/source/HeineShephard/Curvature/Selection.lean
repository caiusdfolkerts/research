module

public import HeineShephard.Curvature.Volume

/-!
# Blaschke selection for every compatible moment array

No basis or action of the orthogonal group is needed in this direction.
Only density of the probe locations and convergence of the numerical
tolerances enter. We retain a common subsequence to identify the moments.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature.Tables

open MvPolynomial VolumePolynomials Filter Set
open scoped Topology

variable {d n : ℕ} {B : Tables d} {c : Coefficients n d} {y : B.Moments n}

theorem Compatible.select (h : B.Compatible c y) (hd : 0 < d) (hB : B.DenseProbes)
    (hε : Tendsto (fun k => (B.errorSq k : ℝ)) atTop (𝓝 0)) :
    ∃ K : Fin n → EBody d, (∀ i, WithinRadius (K i)) ∧ normalized K = c ∧
      ∃ (φ : ℕ → ℕ) (L : ℕ → Fin n → EBody d), Tendsto φ atTop atTop ∧
        Tendsto L atTop (𝓝 K) ∧ (∀ k i, WithinRadius (L k i)) ∧
        ∀ k i, Supports (L k i) (B.candidate (y i) (φ k)) := by
  have hex (k : ℕ) (i : Fin n) :
      ∃ K : EBody d, WithinRadius K ∧ Supports K (B.candidate (y i) (k + 1)) :=
    (admissible_iff _).mp (h.admissible hB i (Nat.succ_pos k))
  choose L hL hs using hex
  obtain ⟨K, hK, ψ, hψ, hseq⟩ := (isCompact_withinRadius_tuple n d).tendsto_subseq
    (x := L) (fun k => hL k)
  let φ := fun k => ψ k + 1
  have hφ : Tendsto φ atTop atTop :=
    (show StrictMono φ from fun _ _ hij => Nat.succ_lt_succ (hψ hij)).tendsto_atTop
  refine ⟨K, hK, ?_, φ, L ∘ ψ, hφ, hseq, (fun k => hL (ψ k)), fun k => hs (ψ k)⟩
  have ht := (h.tendsto_prediction hε).comp hφ
  have hn := (continuous_normalized n d).continuousAt.tendsto.comp hseq
  refine tendsto_nhds_unique_of_eventuallyEq hn ht (Eventually.of_forall fun k => ?_)
  exact normalized_of_supports hd (hs (ψ k))

theorem Compatible.realizable (h : B.Compatible c y) (hd : 0 < d) (hB : B.DenseProbes)
    (hε : Tendsto (fun k => (B.errorSq k : ℝ)) atTop (𝓝 0)) :
    c ∈ VolumeLocus n d := by
  obtain ⟨K, _, hK, _⟩ := h.select hd hB hε
  rw [← hK]
  exact normalized_mem hd K

theorem realizable_of_feasible (hd : 0 < d) (hB : B.DenseProbes)
    (hε : Tendsto (fun k => (B.errorSq k : ℝ)) atTop (𝓝 0))
    (h : ∀ s, B.Feasible c s) : c ∈ VolumeLocus n d := by
  obtain ⟨y, hy⟩ := (B.all_feasible_iff_compatible c).mp h
  exact hy.realizable hd hB hε

end HeineShephard.Curvature.Tables
