module

public import HeineShephard.Operator.RobinBounds

/-!
# The Robin comparison in the proof of Lemma 5.6

The angular Fourier multiplier ξ²/(1+s²ξ²) compressed to [−r,r] has
simple successive eigenvalues indexed by j ≥ 1. The Green kernel,
boundary conditions, elementary frequency calculation and variational
comparison are recorded in the imported modules. The resulting bounds
for the true first and second levels are uniform in the perturbation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology RealInnerProductSpace

namespace HeineShephard.Spectral.Robin

/-- The full spectral description. The indexing formula singles out
the unique positive frequency for each positive index. -/
theorem comparison_spectrum {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    StrictMono (frequency r s) ∧ StrictMono (level r s) ∧
    (∀ j : ℕ, 0 < j → 0 < frequency r s j ∧
      (∀ k : ℝ, r*k + arctan (s*k) = j*π/2 ↔ k = frequency r s j) ∧
      level r s j = (frequency r s j)^2/(1+s^2*(frequency r s j)^2) ∧
      Eigen r s (level r s j) (mode r s (frequency r s j)) ∧
      (∀ f, Eigen r s (level r s j) f →
        ∃ c : ℝ, c ≠ 0 ∧ f =ᵐ[volume] c • mode r s (frequency r s j)) ∧
      (∀ x : Space r, Admissible s j x →
        level r s j * ‖x‖^2 ≤ (‖x‖^2-⟪operator r s x,x⟫)/s^2)) ∧
    (∀ t, t ∈ eigenvalues r s ↔ ∃! j : ℕ, 0 < j ∧ t = level r s j) :=
  ⟨frequency_strictMono hr hs,level_strictMono hr hs,
    fun j hj => ⟨frequency_pos hr hs hj,fun _ => frequency_unique hr hs j,
      rfl,frequency_mode hr hs hj,fun _ => simple hr hs,fun _ => minmax hr hs hj⟩,
    fun _ => eigenvalue_iff hr hs⟩

theorem first_limit :
    Tendsto (fun r : ℝ => r^2 * (3/5 * level r 8 1)) atTop (𝓝 (3*π^2/20)) := by
  have h := (scaled_level_limit (show (0:ℝ) < 8 by norm_num) 1).const_mul (3/5)
  norm_num at h
  rw [show 3*π^2/20 = 3/5*(π/2)^2 by ring]
  exact h.congr' (Eventually.of_forall fun _ => by ring)

theorem second_limit :
    Tendsto (fun r : ℝ => r^2 * (3/5 * level r 8 2)) atTop (𝓝 (3*π^2/5)) := by
  have h := (scaled_level_limit (show (0:ℝ) < 8 by norm_num) 2).const_mul (3/5)
  norm_num at h
  rw [show 3*π^2/5 = 3/5*π^2 by ring]
  exact h.congr' (Eventually.of_forall fun _ => by ring)

/-- The liminf bounds from both Robin frequencies, with the first
cosine upper bound and the resulting spectral gap. In particular the
second-level and odd bounds hold uniformly for all small h. -/
theorem uniform_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ h : H, small h →
      3*π^2/20-ε ≤ r^2 * firstLoss (2*r) h ∧
      firstLoss (2*r) h ≤ 3/4 * (π/(2*r))^2 ∧
      (∀ f : Signal (2*r), Principal h f →
        0 < 2 * firstLoss (2*r) h ∧ 2 * firstLoss (2*r) h ≤ secondLoss h f ∧
          3*π^2/5-ε ≤ r^2 * secondLoss h f) ∧
      (∀ u, Window (-r) r u → (∀ᵐ x, u (-x) = -u x) →
        (3*π^2/5-ε) * sqNorm u ≤ r^2 * loss h u) := by
  have hπ := sq_pos_of_pos pi_pos
  filter_upwards [eventually_ge_atTop (100:ℝ),
    first_limit.eventually (lt_mem_nhds (sub_lt_self _ hε)),
    second_limit.eventually (lt_mem_nhds (sub_lt_self _ hε)),
    second_limit.eventually (lt_mem_nhds (by linarith : 3*π^2/8 < 3*π^2/5))]
    with r hr h₁ h₂ h₃ h hh
  have hL : long (2*r) := by unfold long; linarith
  have hp : 0 < r := by linarith
  have hi := first_bound hL.pos hh
  rw [show 2*r/2 = r by ring] at hi
  have hf := hh.first_level hL
  refine ⟨h₁.le.trans (mul_le_mul_of_nonneg_left hi (sq_nonneg _)),hf.2,?_,?_⟩
  · intro f hF
    have hu := second_bound hL hh hF
    rw [show 2*r/2 = r by ring] at hu
    refine ⟨mul_pos zero_lt_two hf.1,le_trans ?_ hu,
      h₂.le.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))⟩
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    apply le_trans _ h₃.le
    have he : r^2 * (2 * (3/4 * (π/(2*r))^2)) = 3*π^2/8 := by field_simp; ring
    rw [← he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf.2 zero_le_two) (sq_nonneg _)
  intro u hu ho
  have hl := mul_le_mul_of_nonneg_right h₂.le (sqNorm_nonneg u)
  rw [mul_assoc] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (odd_bound hp hh hu ho) (sq_nonneg _))

end HeineShephard.Spectral.Robin
