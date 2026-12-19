module

public import HeineShephard.Spectral.Normalization

/-! Uniform second-order control of the normalized objective. The
linear terms cancel in centered second differences. -/

@[expose] public section
noncomputable section

namespace HeineShephard.Spectral

variable {L : ℝ} {h k : H} {f : Signal L}

theorem Principal.tangent_cross (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : large L) (hh : ‖h‖ ≤ 4/L) (hk : ‖k‖ ≤ 4/L) :
    |(mass k - mass h) * tangent h (k-h) f| ≤ 1280128 * gap L * ‖k-h‖^2 := by
  rw [abs_mul]
  apply (mul_le_mul (mass_diff_bound hh hk) (hf.tangent_norm s b hL hh _)
    (abs_nonneg _) (by have := hL.pos; positivity)).trans
  rw [gap]
  exact le_of_eq (by ring)

theorem Principal.objective_tangent (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : large L) (hh : ‖h‖ ≤ 4/L) (hk : ‖k‖ ≤ 4/L) :
    |objective L k - objective L h - tangent h (k-h) f + 2 * ‖k-h‖^2| ≤
      10^18 * gap L * ‖k-h‖^2 := by
  have hx := hf.peak_tangent s b hL.long (hL.extend hh) (hL.extend hk).small
  have hy : |(2 * mass k - objective L h) * ‖k-h‖^2| ≤ 72 * gap L * ‖k-h‖^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖k-h‖)]
    exact mul_le_mul_of_nonneg_right (mass_diff_objective s b hL hh hk) (sq_nonneg _)
  have hz := hf.tangent_cross s b hL hh hk
  apply (le_mul_of_one_le_left (abs_nonneg _) (mass_ge k)).trans
  rw [← abs_of_pos (mass_pos k),← abs_mul,tangent_eq]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  linarith only [hx,hy,hz,mul_nonneg hL.long.gap_pos.le (sq_nonneg ‖k-h‖)]

theorem objective_tangent (s : SymbolLaws) (b : BaseTransform)
    (hL : large L) (hh : ‖h‖ ≤ 4/L) :
    ∃ D : H → ℝ, (∀ d, D (-d) = -D d) ∧ ∀ k : H, ‖k‖ ≤ 4/L →
      |objective L k - objective L h - D (k-h) + 2 * ‖k-h‖^2| ≤
        10^18 * gap L * ‖k-h‖^2 := by
  obtain ⟨f,hf⟩ := principal_exists s b hL.long (hL.extend hh).small
  exact ⟨fun d => tangent h d f,fun d => tangent_neg h d f,
    fun _ hk => hf.objective_tangent s b hL hh hk⟩

end HeineShephard.Spectral
