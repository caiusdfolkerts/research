module

public import HeineShephard.Operator.RobinOperator

/-! # Orthogonality and simplicity of the comparison modes in L² -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped RealInnerProductSpace Topology

namespace HeineShephard.Spectral.Robin

def greenLevel (r s : ℝ) (j : ℕ) := 1-s^2*level r s j

theorem mode_window (r s : ℝ) (j : ℕ) : Window (-r) r (mode r s (frequency r s j)) :=
  truncate_window (continuous_iff_continuousAt.mpr fun x =>
    (wave_derivatives r s _ x).1.continuousAt) _ _

def vector (r s : ℝ) (j : ℕ) : Space r := (mode_window r s j).wrap

variable {r s t : ℝ} {i j : ℕ} {x : Space r}

theorem greenLevel_positive (r s : ℝ) (j : ℕ) : 0 < greenLevel r s j := by
  have h : greenLevel r s j = (1+s^2*(frequency r s j)^2)⁻¹ := by
    unfold greenLevel level symbolValue
    field_simp
    ring
  rw [h]
  positivity

theorem greenLevel_antitone (hr : 0 < r) (hs : 0 < s) : StrictAnti (greenLevel r s) :=
  fun _ _ h => sub_lt_sub_left
    (mul_lt_mul_of_pos_left (level_strictMono hr hs h) (sq_pos_of_pos hs)) 1

theorem vector_ae (r s : ℝ) (j : ℕ) :
    (vector r s j).val =ᵐ[volume] mode r s (frequency r s j) :=
  (mode_window r s j).coe_wrap

theorem vector_nonzero (hr : 0 < r) (hs : 0 < s) (hj : 0 < j) : vector r s j ≠ 0 := by
  have h := (frequency_mode hr hs hj).nonzero
  rw [← ae_sqNorm (vector_ae r s j),Band.norm_sq] at h
  intro hz
  simp [hz] at h

theorem vector_eq (hr : 0 < r) (hs : 0 < s) (hj : 0 < j) :
    operator r s (vector r s j) = greenLevel r s j • vector r s j := by
  have he := vector_ae r s j
  have ht := frequency_mode hr hs hj
  apply (operator_eq_iff _).mpr
  filter_upwards [(equation_iff hs ht.window).mp ht.equation,he] with x hx hy hm
  have h := response_congr (r := r) (he.mono fun _ h _ => h) s hm
  exact h.trans ((hx hm).trans (congrArg (greenLevel r s j * ·) hy.symm))

theorem vector_orthogonal (hr : 0 < r) (hs : 0 < s) (hi : 0 < i) (hj : 0 < j)
    (hne : i ≠ j) : ⟪vector r s i,vector r s j⟫ = 0 := by
  have h := symmetric s (vector r s i) (vector r s j)
  rw [vector_eq hr hs hi,vector_eq hr hs hj,real_inner_smul_left (vector r s i) (vector r s j) (greenLevel r s i),
    real_inner_smul_right (vector r s i) (vector r s j) (greenLevel r s j)] at h
  have h₀ : greenLevel r s i ≠ greenLevel r s j := (greenLevel_antitone hr hs).injective.ne hne
  exact (mul_eq_zero.mp (show (greenLevel r s i-greenLevel r s j) *
    ⟪vector r s i,vector r s j⟫ = 0 by rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr h₀)

theorem operator_eigen (hr : 0 < r) (hs : 0 < s) (hx : x ≠ 0) (he : operator r s x = t • x) :
    ∃ j : ℕ, 0 < j ∧ t = greenLevel r s j ∧ ∃ c : ℝ, c ≠ 0 ∧ x = c • vector r s j := by
  have ht : Eigen r s ((1-t)/s^2) x.val := by
    refine ⟨x.window,?_,(equation_iff hs x.window).mpr ?_⟩
    · rw [Band.norm_sq]
      positivity
    rw [mul_div_cancel₀ _ (by positivity : s^2 ≠ 0),sub_sub_cancel]
    exact (operator_eq_iff x).mp he
  obtain ⟨j,hj,ht',c,hc,h⟩ := ht.enumerate hr hs
  refine ⟨j,hj,?_,c,hc,?_⟩
  · rw [greenLevel,← ht',mul_div_cancel₀ _ (by positivity : s^2 ≠ 0),sub_sub_cancel]
  apply Band.ext
  have h₁ : (c • vector r s j : Space r).val =ᵐ[volume] c • ((vector r s j).val : ℝ → ℝ) :=
    Lp.coeFn_smul _ _
  filter_upwards [h,h₁,vector_ae r s j] with y hy hu hv
  rw [hy,hu]
  simp only [Pi.smul_apply,hv]

end HeineShephard.Spectral.Robin
