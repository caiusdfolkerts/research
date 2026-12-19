module

public import HeineShephard.Arithmetic.General.Presentation
public import HeineShephard.Arithmetic.General.Directions

/-!
# The positive probability row in (6.3)

The contraction parameter is rational, primitive recursive and small enough
for both the pair calculation and strict positivity of the corrected row.
The automaton with the new initial row is emitted in the same code space.
-/

@[expose] public section
noncomputable section
open Matrix MixedVolume MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General.Printed

variable {s m : ℕ} (e : Program s m)

theorem small : r s * ((m:ℝ)+2) * (rho e : ℝ) ≤ 1/4 := by
  rw [rho,Rat.cast_mul,qQ_cast,mul_comm (q s),← contraction s m]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (epsilon_le e)) (q_pos s).le)
    (mul_nonneg (r_pos s).le (by positivity))

theorem rho_lt : rho e < 1 := by
  have h : (rho e : ℝ) < 1 :=
    (le_mul_of_one_le_left (Rat.cast_pos.mpr (rho_pos e)).le (by linarith [r_ge s] :
      1 ≤ r s)).trans_lt (rho_contract e)
  exact_mod_cast h

theorem rho_lt_entry (i : State m) (h : 0 < initial e i) : rho e < initial e i := by
  have h1 := inv_le_total e i
  rw [abs_of_pos (one_div_pos.mpr h)] at h1
  have h2 : 1 / initial e i < 1 + total e := by linarith
  rw [div_lt_iff₀ h] at h2
  have hd : qQ s * delta s m < 1 := by
    have h' : q s * (delta s m : ℝ) < 1 :=
      (le_mul_of_one_le_left (mul_pos (q_pos s) (delta_real _ _)).le
        (by linarith [r_ge s] : 1 ≤ r s)).trans_lt (by rw [← mul_assoc]; exact rate_lt s m)
    rw [← qQ_cast] at h'
    exact_mod_cast h'
  rw [rho,epsilon,← mul_div_assoc,
    div_lt_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (total_nonneg e)),mul_comm (initial e i)]
  exact hd.trans h2

/-- The initial row p = (p* − ρp*P₂)/(1−ρ). -/
def p (i : State m) : ℚ :=
  (initial e i - rho e * (initial e ᵥ* transition e 1) i) / (1 - rho e)

theorem p_sum (h : Stochastic e) : ∑ i, p e i = 1 := by
  simp only [p,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,
    Smoothing.sum_step e h,h.prob,mul_one,div_self (sub_pos.mpr (rho_lt e)).ne']

/-- Only the initial row must be strictly positive in (6.3). The
terminal column may include endpoints, or arbitrary rational values. -/
structure StrictRow : Prop extends Stochastic e where
  strict : ∀ i, 0 < initial e i

theorem of_positive (h : Positive e) : StrictRow e := ⟨h.toStochastic,h.strict⟩

theorem p_pos (h : StrictRow e) (i : State m) : 0 < p e i := by
  have hp : (initial e ᵥ* transition e 1) i ≤ 1 := by
    rw [← h.prob,← Smoothing.sum_step e h.toStochastic 1]
    exact Finset.single_le_sum (f := initial e ᵥ* transition e 1)
      (fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (h.nonneg k) (h.positive 1 k j).le)
      (Finset.mem_univ i)
  exact div_pos (sub_pos.mpr ((mul_le_of_le_one_right (rho_pos e).le hp).trans_lt
    (rho_lt_entry e i (h.strict i)))) (sub_pos.mpr (rho_lt e))

theorem rho_primrec : RationalPrimrec (rho (s := s) (m := m)) :=
  (const _).mul epsilon_primrec

theorem p_primrec (i : State m) : RationalPrimrec (fun e : Program s m => p e i) :=
  ((initial_primrec i).sub (rho_primrec.mul
    (finite_sum fun j => (initial_primrec j).mul (transition_primrec 1 j i)))).div
    ((const 1).sub rho_primrec)

theorem p_code : ∃ f : Program s m → State m → RationalCode.Code,
    Primrec f ∧ ∀ e i, RationalCode.eval (f e i) = p e i :=
  finite_output p_primrec

def normalizedCode : Program s m :=
  (e.1,Classical.choose p_code e,e.2.2)

theorem normalized_primrec : Primrec (normalizedCode (s := s) (m := m)) :=
  Primrec.fst.pair ((Classical.choose_spec p_code).1.pair (Primrec.snd.comp Primrec.snd))

theorem normalized_initial : initial (normalizedCode e) = p e :=
  funext ((Classical.choose_spec p_code).2 e)

theorem normalized_transition : transition (normalizedCode e) = transition e := rfl

theorem normalized_strict (h : StrictRow e) : StrictRow (normalizedCode e) := by
  refine ⟨⟨h.positive,h.rows,?_,?_⟩,?_⟩
  · rw [normalized_initial]
    exact fun i => (p_pos e h i).le
  · rw [normalized_initial]
    exact p_sum e h.toStochastic
  · rw [normalized_initial]
    exact p_pos e h

theorem normalized_positive (h : Positive e) : Positive (normalizedCode e) :=
  let hh := normalized_strict e (of_positive e h)
  ⟨hh.toStochastic,hh.strict,h.output,h.range⟩

/-- The common factor between the reduced representation and the
normalization using the generator (2,r) and the row p. -/
def factor : ℚ := rQ s / (1 - rho e)

theorem factor_pos : 0 < factor e := div_pos (rQ_pos s) (sub_pos.mpr (rho_lt e))

theorem factor_primrec : RationalPrimrec (factor (s := s) (m := m)) :=
  (const _).div ((const 1).sub rho_primrec)

end HeineShephard.Arithmetic.General.Printed
