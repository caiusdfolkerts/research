module

public import HeineShephard.Arithmetic.Promised

/-! # The probabilistic automata behind the reduction in §6.1

An explicit affine rescaling converts the signed test used in the
formal reduction to the strict cutpoint 1/2. All initial entries and
all matrix entries are positive, with a uniform lower bound. The
terminal column is fixed and lies strictly between zero and one. -/

@[expose] public section
noncomputable section
open Matrix MatrixMortality MatrixMortality.Undecidability MixedVolume

namespace HeineShephard.Arithmetic.Six

def terminal (i : State) := 1/2 - deficit i / (2 * bound)

def probability (e : Program) (w : Word) :=
  (initial ᵥ* wordProduct (transition e) w) ⬝ᵥ terminal

def accepted (e : Program) (w : Word) : Prop := 1/2 < probability e w

theorem bound_positive : 0 < bound := zero_lt_one.trans_le bound_one

theorem terminal_range (i : State) : 0 < terminal i ∧ terminal i < 1 := by
  have hp : 0 < 2 * bound := mul_pos (by norm_num) bound_positive
  have hi : |deficit i| < bound := by
    have hx := Finset.single_le_sum (f := fun j => |deficit j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    unfold bound
    linarith
  obtain ⟨ha,hb⟩ := abs_lt.mp hi
  have hx : deficit i / (2*bound) < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  have hy : -(1/2) < deficit i / (2*bound) := (lt_div_iff₀ hp).mpr (by linarith)
  unfold terminal
  constructor <;> linarith

theorem probability_eq (e : Program) (w : Word) :
    probability e w = 1/2 - test e w / (2 * bound) := by
  have hs := (prob_laws e w.reverse).1
  rw [prob,List.reverse_reverse] at hs
  simp only [probability,test,dotProduct,terminal,mul_sub,← mul_div_assoc,
    Finset.sum_sub_distrib,← Finset.sum_div]
  rw [← Finset.sum_mul,hs]
  ring

theorem accepted_iff (e : Program) (w : Word) : accepted e w ↔ test e w < 0 := by
  rw [accepted,probability_eq]
  have hp := mul_pos (by norm_num : (0:ℚ)<2) bound_positive
  have he : 1/2 < 1/2 - test e w / (2*bound) ↔ test e w / (2*bound) < 0 := by
    constructor <;> intro h <;> linarith
  rw [he,div_lt_iff₀ hp,zero_mul]

theorem accepted_prefix (e : Program) (w : Word) (hw : accepted e w) :
    w ≠ [] ∧ w.head? ≠ some (1:Letter) := by
  rw [accepted_iff] at hw
  cases w with
  | nil => exact False.elim (hw.not_ge (empty_rejected e).le)
  | cons a w =>
    refine ⟨by simp,?_⟩
    intro he
    have ha : a = 1 := Option.some.inj he
    subst a
    exact hw.not_ge (second_rejected e w)

theorem halting_iff_nonempty (e : Program) : CodeHalts e ↔ ∃ w, accepted e w := by
  simp only [accepted_iff,halts_iff]

theorem automata_to_volume (m k : ℕ) (e : Program) :
    realArray (output m k e) ∈ VolumePolynomials.VolumeLocus (17+m) (3+k) ↔
      ∀ w, probability e w ≤ 1/2 := by
  simp only [output_iff,halting_iff_nonempty,accepted,not_exists,not_lt]

theorem automata_nonempty_re :
    REPred (fun e => ∃ w, accepted e w) := by
  have hr : REPred CodeHalts := ComputablePred.halting_problem_re 0
  exact hr.of_eq halting_iff_nonempty

theorem automata_nonempty_hard {p : ℕ → Prop} (hp : REPred p) :
    p ≤₀ (fun e => ∃ w, accepted e w) := by
  obtain ⟨f,hf,he⟩ := Completeness.re_reduces_halting hp
  exact ⟨f,hf,fun n => (he n).trans (halting_iff_nonempty _)⟩

end HeineShephard.Arithmetic.Six
