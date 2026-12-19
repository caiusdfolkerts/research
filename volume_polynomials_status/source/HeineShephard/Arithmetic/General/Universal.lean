module

public import HeineShephard.Arithmetic.General.Automata
public import HeineShephard.Arithmetic.Automata

/-!
# The six-state source forwarded through (6.3) and (6.4)

The cutpoint is 1/2. The initial and terminal data are fixed, and all four
positive stochastic matrices are primitive recursive functions of the
universal program. The resulting 17-body construction uses the same
general reduction as every other input.
-/

@[expose] public section
noncomputable section
open VolumePolynomials MatrixMortality.Undecidability
open MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General.Printed

/-- The probability automaton, encoded jointly for all universal programs. -/
theorem source_code : ∃ f : Six.Program → Program 1 4, Primrec f ∧
    ∀ e, transition (f e) = Six.transition e ∧ initial (f e) = Six.initial ∧
      terminal (f e) = Six.terminal ∧ cut (f e) = 1/2 := by
  classical
  choose T hT hT' using Six.transition_primrec
  have hm : Primrec (fun e a i j => T a i j e) := by
    apply MatrixMortality.Primrec.fin_function
    intro a
    apply MatrixMortality.Primrec.fin_function
    intro i
    exact MatrixMortality.Primrec.fin_function (hT a i)
  choose c hc using RationalCode.eval_surjective
  let x := (fun i => c (Six.initial i),fun i => c (Six.terminal i),c (1/2))
  exact ⟨fun e => (fun a i j => T a i j e,x),hm.pair (Primrec.const x),
    fun e => ⟨funext fun a => Matrix.ext fun i j => hT' a i j e,
      funext fun _ => hc _,funext fun _ => hc _,hc _⟩⟩

def machine : Six.Program → Program 1 4 := Classical.choose source_code

theorem machine_primrec : Primrec machine := (Classical.choose_spec source_code).1

theorem machine_eq (e : Six.Program) :
    transition (machine e) = Six.transition e ∧ initial (machine e) = Six.initial ∧
      terminal (machine e) = Six.terminal ∧ cut (machine e) = 1/2 :=
  (Classical.choose_spec source_code).2 e

theorem machine_positive (e : Six.Program) : Positive (machine e) := by
  obtain ⟨hP,hx,hf,hc⟩ := machine_eq e
  have hi (i : Fin 6) : 0 < Six.initial i :=
    lt_of_lt_of_le (by norm_num) (Six.initial_bounds i).1
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [hP]
    exact fun a i j => lt_of_lt_of_le (by norm_num) (Six.transition_range e a i j).1
  · rw [hP]; exact Six.transition_sum e
  · rw [hx]; exact fun i => (hi i).le
  · rw [hx]; exact Six.initial_sum
  · rw [hx]; exact hi
  · rw [hf]; exact Six.terminal_range
  · rw [hc]; norm_num

theorem machine_accept (e : Six.Program) (w : Six.Word) :
    Accept (machine e) w ↔ Six.accepted e w := by
  obtain ⟨hP,hx,hf,hc⟩ := machine_eq e
  rw [Accept,value,hP,hx,hf,hc]
  rfl

theorem machine_promise (e : Six.Program) : Promise (machine e) := by
  rintro ⟨w,hw⟩
  cases w with
  | nil => exact Or.inl hw
  | cons a w =>
    refine Or.inr ⟨a,w,?_,hw⟩
    intro ha
    have he : a = 1 := Fin.ext ha
    apply (Six.accepted_prefix e _ ((machine_accept e _).mp hw)).2
    exact congrArg some he

theorem machine_nonconstant (e : Six.Program) : ¬ConstantCut (machine e) := by
  intro h
  have ht : test (machine e) [] = 0 := by
    simp [test,dotProduct,show ∀ i, deficit (machine e) i = 0 from h]
  obtain ⟨hP,hx,hf,hc⟩ := machine_eq e
  rw [test_eq _ (machine_positive e).toStochastic, value,hP,hx,hf,hc] at ht
  change 1/2 - Six.probability e [] = 0 at ht
  rw [Six.probability_eq] at ht
  linarith [div_pos (Six.empty_rejected e) (mul_pos (by norm_num : (0:ℚ)<2) Six.bound_positive)]

theorem machine_proper (e : Six.Program) : Proper (machine e) :=
  ⟨(machine_positive e).toStochastic,machine_promise e,machine_nonconstant e⟩

theorem machine_empty (e : Six.Program) : Empty (machine e) ↔ ¬ CodeHalts e := by
  simp only [empty_iff,machine_accept,Six.halting_iff_nonempty]

theorem machine_cubic (e : Six.Program) :
    realArray (polynomial (machine e)) ∈ VolumeLocus 17 3 ↔ ¬ CodeHalts e := by
  let _ := machine_proper e
  exact (polynomial_iff _).trans (machine_empty e)

/-- Already strictly positive and nonconstant. Both exceptional branches
of the procedure disappear, including on halting programs. -/
theorem algorithm_machine (e : Six.Program) :
    algorithm (machine e) = polynomial (machine e) := by
  rw [algorithm,ready_unchanged (machine_positive e).strict,result,
    ite_eq_right (machine_nonconstant e)]

theorem emit_reduction {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ∃ emit : Six.Program → ArrayCode n d, Primrec emit ∧
      ∀ e, Realizable (emit e) ↔ ¬ CodeHalts e := by
  obtain ⟨emit,he,hc⟩ := reduction (s := 4) (m := 6) (by decide) (by decide) hn hd
  exact ⟨emit ∘ machine,he.comp machine_primrec,fun e =>
    (hc (machine e) (machine_positive e).toStochastic (machine_promise e)).trans
      (machine_empty e)⟩

theorem nonhalting_reduction {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    (fun e => ¬ CodeHalts e) ≤₀ (fun c : ArrayCode n d => Realizable c) := by
  obtain ⟨emit,he,hc⟩ := emit_reduction hn hd
  exact ⟨emit,he.to_comp,fun e => (hc e).symm⟩

theorem coRE_complete {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    Completeness.CoREComplete (fun c : ArrayCode n d => Realizable c) :=
  Completeness.complete_of_nonhalting_reduction
    (CoRE.realization_complement_re n d (by omega)) (nonhalting_reduction hn hd)

end HeineShephard.Arithmetic.General.Printed
