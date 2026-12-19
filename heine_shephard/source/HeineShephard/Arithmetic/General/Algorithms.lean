module

public import HeineShephard.Arithmetic.General.SignLink
public import HeineShephard.Arithmetic.General.Universal

/-!
# Equality of the two rational algorithms

We apply the original rational change of basis to the table returned by
the sign transducer. The resulting array agrees coefficient by coefficient
with the primitive recursive solution of the width and mixed-area equations.
This remains true when the cutpoint language is nonempty.
-/

@[expose] public section
noncomputable section
open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding

namespace HeineShephard.Arithmetic.General.Printed

variable {s m : ℕ} (e : Program s m)

def pullRat (f : Variables s m → ℚ) : Variables s m → ℚ
  | .B i => ∑ u, basis e u i * f (.B u)
  | .C i => ∑ u, basis e u i * f (.C u)
  | .S a => f (.S a)
  | .I => f .I

def tableRat (B : Table (Variables s m) ℚ) : Table (Variables s m) ℚ :=
  fun i j k => pullRat e (fun a => pullRat e (fun b => pullRat e (B a b) k) j) i

def tableReal (B : Table (Variables s m) ℝ) : Table (Variables s m) ℝ :=
  fun i j k => pull e (fun a => pull e (fun b => pull e (B a b) k) j) i

theorem cast_pullRat {f : Variables s m → ℚ} {g : Variables s m → ℝ}
    (h : ∀ u, (f u : ℝ) = g u) (i : Variables s m) :
    (pullRat e f i : ℝ) = pull e g i := by
  cases i <;> simp only [pullRat,pull,linear,Rat.cast_sum,Rat.cast_mul,h]

theorem cast_tableRat {B : Table (Variables s m) ℚ} {U : Table (Variables s m) ℝ}
    (h : ∀ i j k, (B i j k : ℝ) = U i j k) (i j k : Variables s m) :
    (tableRat e B i j k : ℝ) = tableReal e U i j k :=
  cast_pullRat e (fun a => cast_pullRat e (fun b => cast_pullRat e (h a b) k) j) i

theorem eval_tableReal (B : Table (Variables s m) ℝ) (t : Variables s m → ℝ) :
    evaluate (cubic coordinates (tableReal e B)) (t ∘ coordinates) =
      evaluate (cubic coordinates B) (substitute e t ∘ coordinates) := by
  rw [evaluate_contract,evaluate_contract]
  simp only [← contract_pull]
  congr 1
  apply congrArg (contractSlot t)
  funext i
  simp only [pull_contract]
  rfl

/-- Direct sign-transducer computation of the ordinary cubic after
substitution in the two state copies, with all references fixed. -/
def tapePolynomial (h : StrictRow e) : RationalArray (size s m) 3 :=
  cubic coordinates (tableRat e (signDiagram e h).table)

section Exact

variable [Proper e]

theorem tape_evaluation (h : StrictRow e) (t : Variables s m → ℝ) :
    evaluate (realArray (tapePolynomial e h)) (t ∘ coordinates) =
      evaluate (cubic coordinates (bodyTable (bodies e))) (substitute e t ∘ coordinates) := by
  rw [tapePolynomial,cast_cubic _ _ _ (cast_tableRat e (sign_table e h)),eval_tableReal]

theorem tape_eq (h : StrictRow e) : tapePolynomial e h = polynomial e := by
  have he : realArray (tapePolynomial e h) = realArray (polynomial e) := by
    apply coefficients_eq_of_evaluate_nonneg
    intro t _
    have hh := (tape_evaluation e h (t ∘ coordinates.symm)).trans
      (substitution e h (t ∘ coordinates.symm)).symm
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using hh
  funext β
  exact Rat.cast_injective (α := ℝ) (congrFun he β)

theorem tape_iff (h : StrictRow e) :
    realArray (tapePolynomial e h) ∈ VolumeLocus (size s m) 3 ↔ Empty e := by
  rw [tape_eq,polynomial_iff]

end Exact

theorem algorithm_tapes [h : Proper e] :
    algorithm e = tapePolynomial (ready e) (ready_strict h.stochastic) := by
  let _ := ready_proper e
  rw [algorithm,result,ite_eq_right (ready_proper e).nonconstant,tape_eq]

/-- A single primitive recursive program emits exactly the sign-transducer
polynomial on the promised domain, with its exceptional zero branch. -/
theorem tape_emission :
    ∃ emit : Program s m → ArrayCode (size s m) 3, Primrec emit ∧
      (∀ x, ConstantCut x → rationalDecode (emit x) = 0) ∧
      (∀ x (hx : Proper x), rationalDecode (emit x) =
        tapePolynomial (ready x) (ready_strict hx.stochastic)) ∧
      ∀ x, Stochastic x → Promise x → (Realizable (emit x) ↔ Empty x) := by
  obtain ⟨emit,he,hc,hr⟩ := emission (s := s) (m := m)
  refine ⟨emit,he,fun x hx => (hc x).trans (algorithm_zero hx),?_,hr⟩
  intro x hx
  exact (hc x).trans (algorithm_tapes x)

theorem tape_machine (x : Six.Program) :
    algorithm (machine x) =
      tapePolynomial (machine x) (of_positive _ (machine_positive x)) := by
  let _ := machine_proper x
  rw [algorithm_machine,tape_eq]

end HeineShephard.Arithmetic.General.Printed
