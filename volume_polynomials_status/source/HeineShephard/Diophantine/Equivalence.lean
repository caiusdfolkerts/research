module

public import HeineShephard.Diophantine.DPRM
public import HeineShephard.Arithmetic.Reduction

/-! # Rational nonrealizability and Hilbert's tenth problem

Both directions use computable many-one reductions. The number of
variables of the Diophantine input is unbounded. The arity and degree
of the volume polynomial are fixed separately for each equivalence.
-/

public section

namespace HeineShephard
open MixedVolume CoefficientCoding MatrixMortality.Undecidability

variable {n d : ℕ}

/-- Since rational nonrealizability is r.e., its instances reduce to
integer solvability even below the hardness threshold. -/
theorem nonrealizability_to_hilbert (n : ℕ) (hd : 0 < d) :
    (fun c : ArrayCode n d => ¬Realizable c) ≤₀ Hilbert.Solvable := by
  let S : Set (ArrayCode n d) := {c | ¬Realizable c}
  have hs : REPred (· ∈ S) := CoRE.realization_complement_re n d hd
  have h : REPred (· ∈ toNat S) := REPred.of_manyOneReducible toNat_manyOneReducible hs
  exact manyOneReducible_toNat.trans (Hilbert.solvable_hard h)

/-- For fixed n ≥ 17, d ≥ 3, a single equation over the integers reduces
to nonrealizability of one ordinary rational coefficient array. -/
theorem hilbert_to_nonrealizability (hn : 17 ≤ n) (hd : 3 ≤ d) :
    Hilbert.Solvable ≤₀ (fun c : ArrayCode n d => ¬Realizable c) := by
  obtain ⟨f, hf, he⟩ := Arithmetic.emit_reduction hn hd
  have he' : CodeHalts ≤₀ (fun c : ArrayCode n d => ¬Realizable c) :=
    ⟨f, hf.to_comp, fun e => (not_not (a := CodeHalts e)).symm.trans (not_congr (he e)).symm⟩
  exact (Completeness.re_reduces_halting Hilbert.solvable_re).trans he'

theorem hilbert_equivalence (hn : 17 ≤ n) (hd : 3 ≤ d) :
    (Hilbert.Solvable ≤₀ (fun c : ArrayCode n d => ¬Realizable c)) ∧
    ((fun c : ArrayCode n d => ¬Realizable c) ≤₀ Hilbert.Solvable) :=
  ⟨hilbert_to_nonrealizability hn hd, nonrealizability_to_hilbert n (by omega)⟩

end HeineShephard
