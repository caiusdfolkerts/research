module

public import HeineShephard.Arithmetic.General.PrintedCubic

/-!
# Total procedure including both exceptional cases

A strictly positive initial row is left unchanged. Otherwise the conjugation
and common affine normalization are used first. The identically zero deficit
is recognized exactly and emits the zero polynomial. No language test, slope
test or realizability oracle occurs in the emission algorithm.
-/

@[expose] public section
noncomputable section
open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General.Printed

variable {s m : ℕ}

def ready (e : Input s m) : Input s m :=
  if ∀ i, 0 < initial e i then e else prepare e

theorem ready_primrec : Primrec (ready (s := s) (m := m)) :=
  Primrec.ite (Six.finite_all fun i => Six.rational_pos (initial_primrec i))
    Primrec.id prepare_primrec

theorem ready_unchanged {e : Input s m} (h : ∀ i, 0 < initial e i) : ready e = e :=
  ite_eq_left h

section Preparation

variable {e : Input s m} [NeZero m]

theorem ready_stochastic (h : Stochastic e) : Stochastic (ready e) := by
  rw [ready]
  split
  · exact h
  · exact (prepare_positive h).toStochastic

theorem ready_accept (h : Stochastic e) (w : List (Fin s)) :
    Accept (ready e) w ↔ Accept e w := by
  rw [ready]
  split
  · rfl
  · exact prepare_accept h _

theorem ready_promise (h : Stochastic e) : Promise (ready e) ↔ Promise e := by
  simp only [Promise,ready_accept h]

theorem ready_empty (h : Stochastic e) : Empty (ready e) ↔ Empty e := by
  simp only [empty_iff,ready_accept h]

theorem ready_constant (e : Input s m) : ConstantCut (ready e) ↔ ConstantCut e := by
  rw [ready]
  split
  · rfl
  · exact prepare_constant e

end Preparation

theorem ready_strict {e : Program s m} (h : Stochastic e) : StrictRow (ready e) := by
  rw [ready]
  split
  · rename_i h'
    exact ⟨h,h'⟩
  · exact of_positive _ (prepare_positive h)

theorem ready_proper (e : Program s m) [h : Proper e] : Proper (ready e) :=
  ⟨ready_stochastic h.stochastic,(ready_promise h.stochastic).mpr h.promise,
    fun hz => h.nonconstant ((ready_constant e).mp hz)⟩

def algorithm (e : Program s m) : RationalArray (size s m) 3 := result (ready e)

theorem algorithm_primrec (β : MultiIndex (size s m) 3) :
    RationalPrimrec (fun e : Program s m => algorithm e β) :=
  (result_primrec β).comp ready_primrec

theorem algorithm_zero {e : Program s m} (hz : ConstantCut e) : algorithm e = 0 := by
  rw [algorithm,result,ite_eq_left ((ready_constant e).mpr hz)]

theorem algorithm_substitution (e : Program s m) [h : Proper e] (t : Variables s m → ℝ) :
    let _ := ready_proper e
    evaluate (realArray (algorithm e)) (t ∘ coordinates) =
      evaluate (cubic coordinates (bodyTable (bodies (ready e))))
        (substitute (ready e) t ∘ coordinates) := by
  let _ := ready_proper e
  rw [algorithm,result,ite_eq_right (ready_proper e).nonconstant]
  exact substitution (ready e) (ready_strict h.stochastic) _

theorem algorithm_iff (e : Program s m) (h : Stochastic e) (hp : Promise e) :
    realArray (algorithm e) ∈ VolumeLocus (size s m) 3 ↔ Empty e :=
  (result_iff _ (ready_stochastic h) ((ready_promise h).mpr hp)).trans (ready_empty h)

/-- The literal rational cubic in the exact input and output encodings. -/
theorem emission :
    ∃ emit : Program s m → ArrayCode (size s m) 3, Primrec emit ∧
      (∀ e, rationalDecode (emit e) = algorithm e) ∧
      ∀ e, Stochastic e → Promise e → (Realizable (emit e) ↔ Empty e) := by
  obtain ⟨emit,he,hc⟩ := output_program (algorithm_primrec (s := s) (m := m))
  refine ⟨emit,he,hc,?_⟩
  intro e h hp
  change realArray (rationalDecode (emit e)) ∈ _ ↔ _
  rw [hc]
  exact algorithm_iff e h hp

end HeineShephard.Arithmetic.General.Printed
