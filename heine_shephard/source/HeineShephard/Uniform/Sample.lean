module

public import HeineShephard.Uniform.GridVolume
public import HeineShephard.Uniform.Vertices

/-!
# A total uniform approximation to hull volume

The only unbounded search used here selects the first grid with the required
gap between its upper and lower sums. Termination holds on every input list,
including malformed words and lower dimensional hulls.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Uniform

open MixedVolume Represented VolumePolynomials
open RationalElimination RationalHulls RationalCoefficientNets

def verticesOf (d : ℕ) (L : List (List ℚ)) := L.map (read d 0)

def box (outer : Bool) (d : ℕ) (L : List (List ℚ)) (k : ℕ) : ℚ :=
  let V := verticesOf d L
  if outer then upperVolume (hullHalfspaces V.get) (integerRadius V) k
  else lowerVolume (hullHalfspaces V.get) (integerRadius V) k

variable {α : Type} [Representation α]

@[fun_prop] theorem effective_box (outer : Bool) {d k : α → ℕ} {L : α → List (List ℚ)}
    (hd : Effective d) (hk : Effective k) (hL : Effective L) :
    Effective (fun x => box outer (d x) (L x) (k x)) := by
  have hr : Primitive (fun p : ℕ × List (List ℚ) => radius p.1 p.2) := by fun_prop
  have hp : Primitive (fun p : ℕ × List (List ℚ) × ℕ × ℕ =>
      volumeSum p.1 outer (halfspaces p.1 p.2.1) p.2.2.1 p.2.2.2) := by fun_prop
  have hR := Effective.ceil.comp (hr.effective.comp (hd.pair hL))
  apply (hp.effective.comp (hd.pair (hL.pair (hR.pair hk)))).of_eq
  intro x
  rw [volumeSum_eq, halfspaces_eq, EliminationCorrectness.hullHalfspaces_pack,
    GridCorrectness.boxVolume_pack, radius_eq]
  rfl

def sample (d : ℕ) (L : List (List ℚ)) (k : ℕ) : ℚ :=
  approximateHullVolume (verticesOf d L) (samplingTolerance k) (samplingTolerance_pos k)

theorem effective_sample_program :
    Effective (fun p : ℕ × List (List ℚ) × ℕ => sample p.1 p.2.1 p.2.2) := by
  let P : (ℕ × List (List ℚ) × ℕ) × ℕ → Prop := fun p =>
    box true p.1.1 p.1.2.1 p.2 - box false p.1.1 p.1.2.1 p.2 < samplingTolerance p.1.2.2
  have hp : EffectivePred P := by
    unfold P samplingTolerance
    fun_prop
  have he (p : ℕ × List (List ℚ) × ℕ) : ∃ j, P (p, j) :=
    exists_gap_lt (hullHalfspaces (verticesOf p.1 p.2.1).get)
      (integerRadius (verticesOf p.1 p.2.1))
      (by rw [halfspaces_solution_eq_hull]; exact hull_subset_ambient _)
      (samplingTolerance p.2.2) (samplingTolerance_pos p.2.2)
  have h := effective_box false Effective.fst (Effective.find hp he) (Effective.fst.comp Effective.snd)
  exact h.of_eq fun p => rfl

@[fun_prop] theorem effective_sample {d k : α → ℕ} {L : α → List (List ℚ)}
    (hd : Effective d) (hk : Effective k) (hL : Effective L) :
    Effective (fun x => sample (d x) (L x) (k x)) :=
  effective_sample_program.comp (hd.pair (hL.pair hk))

theorem sample_ofFn {d : ℕ} (L : List (Fin d → ℚ)) (k : ℕ) :
    sample d (L.map List.ofFn) k =
      approximateHullVolume L (samplingTolerance k) (samplingTolerance_pos k) := by
  simp [sample, verticesOf, List.map_map, Function.comp_def]

end HeineShephard.Uniform
