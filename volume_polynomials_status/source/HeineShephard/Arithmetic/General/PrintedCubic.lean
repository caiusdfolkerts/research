module

public import HeineShephard.Arithmetic.General.Dilation

/-!
# The cubic of the manuscript in the original normalization

The polynomial is the substitution into the two copies of the positive
states K, with the reference segments of (6.4) fixed. The identity of
evaluations is valid on every real vector, even if the substituted
coordinates are negative.
-/

@[expose] public section
noncomputable section
open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General.Printed

variable {s m : ℕ}

def polynomial (e : Program s m) : RationalArray (size s m) 3 :=
  stretch (variableScale e ∘ coordinates) (base e)

theorem polynomial_primrec (β : MultiIndex (size s m) 3) :
    RationalPrimrec (fun e : Program s m => polynomial e β) :=
  stretch_primrec (v := fun e => variableScale e ∘ coordinates)
    (fun i => variableScale_primrec (coordinates i)) base_primrec β

theorem polynomial_cast (e : Program s m) :
    realArray (polynomial e) = stretch (z e ∘ coordinates) (realArray (base e)) :=
  stretch_cast _ _

theorem polynomial_iff (e : Program s m) [Proper e] :
    realArray (polynomial e) ∈ VolumeLocus (size s m) 3 ↔ Empty e := by
  rw [polynomial_cast,stretch_iff (v := z e ∘ coordinates) (fun i => z_pos e (coordinates i))]
  exact direct_cubic_iff e

theorem polynomial_squarefree (e : Program s m) [Proper e] :
    SquarefreeAt ((coordinates (s := s) (m := m)).symm .I) (realArray (polynomial e)) := by
  rw [polynomial_cast,base_cast]
  exact stretch_squarefree (Diagram.squarefree (target_symm (Virtual.valid e)) coordinates)

theorem reference_volume (e : Program s m) [Proper e] :
    Realizes (bodies e ∘ coordinates) (cubic coordinates (bodyTable (bodies e))) :=
  body_cubic coordinates _

theorem substitution (e : Program s m) [Proper e] (h : StrictRow e)
    (t : Variables s m → ℝ) :
    evaluate (realArray (polynomial e)) (t ∘ coordinates) =
      evaluate (cubic coordinates (bodyTable (bodies e))) (substitute e t ∘ coordinates) := by
  rw [polynomial_cast,evaluate_stretch,body_polynomial e h,evaluate_stretch]
  have hh := polynomial_substitution e (fun i => z e i * t i)
  rw [substitute_scale] at hh
  exact hh

/-- On every proper strictly positive instance, ordinary polynomial
realization, existence of an actual body with the signed support function,
and rejection of all finite words are equivalent. -/
theorem cubic_convex_iff (e : Program s m) [Proper e] (h : StrictRow e) :
    realArray (polynomial e) ∈ VolumeLocus (size s m) 3 ↔
      ∃ D : K2, ∀ l : L2, VolumePolynomials.BodySupport.support D l = ∑ i,
        ((cut e : ℝ) - (terminal e i : ℝ)) * VolumePolynomials.BodySupport.support (K e i) l :=
  (polynomial_iff e).trans (convex_deficit e h).symm

/-- The printed construction has just one exceptional branch. When all
the deficit entries vanish, the output is zero. -/
def result (e : Program s m) : RationalArray (size s m) 3 :=
  if ConstantCut e then 0 else polynomial e

theorem result_primrec (β : MultiIndex (size s m) 3) :
    RationalPrimrec (fun e : Program s m => result e β) := by
  simp only [result,ite_apply]
  exact Six.rational_ite constant_primrec (const _) (polynomial_primrec β)

theorem result_iff (e : Program s m) (h : Stochastic e) (hp : Promise e) :
    realArray (result e) ∈ VolumeLocus (size s m) 3 ↔ Empty e := by
  rw [result]
  split
  · rename_i hz
    simpa only [direct,ite_eq_left hz] using direct_iff e h hp
  · rename_i hn
    let _ : Proper e := ⟨h,hp,hn⟩
    exact polynomial_iff e

theorem result_squarefree (e : Program s m) (h : Stochastic e) (hp : Promise e) :
    SquarefreeAt ((coordinates (s := s) (m := m)).symm .I) (realArray (result e)) := by
  rw [result]
  split
  · intro β hz
    simp [realArray] at hz
  · rename_i hn
    let _ : Proper e := ⟨h,hp,hn⟩
    exact polynomial_squarefree e

end HeineShephard.Arithmetic.General.Printed
