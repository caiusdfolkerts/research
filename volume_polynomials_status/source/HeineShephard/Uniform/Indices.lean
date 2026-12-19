module

public import HeineShephard.Uniform.Lists
public import HeineShephard.Uniform.Interpolation

/-! # Indexing the coefficient space uniformly

A list of rationals represents the coordinates indexed by the base-(d+2)
exponent codes. Unused positions do not matter. Short lists are extended by
zero. Surjectivity below does not assume any bound on the input rationals.
-/

@[expose] public section

namespace HeineShephard.Uniform

open MixedVolume Represented UniformInterpolation VolumePolynomials
open VolumePolynomials.RationalCoefficientNets

/-- Enumerate exponent codes of homogeneous monomials of degree d. -/
def codes (n d : ℕ) : List ℕ :=
  ((powers n (List.range (d + 1))).filter fun w => w.sum = d).map (Nat.ofDigits (d + 2))

def coefficients (n d : ℕ) (l : List ℚ) (a : MultiIndex n d) : ℚ :=
  l.getD (coefficientCode a) 0

theorem coefficients_surjective (n d : ℕ) : Function.Surjective (coefficients n d) := by
  intro f
  let g := Function.extend (@coefficientCode n d) f (fun _ => 0)
  refine ⟨(List.range (interpolationSize n d)).map g, ?_⟩
  funext a
  simp only [coefficients, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (coefficientCode_lt a), Option.map_some, Option.getD_some]
  exact (coefficientCode_injective n d).extend_apply f _ a

/-- The program sums over exactly the multi-indices, once each. -/
theorem sum_codes {R : Type} [AddCommMonoid R] (n d : ℕ) (f : ℕ → R) :
    ((codes n d).map f).sum = ∑ a : MultiIndex n d, f (coefficientCode a) := by
  let L := fun _ : Fin n => List.finRange (d + 1)
  let P := fun v : Fin n → Fin (d + 1) => ∑ i, (v i : ℕ) = d
  let B := (RationalHulls.selections L).filter fun v => decide (P v)
  have hn : B.Nodup := by
    apply List.Nodup.filter
    rw [← GridCorrectness.selections_eq]
    exact GridCorrectness.nodup_selections L (fun _ => List.nodup_finRange _)
  have hb : ∀ v, v ∈ B.toFinset ↔ P v := by
    intro v
    simp [B, RationalHulls.mem_selections, L]
  let F := fun v : Fin n → Fin (d + 1) =>
    f (Nat.ofDigits (d + 2) (List.ofFn (fun i => (v i : ℕ))))
  calc
    _ = (B.map F).sum := by
      rw [codes, ← finRange_values (d + 1), powers_pack, List.filter_map]
      simp only [List.map_map, Function.comp_def, List.sum_ofFn]
      rfl
    _ = ∑ v ∈ B.toFinset, F v := (List.sum_toFinset F hn).symm
    _ = _ := Finset.sum_subtype B.toFinset hb F

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_codes {n d : α → ℕ} (hn : Primitive n) (hd : Primitive d) :
    Primitive (fun x => codes (n x) (d x)) := by
  unfold codes
  fun_prop

@[fun_prop] theorem primitive_size {n d : α → ℕ} (hn : Primitive n) (hd : Primitive d) :
    Primitive (fun x => interpolationSize (n x) (d x)) := by
  unfold interpolationSize
  fun_prop

@[fun_prop] theorem primitive_card {n d : α → ℕ} (hn : Primitive n) (hd : Primitive d) :
    Primitive (fun x => Fintype.card (MultiIndex (n x) (d x))) := by
  apply (primitive_codes hn hd).list_length.of_eq
  intro x
  simpa using sum_codes (n x) (d x) (fun _ => (1 : ℕ))

end HeineShephard.Uniform
