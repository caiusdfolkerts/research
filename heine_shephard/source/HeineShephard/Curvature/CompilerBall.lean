module

public import HeineShephard.Curvature.CompilerCandidate

/-!
# Computing the redundant ball

Compute the sum of the squared coordinate bounds over all variables
and take the ceiling plus one. This gives the exact integer used in the
finite quadratic module.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MvPolynomial MixedVolume.Represented VolumePolynomials

def capacity (d n s : ℕ) : ℕ :=
  ⌈((Data.indices n d).map fun _ => (1 : ℚ) ^ 2).sum +
    ((List.range n).map fun _ =>
      ((modes d s).map fun a => Data.boundData d a.1 a.2 ^ 2).sum).sum⌉₊ + 1

def sumCoeff (d n : ℕ) : Poly := total (Data.indices n d) fun a => atom (coeffName a)

def squaresCoeff (d n : ℕ) : Poly :=
  total (Data.indices n d) fun a => square (atom (coeffName a))

def ballGenerator (d n s : ℕ) : Poly :=
  minus (const (capacity d n s)) (squaresCoeff d n ++
    total (List.range n) fun i =>
      total (modes d s) fun a => square (atom (momentName i a)))

theorem capacity_eq (d n s : ℕ) : capacity d n s = (Data.tables d).cap n s := by
  rw [capacity, Tables.cap, Data.sum_indices, Uniform.range_sum, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [sum_modes_subtype, Data.boundData_eq, Tables.coordBound]

theorem denote_sumCoeff (d n : ℕ) :
    denote (sumCoeff d n) = ∑ a : MultiIndex n d, coeffVar a := by
  simp only [sumCoeff, denote_total, Data.sum_indices, denote_atom]
  rfl

theorem denote_squaresCoeff (d n : ℕ) :
    denote (squaresCoeff d n) = ∑ a : MultiIndex n d, coeffVar a ^ 2 := by
  simp only [squaresCoeff, denote_total, Data.sum_indices, denote_square, denote_atom]
  rfl

theorem denote_ballGenerator (d n s : ℕ) :
    denote (ballGenerator d n s) =
      rename (label d n s) ((Data.tables d).system n s none) := by
  rw [ballGenerator, denote_minus, denote_const, capacity_eq, denote_append, denote_squaresCoeff,
    denote_sum, Tables.system, map_sub, rename_C, map_sum, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [denote_total, sum_modes_subtype, denote_square, denote_atom, map_pow, rename_X, label,
    coeffVar]

section Programs

variable {α : Type} [Representation α] {d n s : α → ℕ}

theorem effective_ceil : Effective (fun q : ℚ => ⌈q⌉₊) := by
  have h : ∀ q : ℚ, ∃ k : ℕ, q ≤ k := fun q => ⟨⌈q⌉₊, Nat.le_ceil q⟩
  have hp : EffectivePred (fun x : ℚ × ℕ => x.1 ≤ x.2) := by fun_prop
  refine (Effective.find hp h).of_eq fun q => le_antisymm ?_ ?_
  · exact Nat.find_min' (h q) (Nat.le_ceil q)
  · exact Nat.ceil_le.mpr (Nat.find_spec (h q))

@[fun_prop] theorem effective_ceil_comp {q : α → ℚ} (hq : Effective q) :
    Effective (fun x => ⌈q x⌉₊) := effective_ceil.comp hq

@[fun_prop] theorem effective_capacity (hd : Effective d) (hn : Effective n) (hs : Effective s) :
    Effective (fun x => capacity (d x) (n x) (s x)) := by unfold capacity; fun_prop

@[fun_prop] theorem effective_sumCoeff (hd : Effective d) (hn : Effective n) :
    Effective (fun x => sumCoeff (d x) (n x)) := by unfold sumCoeff; fun_prop

@[fun_prop] theorem effective_squaresCoeff (hd : Effective d) (hn : Effective n) :
    Effective (fun x => squaresCoeff (d x) (n x)) := by unfold squaresCoeff; fun_prop

@[fun_prop] theorem effective_ballGenerator (hd : Effective d) (hn : Effective n) (hs : Effective s) :
    Effective (fun x => ballGenerator (d x) (n x) (s x)) := by unfold ballGenerator; fun_prop

end Programs

end HeineShephard.Curvature.Checker
