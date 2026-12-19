module

public import HeineShephard.Arithmetic.General.Substitution

/-!
# Equality of the ordinary polynomial after substitution

The evaluation formula below holds at all real points, including points
which acquire negative coordinates under the rational change of variables.
It identifies the input polynomial with the volume polynomial of the two
copies of the positive states and the fixed reference segments.
-/

@[expose] public section
noncomputable section
open VolumePolynomials MixedVolume

namespace HeineShephard.Arithmetic.General

section Evaluation

variable {ι : Type} [Fintype ι] {n : ℕ}

def contractSlot (x f : ι → ℝ) : ℝ := ∑ i, x i * f i

private def triples (u : Fin n ≃ ι) : (Fin 3 → Fin n) ≃ ι × ι × ι where
  toFun p := (u (p 0),u (p 1),u (p 2))
  invFun y := ![u.symm y.1,u.symm y.2.1,u.symm y.2.2]
  left_inv p := by funext i; fin_cases i <;> simp
  right_inv y := by simp

theorem evaluate_contract (u : Fin n ≃ ι) (T : Table ι ℝ) (x : ι → ℝ) :
    evaluate (cubic u T) (x ∘ u) =
      contractSlot x (fun i => contractSlot x (fun j => contractSlot x (T i j))) / 6 := by
  let g (y : ι × ι × ι) := x y.1 * (x y.2.1 * (x y.2.2 * T y.1 y.2.1 y.2.2)) / 6
  rw [evaluate_cubic]
  calc
    _ = ∑ p : Fin 3 → Fin n, g (triples u p) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [g,triples,Equiv.coe_fn_mk,Fin.prod_univ_three,Function.comp_apply]
      ring
    _ = ∑ y, g y := Equiv.sum_comp (triples u) _
    _ = _ := by simp only [g,contractSlot,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_div]

end Evaluation

variable {s m : ℕ} (e : Program s m)

/-- Both sets of planar variables receive the transpose of the change of
state basis. The s+1 reference coordinates remain fixed. -/
def substitute (t : Variables s m → ℝ) : Variables s m → ℝ
  | .B i => ∑ j, (basis e i j : ℝ) * t (.B j)
  | .C i => ∑ j, (basis e i j : ℝ) * t (.C j)
  | .S a => t (.S a)
  | .I => t .I

theorem contract_linear (t f : State m → ℝ) :
    (∑ i, t i * linear e i f) = ∑ j, (∑ i, (basis e j i : ℝ) * t i) * f j := by
  simp only [linear,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem sum_labels (f : Variables s m → ℝ) :
    (∑ i, f i) = (∑ i, f (.B i)) + ((∑ i, f (.C i)) +
      ∑ i : Option (Letter s), f (Label.split.symm (.inr (.inr i)))) := by
  rw [← Equiv.sum_comp Label.split.symm f]
  simp only [Fintype.sum_sum_type]
  rfl

theorem contract_pull (t f : Variables s m → ℝ) :
    contractSlot t (pull e f) = contractSlot (substitute e t) f := by
  rw [contractSlot,contractSlot,sum_labels,sum_labels (fun i => substitute e t i * f i)]
  simp only [pull,substitute,contract_linear e (fun i => t (.B i)),
    contract_linear e (fun i => t (.C i))]
  apply congrArg (_ + ·)
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> rfl

theorem linear_contract (t : Variables s m → ℝ) (f : State m → Variables s m → ℝ)
    (i : State m) :
    linear e i (fun j => contractSlot t (f j)) =
      contractSlot t (fun k => linear e i (fun j => f j k)) := by
  simp only [contractSlot,linear,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  rw [mul_left_comm]

theorem pull_contract (t : Variables s m → ℝ) (f : Variables s m → Variables s m → ℝ)
    (i : Variables s m) :
    pull e (fun j => contractSlot t (f j)) i =
      contractSlot t (fun k => pull e (fun j => f j k) i) := by
  cases i <;> simp only [pull]
  · exact linear_contract e t (fun j => f (.B j)) _
  · exact linear_contract e t (fun j => f (.C j)) _

variable [Proper e]

theorem polynomial_substitution (t : Variables s m → ℝ) :
    evaluate (realArray (base e)) (t ∘ coordinates) =
      evaluate (cubic coordinates (bodyTable (placement e))) (substitute e t ∘ coordinates) := by
  rw [base_cast,evaluate_contract,evaluate_contract]
  simp only [← contract_pull]
  congr 1
  apply congrArg (contractSlot t)
  funext i
  simp only [pull_contract]
  apply congrArg (contractSlot t)
  funext j
  apply congrArg (contractSlot t)
  funext k
  exact table_substitution e i j k

theorem original_volume (t : Variables s m → ℝ) (ht : ∀ i, 0 ≤ t i) :
    evaluate (cubic coordinates (bodyTable (placement e))) (t ∘ coordinates) =
      MeasureTheory.volume.real
        (mix (placement e ∘ coordinates) (t ∘ coordinates) : Set P3) :=
  evaluate_bodyTable dim3 _ _ _ (fun _ => ht _)

theorem original_locus :
    cubic coordinates (bodyTable (placement e)) ∈ VolumeLocus (size s m) 3 :=
  cubic_locus dim3 coordinates (placement e) (fun _ _ _ => rfl)

end HeineShephard.Arithmetic.General
