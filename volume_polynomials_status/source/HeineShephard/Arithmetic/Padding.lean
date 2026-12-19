module

public import HeineShephard.Arithmetic.Stabilization
public import VolumePolynomials.ExtraVariables

/-! Adding point bodies as an explicit finite sum at each coefficient.
The formula works over arbitrary additive coefficient monoids, allowing
the same shift and padding for the rational and real statements. -/

@[expose] public section
noncomputable section
open VolumePolynomials

namespace HeineShephard.Arithmetic

variable {n d : ℕ}

def pad {R : Type*} [AddCommMonoid R] (k : ℕ) (c : MultiIndex n d → R)
    (β : MultiIndex (n+k) d) : R :=
  ∑ α : MultiIndex n d,
    if Finsupp.mapDomain (Fin.castAdd k) (exponent α) = exponent β then c α else 0

theorem pad_real (k : ℕ) (c : Coefficients n d) :
    pad k c = extraVariables k c := by
  funext β
  rw [← extraVariableCoordinate_eval]
  simp only [pad, extraVariableCoordinate, MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro α _
  split <;> simp

theorem pad_iff (k : ℕ) (c : Coefficients n d) :
    pad k c ∈ VolumeLocus (n+k) d ↔ c ∈ VolumeLocus n d := by
  rw [pad_real, extraVariables_mem_iff]

theorem section_iff (m k : ℕ) {c : Coefficients n d} (hd : 0 < d)
    (i : Fin n) (hi : SquarefreeAt i c) :
    pad m (shifted i k c) ∈ VolumeLocus (n+m) (d+k) ↔ c ∈ VolumeLocus n d := by
  rw [pad_iff]
  exact (stabilization hd i hi k).symm

end HeineShephard.Arithmetic
