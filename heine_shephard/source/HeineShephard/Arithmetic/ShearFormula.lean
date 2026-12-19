module

public import HeineShephard.Arithmetic.Shear
public import HeineShephard.Arithmetic.Padding

/-! Comparison of the full ordinary coefficient array with the
displayed cubic in the paper, and the stabilized section in all larger
dimensions and numbers of variables. -/

@[expose] public section
noncomputable section
open VolumePolynomials

namespace HeineShephard.Arithmetic.Shear

/-- Literal formula for H in variable order b, c, s, i. -/
def formula (A V b c s i : ℝ) : ℝ :=
  (b+c)*s*i + A*((b^2+c^2)*(s+i)+b*c*(b+c)+2*b*c*i) + 2*V*b*c*s

set_option maxHeartbeats 1000000 in
theorem evaluate_H (A V : ℝ) (t : Fin 4 → ℝ) :
    evaluate (H A V) t = formula A V (t 0) (t 1) (t 2) (t 3) := by
  rw [H,evaluate_cubic,sum_three_functions]
  simp [Fin.sum_univ_four, Fin.prod_univ_three, coordinates, diagram, Diagram.table, formula]
  ring

def lifted (m k : ℕ) (A V : ℝ) : Coefficients (4+m) (3+k) :=
  pad m (shifted 3 k (H A V))

theorem evaluate_lifted (m k : ℕ) (A V : ℝ) (t : Fin (4+m) → ℝ) :
    evaluate (lifted m k A V) t =
      t (Fin.castAdd m (3 : Fin 4)) ^ k *
      formula A V (t (Fin.castAdd m (0:Fin 4))) (t (Fin.castAdd m (1:Fin 4)))
        (t (Fin.castAdd m (2:Fin 4))) (t (Fin.castAdd m (3:Fin 4))) := by
  rw [lifted, pad_real, evaluate_extraVariables, evaluate_shifted, evaluate_H]

theorem lifted_iff (m k : ℕ) {A V : ℝ} (hA : 1/2 < A) :
    lifted m k A V ∈ VolumeLocus (4+m) (3+k) ↔
      ∃ K : K2, ht K = 1 ∧ area K = A ∧ mixed K = V :=
  (Arithmetic.section_iff m k (by norm_num) 3 (H_squarefree _ _)).trans (section_iff hA)

end HeineShephard.Arithmetic.Shear
