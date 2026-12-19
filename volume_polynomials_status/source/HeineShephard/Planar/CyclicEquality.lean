module

public import HeineShephard.Planar.Cyclic

/-! # Realization on a product-equality stratum away from the boundary -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar.Reflections

variable {B : Mat 4}

def pf (A : Mat 4) := X A - Y A + Z A

theorem pf_zero : pf B = 0 ↔ Y B = X B + Z B := by unfold pf; constructor <;> intro h <;> linarith

set_option maxHeartbeats 800000 in
theorem pf_cyclic (hb : B.IsSymm) (hz : ∀ i, B i i = 0) (t : ℝ) :
    pf (gram B (cyclic t)) = (1+t) * pf B := by
  simp only [pf, X, Y, Z, gram_apply,
    show cyclic t 0 = unitVec 0 + unitVec 1 from rfl,
    show cyclic t 1 = unitVec 1 + unitVec 2 from rfl,
    show cyclic t 2 = unitVec 2 + unitVec 3 from rfl,
    show cyclic t 3 = unitVec 3 + t • unitVec 0 from rfl,
    map_add, map_smul, LinearMap.add_apply, smul_eq_mul,
    pairing_unitVec, hz, symm_entry hb 1 0, symm_entry hb 2 0, symm_entry hb 3 0]
  ring

theorem Cycle.pf_transfer (P : Cycle B) :
    pf (gram P.G (cyclic P.t)) = P.c 0 * P.c 1 * P.c 2 * P.c 3 * pf B := by
  simp only [pf, X, Y, Z, P.cyclic_gram]
  ring

theorem Cycle.realized (P : Cycle B) (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) (h0 : 0 < B.toBilin'Aux (unitVec 0) (P.w 0))
    (he : Y B = X B + Z B) : Realized B := by
  have hg : P.G.IsSymm := gram_symm hb _
  have hf := P.pf_transfer
  rw [pf_cyclic hg (P.G_null hb), pf_zero.mpr he, mul_zero] at hf
  have hpf := (mul_eq_zero.mp hf).resolve_left (add_pos zero_lt_one P.pos).ne'
  have hr := hollow_equality hg (P.G_nonneg hb hn hi hp h0) (P.G_null hb)
    (P.G_pos hb hn hi hp h0) (pf_zero.mp hpf)
  have hc := P.coefficients_pos hb hn hi hp h0
  apply (hr.pullback (cyclic P.t) (cyclic_nonneg P.pos.le)).of_gram
    (fun i => (P.c i)⁻¹ • unitVec i)
  · exact fun i j => mul_nonneg (inv_nonneg.mpr (hc i).le) (unitVec_nonneg _ _)
  · intro i j
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pairing_unitVec, P.cyclic_gram]
    have hi' := (hc i).ne'
    have hj' := (hc j).ne'
    field_simp

theorem nonsingular_positive (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hne : B.det ≠ 0) (hp : ∀ i, 0 < B i i) (he : TriangleEquality B) : Realized B := by
  obtain ⟨φ,hφ⟩ := equality_relabel hb he
  have hd : (B.submatrix φ φ).det ≠ 0 := by rwa [det_submatrix_equiv_self]
  have hp' (i) : 0 < (B.submatrix φ φ) i i := hp _
  obtain ⟨P⟩ := cycle_exists (symm_reindex hb φ) (hn.reindex φ) (hi.reindex φ) hd hp'
  obtain ⟨Q,hq⟩ := P.orient (symm_reindex hb φ) (hi.reindex φ) hd hp'
  exact Realized.of_reindex φ
    (Q.realized (symm_reindex hb φ) (hn.reindex φ) (hi.reindex φ) hp' hq hφ)

end HeineShephard.Planar.Reflections
