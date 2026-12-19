module

public import HeineShephard.Arithmetic.Identification

/-! The remaining unit-determinant coordinate freedom in the first
axis, after both planes and the central reference are fixed. -/

@[expose] public section
noncomputable section
open VolumePolynomials

namespace HeineShephard.Arithmetic

theorem adjust_ref (r s a b : ℝ) :
    adjust r s s 1 1 (refVec a b) = refVec (r*a + s*(b-1)) b := by
  ext i
  fin_cases i <;> simp [adjust_apply, refVec]
  ring

namespace Diagram

variable {σ τ : Type} {D : Diagram σ τ ℝ} {B C : σ → K2} {a b : τ → ℝ}

theorem Fits.move (h : D.Fits (place B C a b)) (r s : ℝ) (hr : |r| = 1) :
    ∃ B' C' : σ → K2, D.Fits (place B' C' (fun l => r*a l + s*(b l-1)) b) := by
  let T := adjust r s s 1 1
  have h₁ (x : P3) (hx : x 1 = 0) : T x 1 = 0 := by simp [T,adjust_apply,hx]
  have h₂ (x : P3) (hx : x 2 = 0) : T x 2 = 0 := by simp [T,adjust_apply,hx]
  obtain ⟨B',C',he⟩ := layout_map B C (fun i => refVec (a i) (b i)) (refVec 0 1) T h₁ h₂
  have he' (i : Label σ τ) : mapBody T (place B C a b i) =
      place B' C' (fun l => r*a l + s*(b l-1)) b i := by
    rw [← layout_place, ← layout_place, he]
    simp only [T,Function.comp_def,adjust_ref,sub_self,mul_zero,add_zero]
  refine ⟨B',C',?_⟩
  intro i j k
  rw [← he', ← he', ← he']
  simp only [T, triple_adjust, mul_one, hr, one_mul, h i j k]

end Diagram

end HeineShephard.Arithmetic
