module

public import HeineShephard.Planar.CyclicEquality
public import HeineShephard.Planar.Shift
public import HeineShephard.Planar.SingularNull

/-! # Four-body realization on the triangle equalities -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter Topology
namespace HeineShephard.Planar

variable {B : Mat 4}

theorem TriangleEquality.triangle (he : TriangleEquality B) (hn : Nonnegative B) :
    Triangle B := by
  have hx : 0 ≤ X B := mul_nonneg (hn _ _) (hn _ _)
  have hy : 0 ≤ Y B := mul_nonneg (hn _ _) (hn _ _)
  have hz : 0 ≤ Z B := mul_nonneg (hn _ _) (hn _ _)
  rcases he with h | h | h <;> unfold Triangle <;> constructor <;>
    first | linarith | (constructor <;> linarith)

theorem TriangleEquality.shift (he : TriangleEquality B) (s : ℝ) :
    TriangleEquality (B + s • 1) := by
  norm_num [TriangleEquality, X, Y, Z, Matrix.one_apply] at he ⊢
  exact he

theorem TriangleEquality.realize (he : TriangleEquality B) (hb : B.IsSymm)
    (hn : Nonnegative B) (hi : IndexOne B) : Realized B := by
  by_cases hp : B.det = 0 → ∀ i, 0 < B i i
  · obtain ⟨c,hc⟩ := eventually_indexOne_shift hb hn hi hp
    have hlim : Tendsto (fun ε : ℝ => B + (c*ε) • 1) (𝓝[>] 0) (𝓝 B) := by
      have ht : Continuous (fun ε : ℝ => B + (c*ε) • 1) := by fun_prop
      simpa using (ht.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    apply Realized.of_tendsto hlim
    filter_upwards [hc] with ε hε
    obtain ⟨hs, hn', hi', hd, hp'⟩ := hε
    exact Reflections.nonsingular_positive hs hn' hi' hd hp' (he.shift _)
  · push Not at hp
    obtain ⟨hd, i, hi'⟩ := hp
    exact singular_null hb hn hi hd (he.triangle hn) (le_antisymm hi' (hn i i))

/-- Proposition 3.5(2). -/
theorem four_equality (hb : B.IsSymm) (hn : Nonnegative B) (he : TriangleEquality B) :
    IsMixedArea B ↔ AtMostOnePositive B :=
  ⟨fun h => h.one_positive hb (by decide),
    fun h => (he.realize hb hn ((indexOne_iff hb).mpr h)).isMixed⟩

end HeineShephard.Planar
