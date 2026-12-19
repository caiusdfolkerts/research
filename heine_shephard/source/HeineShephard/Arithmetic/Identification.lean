module

public import HeineShephard.Arithmetic.Normalization
public import HeineShephard.Arithmetic.Rigidity

/-! Identification of the two planar copies, including any lower
dimensional or degenerate states, using a positive-area reference. -/

@[expose] public section
noncomputable section
open VolumePolynomials

namespace HeineShephard.Arithmetic.Diagram

variable {σ τ : Type} {D : Diagram σ τ ℝ} {B C : σ → K2} {a b : τ → ℝ}

theorem Fits.BB (h : D.Fits (place B C a b)) (i j : σ) :
    polar (B i) (B j) = D.mix i j := by
  have he := h (.B i) (.B j) .I
  simpa only [place, table, central, triple_BBr, abs_one, one_mul] using he

theorem Fits.CC (h : D.Fits (place B C a b)) (i j : σ) :
    polar (C i) (C j) = D.mix i j := by
  simpa only [place, table, central, triple_CCr] using h (.C i) (.C j) .I

theorem Fits.BC (h : D.Fits (place B C a b)) (i j : σ) :
    polar (B i) (C j) = D.mix i j := by
  simpa only [place, table, triple_BCI] using h (.B i) (.C j) .I

theorem Fits.same (h : D.Fits (place B C a b)) {r : σ} (hp : 0 < D.mix r r)
    (i : σ) : ∃ v, C i = translateBody v (B i) := by
  have h₀ : 0 < area (B r) := by
    have h' := h.BB r r
    rw [polar_self] at h'
    linarith
  apply polar_rigidity_anchor h₀
  · rw [polar_comm (C i), h.BB, h.BC]
  · rw [h.BC, h.CC]
  · rw [polar_comm (B i), polar_comm (C i), h.BB, h.BC]

theorem Fits.identify (h : D.Fits (place B C a b)) {r : σ} (hp : 0 < D.mix r r) :
    D.Fits (place B B a b) := by
  have he (i : Label σ τ) : ∃ v, place B C a b i = translateBody v (place B B a b i) := by
    cases i with
    | C i =>
      obtain ⟨x,hx⟩ := h.same hp i
      refine ⟨Holonomy.embedXY x,?_⟩
      simp only [place, Cplane, hx, mapBody_translate]
    | B i => exact ⟨0,(translateBody_zero _).symm⟩
    | S u => exact ⟨0,(translateBody_zero _).symm⟩
    | I => exact ⟨0,(translateBody_zero _).symm⟩
  exact fun i j k => (triple_of_translated he i j k).symm.trans (h i j k)

theorem Fits.height_C (h : D.Fits (place B C a b)) {r : σ} (hp : 0 < D.mix r r)
    (i : σ) : ht (C i) = D.height i := by
  have he := h (.B r) (.B r) (.C i)
  simp only [place, table, triple_BBC, h.BB] at he
  exact mul_left_cancel₀ hp.ne' he

theorem Fits.height_B (h : D.Fits (place B C a b)) {r : σ} (hp : 0 < D.mix r r)
    (i : σ) : ht (B i) = D.height i :=
  (h.identify hp).height_C hp i

theorem Fits.width_C (h : D.Fits (place B C a b)) (l : τ) (i : σ) :
    Arithmetic.breadth (C i) (detDir (-a l,1-b l)) = D.breadth l i := by
  simpa only [place, table, triple_CSI] using h (.C i) (.S l) .I

theorem Fits.cross (h : D.Fits (place B C a b)) (i : σ) (l : τ) (j : σ) :
    polar (C i) (mapBody (tilt (a l) (b l)) (B j)) = D.cross i l j := by
  simpa only [place, table, triple_BCr] using h (.B j) (.C i) (.S l)

theorem Fits.data (h : D.Fits (place B C D.label (fun _ => D.q))) {r : σ}
    (hp : 0 < D.mix r r) : D.Data B := by
  have he := h.identify hp
  exact ⟨fun i => (he.height_C hp i).symm, fun i j => (he.BB i j).symm,
    fun l i => (he.width_C l i).symm, fun i l j => (he.cross i l j).symm⟩

end HeineShephard.Arithmetic.Diagram
