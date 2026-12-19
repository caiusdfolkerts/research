module

public import HeineShephard.Arithmetic.ScaledFrame

/-! Normalizing the transverse segment and the two coordinates of all
remaining reference segments from the repeated planar coefficients. -/

@[expose] public section
noncomputable section

open VolumePolynomials VolumePolynomials.Holonomy

namespace HeineShephard.Arithmetic

variable {σ τ : Type}

theorem layout_map (B C : σ → K2) (w : τ → P3) (v : P3)
    (T : P3 →L[ℝ] P3)
    (h₁ : ∀ x : P3, x 1 = 0 → T x 1 = 0)
    (h₂ : ∀ x : P3, x 2 = 0 → T x 2 = 0) :
    ∃ B' C' : σ → K2, ∀ i,
      mapBody T (layout B C w v i) = layout B' C' (T ∘ w) (T v) i := by
  have hb (i : σ) : ∃ X, mapBody T (Bplane (B i)) = Bplane X := by
    apply Bplane_of_range
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact h₁ _ rfl
  have hc (i : σ) : ∃ X, mapBody T (Cplane (C i)) = Cplane X := by
    apply Cplane_of_range
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact h₂ _ rfl
  choose B' hB' using hb
  choose C' hC' using hc
  refine ⟨B',C',?_⟩
  intro i
  cases i with
  | B i => exact hB' i
  | C i => exact hC' i
  | S a => exact spoke_image _ _
  | I => exact spoke_image _ _

theorem spoke_upward {v : P3} (h : |v 2| = 1) :
    ∃ (a b : ℝ) (p : P3), spoke v = translateBody p (ref a b) ∧ |b| = |v 1| := by
  rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp h with h|h
  · have he : v = refVec (-v 0) (-v 1) := by
      ext i
      fin_cases i <;> simp [refVec,h]
    exact ⟨-v 0,-v 1,0,by rw [translateBody_zero, ref]; exact congrArg spoke he,abs_neg _⟩
  · have he : v = -refVec (v 0) (v 1) := by
      ext i
      fin_cases i <;> simp [refVec,h]
    exact ⟨v 0,v 1,-refVec (v 0) (v 1),(congrArg spoke he).trans (spoke_neg _),rfl⟩

theorem layout_place (B C : σ → K2) (a b : τ → ℝ) :
    layout B C (fun i => refVec (a i) (b i)) (refVec 0 1) = place B C a b := by
  funext i
  cases i <;> rfl

namespace Diagram

variable {D : Diagram σ τ ℝ}

theorem central_frame [Fintype σ] {n : ℕ} (u : Fin n ≃ Label σ τ)
    (hm : ∀ i j, D.mix i j = D.mix j i) {r : σ} (hp : 0 < D.mix r r)
    (hh : 0 < D.height r) (h : cubic u D.table ∈ VolumeLocus n 3) :
    ∃ (B C : σ → K2) (w : τ → P3), D.Fits (layout B C w (refVec 0 1)) := by
  obtain ⟨J,hJ,B,C,w,v,hv⟩ := scaled_frame u hm hp hh h
  have hB : J * triple (Bplane (B r)) (Bplane (B r)) (spoke v) = D.mix r r :=
    hv (.B r) (.B r) .I
  have hC : J * triple (Cplane (C r)) (Cplane (C r)) (spoke v) = D.mix r r :=
    hv (.C r) (.C r) .I
  have h₁ : v 1 ≠ 0 := by
    intro hz
    rw [triple_BBs,hz,abs_zero,zero_mul,mul_zero] at hB
    exact hp.ne hB
  have h₂ : v 2 ≠ 0 := by
    intro hz
    rw [triple_CCs,hz,abs_zero,zero_mul,mul_zero] at hC
    exact hp.ne hC
  obtain ⟨T,hT,hT₁,hT₂,hvol⟩ := adjust_central h₁ h₂ hJ
  obtain ⟨B',C',hx⟩ := layout_map B C w v T hT₁ hT₂
  rw [hT] at hx
  refine ⟨B', C', T ∘ w, ?_⟩
  intro i j k
  rw [← hx, ← hx, ← hx, hvol, hv]

theorem normalized [Fintype σ] {n : ℕ} (u : Fin n ≃ Label σ τ)
    (hm : ∀ i j, D.mix i j = D.mix j i) {r : σ} (hp : 0 < D.mix r r)
    (hh : 0 < D.height r) (h : cubic u D.table ∈ VolumeLocus n 3) :
    ∃ (B C : σ → K2) (a b : τ → ℝ), D.Fits (place B C a b) ∧ ∀ l, |b l| = D.q := by
  obtain ⟨B,C,w,hf⟩ := central_frame u hm hp hh h
  have hB : triple (Bplane (B r)) (Bplane (B r)) (ref 0 1) = D.mix r r :=
    hf (.B r) (.B r) .I
  have hC : triple (Cplane (C r)) (Cplane (C r)) (ref 0 1) = D.mix r r :=
    hf (.C r) (.C r) .I
  rw [triple_BBr,abs_one,one_mul] at hB
  rw [triple_CCr] at hC
  have h₁ (l : τ) : |w l 1| = D.q := by
    have hx : triple (Bplane (B r)) (Bplane (B r)) (spoke (w l)) = D.q * D.mix r r :=
      hf (.B r) (.B r) (.S l)
    rw [triple_BBs, hB] at hx
    exact mul_right_cancel₀ hp.ne' hx
  have h₂ (l : τ) : |w l 2| = 1 := by
    have hx : triple (Cplane (C r)) (Cplane (C r)) (spoke (w l)) = D.mix r r :=
      hf (.C r) (.C r) (.S l)
    rw [triple_CCs, hC] at hx
    exact mul_right_cancel₀ hp.ne' (hx.trans (one_mul _).symm)
  choose a b p h' using fun l => spoke_upward (h₂ l)
  have he (i : Label σ τ) :
      ∃ x, layout B C w (refVec 0 1) i = translateBody x (place B C a b i) := by
    cases i with
    | B i => exact ⟨0,(translateBody_zero _).symm⟩
    | C i => exact ⟨0,(translateBody_zero _).symm⟩
    | S l => exact ⟨p l,(h' l).1⟩
    | I => exact ⟨0,(translateBody_zero _).symm⟩
  exact ⟨B,C,a,b,fun i j k => (triple_of_translated he i j k).symm.trans (hf i j k),
    fun l => (h' l).2.trans (h₁ l)⟩

end Diagram

end HeineShephard.Arithmetic
