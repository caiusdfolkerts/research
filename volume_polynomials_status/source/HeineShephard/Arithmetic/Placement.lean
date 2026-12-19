module

public import HeineShephard.Arithmetic.LabelInduction
public import HeineShephard.Arithmetic.ReferencePairs

/-! Direct placement of the planar copies and the reference segments. -/

@[expose] public section
noncomputable section
open VolumePolynomials

namespace HeineShephard.Arithmetic

variable {σ τ : Type}

def place (B C : σ → K2) (a b : τ → ℝ) : Label σ τ → K3
  | .B i => Bplane (B i)
  | .C i => Cplane (C i)
  | .S u => ref (a u) (b u)
  | .I => central

namespace Diagram

def Fits (D : Diagram σ τ ℝ) (K : Label σ τ → K3) : Prop :=
  ∀ i j k, triple (K i) (K j) (K k) = D.table i j k

structure Data (D : Diagram σ τ ℝ) (Z : σ → K2) : Prop where
  h : ∀ i, D.height i = ht (Z i)
  m : ∀ i j, D.mix i j = polar (Z i) (Z j)
  w : ∀ a i, D.breadth a i = Arithmetic.breadth (Z i) (detDir (-D.label a,1-D.q))
  x : ∀ i a j, D.cross i a j = polar (Z i) (mapBody (tilt (D.label a) D.q) (Z j))

theorem placement {D : Diagram σ τ ℝ} {Z : σ → K2} (hq : 1 ≤ D.q) (h : D.Data Z) :
    D.Fits (place Z Z D.label (fun _ => D.q)) := by
  have hm : ∀ i j, D.mix i j = D.mix j i := fun i j => by rw [h.m, h.m, polar_comm]
  have hs := symmetric hm
  have hp : |D.q| = D.q := abs_of_nonneg (by linarith)
  have hr : |D.q - 1| = D.q - 1 := abs_of_nonneg (by linarith)
  unfold Fits
  apply Label.check_triples
  · intro i j k h'
    rw [triple_swap, hs.swap]
    exact h'
  · intro i j k h'
    rw [triple_flip, hs.flip]
    exact h'
  · exact fun _ _ _ => triple_BBB _ _ _
  · intro i j k
    simp only [place, table, triple_BBC, h.m, h.h]
  · intro i j k
    simp only [place, table, triple_BBr, hp, h.m]
  · intro i j
    simp only [place, table, central, triple_BBr, abs_one, one_mul, h.m]
  · intro i j k
    rw [triple_cycle]
    simp only [place, table, triple_CCB, h.m, h.h]
  · intro i j k
    simp only [place, table, triple_BCr, h.x]
  · intro i j
    simp only [place, table, triple_BCI, h.m]
  · intro i j k
    simp only [place, table, triple_BSS, hp, h.h]
  · intro i j
    simp only [place, table, triple_BSI, h.w]
  · exact fun _ => triple_repeated_ref _ _ _
  · exact fun _ _ _ => triple_CCC _ _ _
  · intro i j k
    simp only [place, table, triple_CCr, h.m]
  · intro i j
    simp only [place, table, central, triple_CCr, h.m]
  · intro i j k
    simp only [place, table, triple_CSS, h.h]
  · intro i j
    simp only [place, table, triple_CSI, h.w]
  · exact fun _ => triple_repeated_ref _ _ _
  · exact fun _ _ _ => triple_SSS _ _ _ _
  · intro i j
    simp only [place, table, triple_SSI, hr]
  · exact fun _ => triple_repeated_ref _ _ _
  · exact triple_repeated_ref _ _ _

theorem data_locus {n : ℕ} (u : Fin n ≃ Label σ τ)
    {D : Diagram σ τ ℝ} {Z : σ → K2} (hq : 1 ≤ D.q) (h : D.Data Z) :
    cubic u D.table ∈ VolumeLocus n 3 :=
  cubic_locus dim3 u _ (placement hq h)

end Diagram

end HeineShephard.Arithmetic
