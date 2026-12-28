module
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
namespace ProjectiveRigidity
open scoped InnerProductSpace
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Labeled data entering the paper's rigidity operator. Convexity and unit
normalization are geometric hypotheses on these data. -/
structure Framework (d : ℕ) (V F : Type*) where
  p : V → Space d
  a : F → Space d
  edge : V → V → Prop
  incident : F → V → Prop
  root : F → V
  root_incident : ∀ f, incident f (root f)

namespace Framework
variable {d : ℕ} {V F : Type*} (P : Framework d V F)
abbrev Velocities (d : ℕ) (V F : Type*) := (V → Space d) × (F → Space d)

/-- Equations (1.1)–(1.3), including the derivative of unit normalization. -/
def IsMotion (v : Velocities d V F) : Prop :=
  (∀ i j, P.edge i j → ⟪P.p i - P.p j, v.1 i - v.1 j⟫_ℝ = 0) ∧
  (∀ f i, P.incident f i →
    ⟪P.a f, v.1 i - v.1 (P.root f)⟫_ℝ + ⟪v.2 f, P.p i - P.p (P.root f)⟫_ℝ = 0) ∧
  (∀ f, ⟪P.a f, v.2 f⟫_ℝ = 0)

def motions : Submodule ℝ (Velocities d V F) where
  carrier := {v | P.IsMotion v}
  zero_mem' := by simp [IsMotion]
  add_mem' := by
    rintro u v ⟨hu,hf,hn⟩ ⟨hv,hg,hm⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      simp [add_sub_add_comm, inner_add_right, hu i j h, hv i j h]
    · intro f i h
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_sub_add_comm,
        inner_add_right, inner_add_left]
      linarith [hf f i h, hg f i h]
    · intro f
      simp [inner_add_right, hn, hm]
  smul_mem' := by
    rintro t u ⟨hu,hf,hn⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      simp [← smul_sub, real_inner_smul_right, hu i j h]
    · intro f i h
      simp [← smul_sub, real_inner_smul_right, real_inner_smul_left, ← mul_add, hf f i h]
    · intro f
      simp [real_inner_smul_right, hn]

/-- Every infinitesimal Euclidean motion satisfies the full system. -/
theorem trivialMotion (t : Space d) (Ω : Space d →ₗ[ℝ] Space d)
    (skew : ∀ x y, ⟪Ω x,y⟫_ℝ = -⟪x,Ω y⟫_ℝ) :
    P.IsMotion (fun i => t + Ω (P.p i), fun f => Ω (P.a f)) := by
  have self (x : Space d) : ⟪x, Ω x⟫_ℝ = 0 := by
    have h := skew x x
    rw [real_inner_comm] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i j _
    simpa [← map_sub] using self (P.p i - P.p j)
  · intro f i _
    simp [← map_sub, skew]
  · exact fun f => self _

end Framework
end ProjectiveRigidity
