module
public import Rigidity.Boundary

@[expose] public section
namespace ProjectiveRigidity
open scoped InnerProductSpace
namespace Framework
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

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
