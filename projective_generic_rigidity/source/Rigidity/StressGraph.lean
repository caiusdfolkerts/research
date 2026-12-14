module
public import Rigidity.System
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open scoped Classical

/-- Symmetric graph form, specified by its row sums and off-diagonal
weights. Edges at a vertex may be indexed by a dependent type. -/
structure StressGraph (I : Type*) (J : I → Type*) [Fintype I] [∀ i, Fintype (J i)] where
  dst : ∀ i, J i → I
  w : ∀ i, J i → ℝ
  m : I → ℝ
  wpos : ∀ i e, 0 < w i e
  mpos : ∀ i, 0 < m i
  flip : ∀ f : I → I → ℝ,
    (∑ i, ∑ e, w i e * f i (dst i e)) = ∑ i, ∑ e, w i e * f (dst i e) i
  connected : ∀ B : I → Prop, (∃ i, B i) →
    (∀ i, B i → ∀ e, B (dst i e)) → ∀ i, B i

namespace StressGraph
variable {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    (G : StressGraph I J)

def A (x : I → ℝ) (i : I) := G.m i * x i + ∑ e, G.w i e * (x (G.dst i e) - x i)
def Q (x : I → ℝ) := ∑ i, G.A x i * x i
def mean (x : I → ℝ) := ∑ i, G.m i * x i
def total := ∑ i, G.m i
def Neg : Prop := ∀ x, G.mean x = 0 → G.Q x ≤ 0
def Bochner : Prop := ∀ x, G.Q x ≤ ∑ i, (G.A x i)^2 / G.m i

theorem total_pos [Nonempty I] : 0 < G.total :=
  Finset.sum_pos (fun i _ => G.mpos i) Finset.univ_nonempty

theorem A_const (c : ℝ) (i : I) : G.A (fun _ => c) i = G.m i * c := by simp [A]

theorem A_sub (x y : I → ℝ) (i : I) :
    G.A (fun j => x j - y j) i = G.A x i - G.A y i := by
  unfold A
  rw [mul_sub,← sub_add_sub_comm,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem A_add (x y : I → ℝ) (i : I) :
    G.A (fun j => x j + y j) i = G.A x i + G.A y i := by
  unfold A
  rw [mul_add,add_add_add_comm (G.m i * x i) _ (G.m i * y i),← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem A_mul (c : ℝ) (x : I → ℝ) (i : I) :
    G.A (fun j => c * x j) i = c * G.A x i := by
  unfold A
  rw [mul_add,Finset.mul_sum,mul_left_comm (G.m i)]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem A_pair (x y : I → ℝ) :
    (∑ i, G.A x i * y i) = G.mean (fun i => x i * y i) +
      ∑ i, ∑ e, G.w i e * ((x (G.dst i e) - x i) * y i) := by
  simp only [A,mean,add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

theorem symm (x y : I → ℝ) : (∑ i, G.A x i * y i) = ∑ i, G.A y i * x i := by
  rw [G.A_pair,G.A_pair]
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [G.flip (fun i j => x j * y i)]
  simp only [mul_comm (x _) (y _)]

theorem sum_A (x : I → ℝ) : (∑ i, G.A x i) = G.mean x := by
  simpa only [A_const,mul_one,mean] using G.symm x (fun _ => 1)

theorem mean_sub (x y : I → ℝ) : G.mean (fun i => x i - y i) = G.mean x - G.mean y := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

theorem mean_mul (c : ℝ) (x : I → ℝ) : G.mean (fun i => c * x i) = c * G.mean x := by
  simp only [mean,Finset.mul_sum,mul_left_comm c]

theorem mean_const (c : ℝ) : G.mean (fun _ => c) = G.total * c := by
  rw [mean,total,Finset.sum_mul]

theorem Q_sub (x y : I → ℝ) :
    G.Q (fun i => x i - y i) = G.Q x - 2 * (∑ i, G.A y i * x i) + G.Q y := by
  simp only [Q,A_sub,sub_mul,mul_sub,Finset.sum_sub_distrib,G.symm x y]
  ring

theorem Q_mul (c : ℝ) (x : I → ℝ) : G.Q (fun i => c * x i) = c^2 * G.Q x := by
  simp only [Q,A_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Q_shift (x : I → ℝ) (c : ℝ) :
    G.Q (fun i => x i - c) = G.Q x - 2 * c * G.mean x + c^2 * G.total := by
  rw [G.Q_sub x (fun _ => c)]
  have z : G.Q (fun _ => c) = G.total * c * c := by
    rw [Q,← Finset.sum_mul,G.sum_A,G.mean_const]
  have e : (∑ i, G.A (fun _ => c) i * x i) = G.mean x * c := by
    simp only [A_const,mean,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e,z]
  ring

theorem Q_kernel (x z : I → ℝ) (hz : ∀ i, G.A z i = 0) :
    G.Q (fun i => x i - z i) = G.Q x := by
  rw [G.Q_sub]
  simp only [Q,hz,zero_mul,Finset.sum_const_zero,mul_zero,sub_zero,add_zero]

end StressGraph
end ProjectiveRigidity
