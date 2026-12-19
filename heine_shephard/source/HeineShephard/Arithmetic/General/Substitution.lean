module

public import HeineShephard.Arithmetic.General.Direct

/-!
# The computed table is precisely the substitution of the deficit row

The body family below is honest even when some word is accepted. Its two
copies use the unsigned states. In both copies the pivot entry is then
replaced by the same formal linear combination. We check the substitution
on the full table of ordered triples, including all repeated indices.
-/

@[expose] public section
noncomputable section
open VolumePolynomials

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ} (e : Program s m)

/-- The transpose convention for row vectors puts the coefficients of
the replacement state in column j of the matrix. -/
def linear (j : State m) (f : State m → ℝ) : ℝ := ∑ i, (basis e i j : ℝ) * f i

theorem linear_pivot (f : State m → ℝ) :
    linear e (pivot e) f = ∑ i, (deficit e i : ℝ) * f i := by
  simp [linear,basis]

theorem linear_kept {j : State m} (hj : j ≠ pivot e) (f : State m → ℝ) :
    linear e j f = f j := by
  rw [linear,Finset.sum_eq_single j]
  · simp [basis,hj]
  · intro i _ hi
    simp [basis,hj,Matrix.one_apply,hi]
  · simp

theorem linear_zero (j : State m) : linear e j (fun _ => 0) = 0 := by simp [linear]

theorem linear_mul_left (j : State m) (a : ℝ) (f : State m → ℝ) :
    linear e j (fun i => a * f i) = a * linear e j f := by
  simp only [linear,Finset.mul_sum,mul_left_comm a]

theorem linear_mul_right (j : State m) (f : State m → ℝ) (a : ℝ) :
    linear e j (fun i => f i * a) = linear e j f * a := by
  simp only [linear,Finset.sum_mul,mul_assoc]

theorem linear_comm (i j : State m) (f : State m → State m → ℝ) :
    linear e i (fun u => linear e j (fun v => f u v)) =
      linear e j (fun v => linear e i (fun u => f u v)) := by
  simp only [linear,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  rw [mul_left_comm]

/-- Substitution in one slot, leaving every reference unchanged. -/
def pull (f : Variables s m → ℝ) : Variables s m → ℝ
  | .B i => linear e i (fun j => f (.B j))
  | .C i => linear e i (fun j => f (.C j))
  | .S a => f (.S a)
  | .I => f .I

variable [Proper e]

def original : Diagram (State m) (Letter s) ℝ where
  q := General.q s
  label := digit
  height i := ht (unsigned e i)
  mix i j := polar (unsigned e i) (unsigned e j)
  breadth a i := W (unsigned e i) a
  cross i a j := polar (unsigned e i) (image a (unsigned e j))

def placement : Variables s m → K3 :=
  place (unsigned e) (unsigned e) digit (fun _ => q s)

theorem original_data : (original e).Data (unsigned e) := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro a i
    have hw : detDir (-(original e).label a,1-(original e).q) = normal a := by
      apply ContinuousLinearMap.ext
      intro x
      simp [original, q]
      ring
    rw [hw]
    rfl
  · intro i a j
    simp only [original,image,branch_tilt]

theorem original_table : (original e).table = bodyTable (placement e) := by
  funext i j k
  exact (Diagram.placement (q_ge s) (original_data e) i j k).symm

theorem linear_breadth (i : State m) (l : L2) :
    Virtual.breadth (Virtual.states e i) l = linear e i (fun j => breadth (unsigned e j) l) := by
  apply Virtual.linear_apply e i (fun K => breadth K l)
  intro f hf
  simp only [Virtual.combine,breadth_sum,breadth_smul _ _ (hf _)]

theorem linear_polar (i : State m) (K : K2) :
    polar (Virtual.states e i).P K - polar (Virtual.states e i).N K =
      linear e i (fun j => polar (unsigned e j) K) := by
  apply Virtual.linear_apply e i (fun L => polar L K)
  intro f hf
  simp only [Virtual.combine,polar_sum_left,polar_smul_left _ _ (hf _)]

omit [Proper e] in
theorem linear_sub (i : State m) (f g : State m → ℝ) :
    linear e i f - linear e i g = linear e i (fun j => f j - g j) := by
  simp only [linear,mul_sub,Finset.sum_sub_distrib]

theorem linear_mix (i j : State m) :
    (areaQ e i j : ℝ) = linear e i (fun u => linear e j (fun v =>
      polar (unsigned e u) (unsigned e v))) := by
  rw [Virtual.areaQ_eq,Virtual.polar,linear_polar,linear_polar,linear_sub]
  apply congrArg (linear e i)
  funext u
  rw [polar_comm,polar_comm (unsigned e u),linear_polar]
  simp only [polar_comm]

theorem linear_cross (i : State m) (a : Letter s) (j : State m) :
    (crossQ e i a j : ℝ) = linear e i (fun u => linear e j (fun v =>
      polar (unsigned e u) (image a (unsigned e v)))) := by
  rw [Virtual.crossQ_eq,Virtual.polar,linear_polar,linear_polar,linear_sub]
  apply congrArg (linear e i)
  funext u
  apply Virtual.linear_apply e j (fun K => polar (unsigned e u) (image a K))
  intro f hf
  have hs (Z : State m → K2) :
      image a (∑ v, Z v) = ∑ v, image a (Z v) :=
    map_sum (mapBodyHom (branch a)) Z Finset.univ
  simp only [Virtual.combine,hs,polar_sum_right,image,mapBody_smul,polar_smul_right _ _ (hf _)]

theorem linear_height (i : State m) :
    (heightQ e i : ℝ) = linear e i (fun u => ht (unsigned e u)) := by
  rw [Virtual.heightQ_eq]
  exact linear_breadth e i yAxis

theorem linear_width (a : Letter s) (i : State m) :
    (widthQ e a i : ℝ) = linear e i (fun u => W (unsigned e u) a) := by
  rw [Virtual.widthQ_eq]
  exact linear_breadth e i (normal a)

set_option maxHeartbeats 1600000 in
theorem table_substitution (i j k : Variables s m) :
    (target e).table i j k =
      pull e (fun a => pull e (fun b => pull e (fun c =>
        bodyTable (placement e) a b c) k) j) i := by
  rw [← original_table]
  cases i <;> cases j <;> cases k <;>
    simp only [Diagram.table,pull,original,target,linear_height,linear_width,
      linear_mix,linear_cross,linear_zero,linear_mul_left,linear_mul_right] <;>
    apply linear_comm

end HeineShephard.Arithmetic.General
