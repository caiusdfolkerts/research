module
public import Rigidity.StressGraph

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.StressGraph
open Module
open scoped RealInnerProductSpace Classical
variable {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    (G : StressGraph I J)

variable [Nonempty I]

def avg (x : I → ℝ) := G.mean x / G.total

theorem zero_avg (x : I → ℝ) : G.mean (fun i => x i - G.avg x) = 0 := by
  rw [mean_sub,mean_const,avg,mul_div_cancel₀ _ G.total_pos.ne',sub_self]

theorem radical (neg : G.Neg) (x : I → ℝ) (hz : G.mean x = 0) (he : G.Q x = 0) :
    ∀ i, G.A x i = 0 := by
  have vanish (y : I → ℝ) : (∑ i, G.A x i * y i) = 0 := by
    let u (i : I) := y i - G.avg y
    have hu : G.mean u = 0 := G.zero_avg y
    let a := ∑ i, G.A x i * y i
    have e : (∑ i, G.A x i * u i) = a := by
      simp only [u,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,G.sum_A,hz,zero_mul,sub_zero]
      rfl
    change a = 0
    by_contra hn
    let t := (G.Q u - 1) / (2 * a)
    have ht : 2 * a * t = G.Q u - 1 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hn)
    have h := neg (fun i => u i - t * x i) (by rw [mean_sub,mean_mul,hu,hz,mul_zero,sub_zero])
    rw [Q_sub,Q_mul,he,mul_zero,add_zero] at h
    simp only [A_mul,mul_assoc,← Finset.mul_sum,e] at h
    linarith
  intro i
  have h := vanish (Pi.single i 1)
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

omit [Nonempty I] in
theorem defect (x y : I → ℝ) (hy : ∀ i, G.m i * y i = G.A x i) (c : ℝ) :
    (∑ i, G.m i * y i ^ 2) - G.Q x =
      (∑ i, G.m i * (y i - c)^2) - G.Q (fun i => x i - c) := by
  have eq (i : I) : G.m i * (y i - c)^2 =
      G.m i * y i ^ 2 - 2 * c * G.A x i + c^2 * G.m i := by
    rw [← hy]
    ring
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    G.sum_A,G.Q_shift,total]
  ring

theorem defect_nonneg (neg : G.Neg) (x y : I → ℝ) (hy : ∀ i, G.m i * y i = G.A x i) :
    G.Q x ≤ (∑ i, G.m i * y i ^ 2) ∧
    (G.Q x = (∑ i, G.m i * y i ^ 2) → ∃ c : ℝ, ∀ i, G.A (fun j => x j - c) i = 0) := by
  have e := G.defect x y hy (G.avg x)
  have nn : 0 ≤ ∑ i, G.m i * (y i - G.avg x)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (G.mpos i).le (sq_nonneg _)
  have np := neg _ (G.zero_avg x)
  refine ⟨by linarith,fun eq => ⟨G.avg x,G.radical neg _ (G.zero_avg x) ?_⟩⟩
  linarith

theorem bochner_of_neg (neg : G.Neg) : G.Bochner := by
  intro x
  let y (i : I) := G.A x i / G.m i
  have ey (i : I) : G.m i * y i = G.A x i := mul_div_cancel₀ _ (G.mpos i).ne'
  apply (G.defect_nonneg neg x y ey).1.trans_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ey i,mul_pow]
  have := G.mpos i
  field_simp

end ProjectiveRigidity.StressGraph
