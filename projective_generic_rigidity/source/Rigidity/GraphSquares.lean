module
public import Rigidity.GraphBounds

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.StressGraph
open Module
open scoped RealInnerProductSpace Classical
variable {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    (G : StressGraph I J)

/-- Ground-state identity. The multiplier can vanish or change sign. -/
theorem squares (l f : I → ℝ) :
    2 * ((∑ i, G.A l i * (l i * f i ^ 2)) - G.Q (fun i => l i * f i)) =
      ∑ i, ∑ e, G.w i e * (l i * l (G.dst i e) * (f i - f (G.dst i e)) ^ 2) := by
  let r (i j : I) := l i * l j * f i * (f i - f j)
  have diff (i : I) :
      G.A l i * (l i * f i ^ 2) - G.A (fun j => l j * f j) i * (l i * f i) =
        ∑ e, G.w i e * r i (G.dst i e) := by
    unfold A
    rw [add_mul,add_mul,add_sub_add_comm,
      show G.m i * l i * (l i * f i ^ 2) - G.m i * (l i * f i) * (l i * f i) = 0 by ring,
      zero_add,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold r
    ring
  rw [Q,← Finset.sum_sub_distrib]
  simp only [diff]
  rw [two_mul,G.flip r]
  conv_lhs => rhs; rw [← G.flip r]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold r
  ring

theorem upper (x : I → ℝ) :
    G.Q x ≤ (∑ i, G.m i * (x i)^2) ∧
    (G.Q x = (∑ i, G.m i * (x i)^2) → ∃ c : ℝ, ∀ i, x i = c) := by
  have sq := G.squares (fun _ => 1) x
  simp only [A_const,mul_one,one_mul] at sq
  have pos (i : I) (e : J i) : 0 ≤ G.w i e * (x i - x (G.dst i e)) ^ 2 :=
    mul_nonneg (G.wpos i e).le (sq_nonneg _)
  have nn (i : I) : 0 ≤ ∑ e, G.w i e * (x i - x (G.dst i e)) ^ 2 :=
    Finset.sum_nonneg fun e _ => pos i e
  have all := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nn i)
  refine ⟨by linarith,fun eq => ?_⟩
  rw [eq,sub_self,mul_zero] at sq
  have same (i : I) (e : J i) : x i = x (G.dst i e) := by
    have row := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp sq.symm i (Finset.mem_univ _)
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => pos i u)).mp row e (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (G.wpos i e).ne'))
  by_cases ne : Nonempty I
  · obtain ⟨i⟩ := ne
    exact ⟨x i, G.connected (fun j => x j = x i) ⟨i,rfl⟩
      (fun j hj e => (same j e).symm.trans hj)⟩
  · exact ⟨0,fun i => (ne ⟨i⟩).elim⟩

theorem sign_bound (l x : I → ℝ) (kernel : ∀ i, G.A l i = 0)
    (zeros : ∀ i, l i = 0 → x i = 0)
    (crossing : ∀ i e, l i * l (G.dst i e) < 0 → x i = 0 ∧ x (G.dst i e) = 0) :
    G.Q x ≤ 0 := by
  let f (i : I) := x i / l i
  have eq : (fun i => l i * f i) = x := by
    funext i
    by_cases h : l i = 0
    · simp [h,zeros i h]
    exact mul_div_cancel₀ _ h
  have e := G.squares l f
  rw [eq] at e
  simp only [kernel,zero_mul,Finset.sum_const_zero,zero_sub] at e
  have nn (i : I) (u : J i) :
      0 ≤ G.w i u * (l i * l (G.dst i u) * (f i - f (G.dst i u)) ^ 2) := by
    apply mul_nonneg (G.wpos i u).le
    rcases le_or_gt 0 (l i * l (G.dst i u)) with h | h
    · exact mul_nonneg h (sq_nonneg _)
    obtain ⟨a,b⟩ := crossing i u h
    simp [f,a,b]
  have all := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun u _ => nn i u))
  linarith

end ProjectiveRigidity.StressGraph
