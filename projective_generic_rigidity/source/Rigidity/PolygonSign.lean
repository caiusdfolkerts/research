module
public import Rigidity.PolygonRay

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polygon
open Module
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    {G : StressGraph I J} {z : I → Space d} (P : Polygon G z)
include P

/-- An affine function interpolating the data at the root and at both
endpoints of every opposite intersection. -/
theorem affine_fit (x : I → ℝ) (r : I) :
    ∃ (c : ℝ) (v : Space d), x r - c = ⟪z r,v⟫ ∧
      ∀ i j, Intercept z r i j → x i - c = ⟪z i,v⟫ ∧ x j - c = ⟪z j,v⟫ := by
  by_cases hit : ∃ i j, Nonempty (Intercept z r i j)
  · obtain ⟨i,j,⟨D⟩⟩ := hit
    obtain ⟨a,hr⟩ := P.vertex r
    obtain ⟨t,hi,hj⟩ := P.interpolate i j D.a D.support x
    have pos := sub_pos.mpr (D.support.2.2 r D.hi.symm D.hj.symm)
    let c := (x r - ⟪z r,t⟫)/(1 - ⟪z r,D.a⟫)
    have hc : c * (1 - ⟪z r,D.a⟫) = x r - ⟪z r,t⟫ := div_mul_cancel₀ _ pos.ne'
    have fit (k : I) (hk : k = i ∨ k = j) : x k - c = ⟪z k,t - c • D.a⟫ := by
      rw [inner_sub_right,real_inner_smul_right]
      rcases hk with rfl | rfl
      · rw [D.support.1,hi,mul_one]
      · rw [D.support.2.1,hj,mul_one]
    refine ⟨c,t - c • D.a,?_,fun k l E =>
      ⟨fit k (D.endpoints E hr).1,fit l (D.endpoints E hr).2⟩⟩
    rw [inner_sub_right,real_inner_smul_right]
    linarith
  exact ⟨x r,0,by simp,fun i j D => (hit ⟨i,j,⟨D⟩⟩).elim⟩

theorem nonpositive [Nonempty I] : G.Neg := by
  intro x hx
  obtain ⟨r⟩ := ‹Nonempty I›
  obtain ⟨p,hr,line⟩ := P.line r
  let l (i : I) := ⟪z i,p⟫
  obtain ⟨c,v,root,fit⟩ := P.affine_fit x r
  let y (i : I) := x i - c - ⟪z i,v⟫
  have zero (i : I) (hi : l i = 0) : y i = 0 := by
    apply sub_eq_zero.mpr
    by_cases ne : i = r
    · subst i; exact root
    obtain ⟨a,ha⟩ := P.vertex i
    change ⟪z i,p⟫ = 0 at hi
    obtain ⟨b,hb⟩ := line i i (1/2) (1/2) (by rw [hi]; ring)
    exact (fit i i ⟨a,ha,ne,ne,1/2,1/2,b,by norm_num,by norm_num,by norm_num,hb⟩).1
  have cross (i : I) (e : J i) (h : l i * l (G.dst i e) < 0) :
      y i = 0 ∧ y (G.dst i e) = 0 := by
    have hi : i ≠ r := fun eq => by simp [l,eq,hr] at h
    have hj : G.dst i e ≠ r := fun eq => by simp [l,eq,hr] at h
    obtain ⟨s,t,hs,ht,total,cut⟩ := crossing_coefficients _ _ h
    obtain ⟨b,hb⟩ := line i (G.dst i e) s t cut
    obtain ⟨a,ha⟩ := P.edge i e
    have eq := fit i _ ⟨a,ha,hi,hj,s,t,b,hs,ht,total,hb⟩
    exact ⟨sub_eq_zero.mpr eq.1,sub_eq_zero.mpr eq.2⟩
  have bound := G.sign_bound l y (P.equilibrium p) zero cross
  unfold y at bound
  rw [G.Q_kernel (fun i => x i - c) _ (P.equilibrium v),G.Q_shift,hx,mul_zero,sub_zero] at bound
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg c) G.total_pos.le)).trans bound

theorem equality [Nonempty I] (x y : I → ℝ) (hy : ∀ i, G.m i * y i = G.A x i) :
    G.Q x ≤ (∑ i, G.m i * y i ^ 2) ∧
    (G.Q x = (∑ i, G.m i * y i ^ 2) →
      ∃ (c : ℝ) (v : Space d), ∀ i, x i = c + ⟪z i,v⟫) := by
  obtain ⟨le,eq⟩ := G.defect_nonneg P.nonpositive x y hy
  refine ⟨le,fun h => ?_⟩
  obtain ⟨c,hc⟩ := eq h
  obtain ⟨v,hv⟩ := P.kernel _ hc
  exact ⟨c,v,fun i => by rw [← hv,add_sub_cancel]⟩

end ProjectiveRigidity.Polygon
