module
public import Rigidity.GraphSquares
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace ProjectiveRigidity
open Module
open scoped RealInnerProductSpace Classical

variable {d : ℕ} {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]

def Supports (z : I → Space d) (i j : I) (a : Space d) : Prop :=
  ⟪z i,a⟫ = 1 ∧ ⟪z j,a⟫ = 1 ∧ ∀ k, k ≠ i → k ≠ j → ⟪z k,a⟫ < 1

/-- A planar polygon with the origin inside it and a graph form
annihilating the two linear coordinates. -/
structure Polygon (G : StressGraph I J) (z : I → Space d) : Prop where
  degree : ∀ i, ∃ a b : J i, a ≠ b ∧ Finset.univ = {a,b}
  distinct : ∀ i u, G.dst i u ≠ i
  reverse : ∀ i u, ∃ v, G.dst (G.dst i u) v = i
  vertex : ∀ i, ∃ a, Supports z i i a
  edge : ∀ i u, ∃ a, Supports z i (G.dst i u) a
  planar : ∃ L : Submodule ℝ (Space d), finrank ℝ L ≤ 2 ∧ ∀ i, z i ∈ L
  equilibrium : ∀ (v : Space d) i, G.A (fun j => ⟪z j,v⟫) i = 0

omit [Fintype I] in
theorem Supports.le {z : I → Space d} {i j : I} {a : Space d} (h : Supports z i j a)
    (k : I) : ⟪z k,a⟫ ≤ 1 := by
  by_cases e : k = i
  · rw [e,h.1]
  by_cases e' : k = j
  · rw [e',h.2.1]
  exact (h.2.2 _ e e').le

omit [Fintype I] in
theorem Supports.only {z : I → Space d} {i j : I} {a : Space d} (h : Supports z i j a)
    {k : I} (eq : ⟪z k,a⟫ = 1) : k = i ∨ k = j := by
  by_contra! hne
  exact (h.2.2 k hne.1 hne.2).ne eq

namespace Polygon
variable {G : StressGraph I J} {z : I → Space d} (P : Polygon G z)
include P

theorem interpolate (i j : I) (a : Space d) (ha : Supports z i j a) (x : I → ℝ) :
    ∃ t : Space d, ⟪z i,t⟫ = x i ∧ ⟪z j,t⟫ = x j := by
  by_cases e : j = i
  · subst j
    exact ⟨x i • a,by simp [real_inner_smul_right,ha.1]⟩
  obtain ⟨v,hv⟩ := P.vertex i
  have pos := sub_pos.mpr (hv.2.2 j e e)
  refine ⟨x i • a + ((x j - x i) / (1 - ⟪z j,v⟫)) • (a - v),?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_right,
      ha.1,hv.1,sub_self,mul_zero,add_zero,mul_one]
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_right,
      ha.2.1,div_mul_cancel₀ _ pos.ne',mul_one,add_sub_cancel]

theorem propagate_pair (x : I → ℝ) (ker : ∀ i, G.A x i = 0) (i : I)
    (hi : x i = 0) (next : ∃ u, x (G.dst i u) = 0) : ∀ u, x (G.dst i u) = 0 := by
  obtain ⟨a,b,ne,all⟩ := P.degree i
  have pair (u : J i) : u = a ∨ u = b := by
    have hu := Finset.mem_univ u
    rwa [all,Finset.mem_insert,Finset.mem_singleton] at hu
  have row := ker i
  rw [StressGraph.A,hi,mul_zero,zero_add,all,Finset.sum_pair ne,sub_zero,sub_zero] at row
  obtain ⟨u,hu⟩ := next
  intro v
  rcases pair u with rfl | rfl <;> rcases pair v with rfl | rfl
  · exact hu
  · rw [hu,mul_zero,zero_add] at row
    exact (mul_eq_zero.mp row).resolve_left (G.wpos _ _).ne'
  · rw [hu,mul_zero,add_zero] at row
    exact (mul_eq_zero.mp row).resolve_left (G.wpos _ _).ne'
  · exact hu

theorem kernel [Nonempty I] (x : I → ℝ) (ker : ∀ i, G.A x i = 0) :
    ∃ t : Space d, ∀ i, x i = ⟪z i,t⟫ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨u,_,_,_⟩ := P.degree i
  obtain ⟨a,ha⟩ := P.edge i u
  obtain ⟨t,hi,hj⟩ := P.interpolate _ _ _ ha x
  let y (k : I) := x k - ⟪z k,t⟫
  have key (k : I) : G.A y k = 0 := by
    unfold y
    rw [G.A_sub,ker,P.equilibrium,sub_zero]
  let B (k : I) := y k = 0 ∧ ∃ v, y (G.dst k v) = 0
  have start : B i := ⟨sub_eq_zero.mpr hi.symm,u,sub_eq_zero.mpr hj.symm⟩
  have step (k : I) (hk : B k) (v : J k) : B (G.dst k v) := by
    obtain ⟨w,hw⟩ := P.reverse k v
    exact ⟨P.propagate_pair y key k hk.1 hk.2 v,w,by rw [hw]; exact hk.1⟩
  exact ⟨t,fun k => sub_eq_zero.mp (G.connected B ⟨i,start⟩ step k).1⟩

end Polygon
end ProjectiveRigidity
