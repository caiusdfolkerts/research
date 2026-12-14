module
public import Rigidity.PolygonLine

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Polygon
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {I : Type*} {z : I → Space d} {r i j k l : I}

/-- The intersection of the line through r with an exposed vertex
or the relative interior of an exposed edge away from r. -/
structure Intercept (z : I → Space d) (r i j : I) where
  a : Space d
  support : Supports z i j a
  hi : i ≠ r
  hj : j ≠ r
  s : ℝ
  t : ℝ
  c : ℝ
  spos : 0 < s
  tpos : 0 < t
  total : s + t = 1
  point : s • z i + t • z j = c • z r

namespace Intercept
variable (D : Intercept z r i j) (E : Intercept z r k l)

theorem eval (x : Space d) :
    D.c * ⟪z r,x⟫ = D.s * ⟪z i,x⟫ + D.t * ⟪z j,x⟫ := by
  rw [← real_inner_smul_left,← D.point,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem on : D.c * ⟪z r,D.a⟫ = 1 := by
  rw [D.eval,D.support.1,D.support.2.1,mul_one,mul_one,D.total]

theorem below : E.c * ⟪z r,D.a⟫ ≤ 1 := by
  rw [E.eval,← E.total]
  exact add_le_add (mul_le_of_le_one_right E.spos.le (D.support.le k))
    (mul_le_of_le_one_right E.tpos.le (D.support.le l))

theorem negative {v : Space d} (hr : Supports z r r v) : ⟪z r,D.a⟫ < 0 := by
  have hc : D.c < 1 := by
    have e := D.eval v
    rw [hr.1,mul_one] at e
    rw [e,← D.total]
    exact add_lt_add (mul_lt_of_lt_one_right D.spos (hr.2.2 i D.hi D.hi))
      (mul_lt_of_lt_one_right D.tpos (hr.2.2 j D.hj D.hj))
  by_contra! h
  have e := mul_le_mul_of_nonneg_right hc.le h
  rw [one_mul,D.on] at e
  exact (D.support.2.2 r D.hi.symm D.hj.symm).not_ge e

theorem scale_le {v : Space d} (hr : Supports z r r v) : D.c ≤ E.c := by
  by_contra! h
  have e := mul_lt_mul_of_neg_right h (D.negative hr)
  rw [D.on] at e
  exact e.not_ge (D.below E)

include D E in
/-- Any two such intersections have the same endpoints. -/
theorem endpoints {v : Space d} (hr : Supports z r r v) :
    (k = i ∨ k = j) ∧ (l = i ∨ l = j) := by
  have same := (D.scale_le E hr).antisymm (E.scale_le D hr)
  have e := D.on
  rw [same,E.eval] at e
  have hk := D.support.le k
  have hl := D.support.le l
  constructor
  · apply D.support.only
    refine hk.eq_or_lt.resolve_right fun h => ?_
    have lt := add_lt_add_of_lt_of_le (mul_lt_of_lt_one_right E.spos h)
      (mul_le_of_le_one_right E.tpos.le hl)
    rw [e,E.total] at lt
    exact lt_irrefl _ lt
  · apply D.support.only
    refine hl.eq_or_lt.resolve_right fun h => ?_
    have lt := add_lt_add_of_le_of_lt (mul_le_of_le_one_right E.spos.le hk)
      (mul_lt_of_lt_one_right E.tpos h)
    rw [e,E.total] at lt
    exact lt_irrefl _ lt

end Intercept

theorem crossing_coefficients (x y : ℝ) (h : x*y < 0) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t = 1 ∧ s*x + t*y = 0 := by
  have aux (a b : ℝ) (ha : 0 < a) (hb : b < 0) :
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t = 1 ∧ s*a + t*b = 0 := by
    have pos : 0 < a-b := by linarith
    refine ⟨-b/(a-b),a/(a-b),div_pos (neg_pos.mpr hb) pos,div_pos ha pos,?_,?_⟩
    · rw [← add_div,neg_add_eq_sub,div_self pos.ne']
    · ring
  rcases mul_neg_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact aux x y hx hy
  obtain ⟨s,t,hs,ht,e,m⟩ := aux y x hy hx
  exact ⟨t,s,ht,hs,(add_comm _ _).trans e,(add_comm _ _).trans m⟩

end ProjectiveRigidity.Polygon
