module

public import HeineShephard.Planar.NullSegments

/-! # Heine's bounds with three segment probes

The lower bound is proved by selecting three chords attaining the three
widths. One of the three pairs of chords must realize at least the minimum
in Heine's formula. This avoids assumptions on the positions and relative
intersections of the six supporting lines.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset MeasureTheory
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace HeineShephard.Planar

def D (B : Mat 4) := B 0 1 * B 0 2 * B 1 2

def Q (B : Mat 4) :=
  2 * (X B * Y B + Y B * Z B + Z B * X B) - X B ^ 2 - Y B ^ 2 - Z B ^ 2

def ThreeProbes (B : Mat 4) : Prop := B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 2 2 = 0

def ProbeBounds (B : Mat 4) : Prop :=
  min (Q B / 4) (min (X B * (Y B + Z B - X B))
    (min (Y B * (X B + Z B - Y B)) (Z B * (X B + Y B - Z B)))) ≤ D B * B 3 3 ∧
    D B * B 3 3 ≤ Q B / 2

namespace Probes
open Plucker

variable {p q r a b c : ℝ} {B : Mat 4}

def S (p q r : ℝ) := p*q + q*r + r*p

def lower (p q r : ℝ) :=
  min (S p q r) (min (2*p*(q+r)) (min (2*q*(p+r)) (2*r*(p+q))))

theorem split (h : Triangle B) :
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ X B = q+r ∧ Y B = p+r ∧ Z B = p+q := by
  obtain ⟨hx,hy,hz⟩ := h
  refine ⟨(Y B + Z B - X B)/2, (X B + Z B - Y B)/2, (X B + Y B - Z B)/2, ?_⟩
  exact ⟨by linarith, by linarith, by linarith, by ring, by ring, by ring⟩

theorem bounds_iff (hx : X B = q+r) (hy : Y B = p+r) (hz : Z B = p+q) :
    ProbeBounds B ↔ lower p q r ≤ D B * B 3 3 ∧ D B * B 3 3 ≤ 2*S p q r := by
  have hQ : Q B = 4*S p q r := by unfold Q S; rw [hx,hy,hz]; ring
  unfold ProbeBounds lower
  rw [hQ, hx, hy, hz, show 4*S p q r / 4 = S p q r by ring,
    show 4*S p q r / 2 = 2*S p q r by ring,
    show (q+r)*(p+r+(p+q)-(q+r)) = 2*p*(q+r) by ring,
    show (p+r)*(q+r+(p+q)-(p+r)) = 2*q*(p+r) by ring,
    show (p+q)*(q+r+(p+r)-(p+q)) = 2*r*(p+q) by ring]

theorem pair_estimate (hr : 0 ≤ r) (ha : a ≤ p) (hb : b ≤ q) (hab : 0 ≤ a+b) :
    min (S p q r) (2*r*(p+q)) ≤ S p q r + r*(a+b)-a*b := by
  rcases le_or_gt (a*b) 0 with hz | hz
  · apply (min_le_left _ _).trans
    linarith only [mul_nonneg hr hab,hz]
  have h0 : 0 < a ∧ 0 < b := by
    rcases mul_pos_iff.mp hz with h | h
    · exact h
    · linarith [h.1,h.2]
  rcases le_total a r with h | h
  · apply (min_le_left _ _).trans
    linarith only [mul_nonneg hr h0.1.le,mul_le_mul_of_nonneg_right h h0.2.le]
  rcases le_total b r with h' | h'
  · apply (min_le_left _ _).trans
    linarith only [mul_nonneg hr h0.2.le,mul_le_mul_of_nonneg_left h' h0.1.le]
  apply (min_le_right _ _).trans
  unfold S
  nlinarith only [mul_le_mul (sub_le_sub_right ha r) (sub_le_sub_right hb r)
    (sub_nonneg.mpr h') (sub_nonneg.mpr (h.trans ha))]

theorem chord_estimate (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : -p ≤ a ∧ a ≤ p) (hb : -q ≤ b ∧ b ≤ q) (hc : -r ≤ c ∧ c ≤ r)
    {w : ℝ} (hab : S p q r + r*(a+b)-a*b ≤ w)
    (hac : S p q r + q*(-a-c)-a*c ≤ w) (hcb : S p q r + p*(c-b)+b*c ≤ w) :
    lower p q r ≤ w := by
  rcases le_or_gt 0 (a+b) with h | h
  · have hh := (pair_estimate hr ha.2 hb.2 h).trans hab
    exact le_trans (min_le_min_left _ ((min_le_right _ _).trans (min_le_right _ _))) hh
  rcases le_or_gt 0 (-a-c) with h' | h'
  · have he := pair_estimate hq (neg_le.mp ha.1) (neg_le.mp hc.1)
      (show 0 ≤ -a + -c by linarith)
    rw [show S p r q = S p q r by unfold S; ring] at he
    apply le_trans (min_le_min_left _ ((min_le_right _ _).trans (min_le_left _ _)))
    exact he.trans (by linarith only [hac])
  · have he := pair_estimate hp (neg_le.mp hb.1) hc.2 (show 0 ≤ -b+c by linarith)
    rw [show S q r p = S p q r by unfold S; ring] at he
    apply le_trans (min_le_min_left _ (min_le_left _ _))
    exact he.trans (by linarith only [hcb])

end Probes
end HeineShephard.Planar
