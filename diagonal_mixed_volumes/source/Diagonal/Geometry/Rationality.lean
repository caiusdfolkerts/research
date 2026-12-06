module

public import Diagonal.Geometry
public import Diagonal.Geometry.IntervalTests
public import Mathlib.Logic.Encodable.Pi

@[expose] public section

/-!
# An executable enumeration of rational diagonal inequalities

A certificate inspects only a finite list of rational coefficient approximants.
The upper and lower evaluations use the coordinate error enclosure from the
previously verified finite nets. Every rational bound strictly above the geometric
optimum receives a certificate. No exact evaluation of polytope volumes is required
by the enumeration.
-/

open VolumePolynomials Set Filter
open scoped BigOperators Topology

namespace Diagonal.Geometry.RationalTests

open Diagonal.Separation (energy)
open IntervalTests (Admitted upper lower)

abbrev Labels (n d : ℕ) := MultiIndex n d

def mRat {n d : ℕ} (i : Labels n d) : ℚ := multiplicity i

def admitted {n d : ℕ} (J : Finset (Labels n d)) (w : Labels n d → ℚ) (a : ℚ)
    (k : ℕ) : Prop :=
  Admitted mRat J w a (RationalCoefficientNets.coefficientNet n d d k)
    (RationalCoefficientNets.netError n d d k)

instance {n d : ℕ} (J : Finset (Labels n d)) (w : Labels n d → ℚ) (a : ℚ) (k : ℕ) :
    Decidable (admitted J w a k) := by
  unfold admitted
  infer_instance

private abbrev bounded (n d : ℕ) : Set (Coefficients n d) :=
  boundedVolumeLocus n d (Icc (fun _ => -(d : ℝ)) (fun _ => (d : ℝ)))

private theorem covers {n d : ℕ} (k : ℕ) {x : Coefficients n d} (hx : x ∈ bounded n d) :
    ∃ q ∈ RationalCoefficientNets.coefficientNet n d d k,
      ∀ i, |(q i : ℝ) - x i| ≤ (RationalCoefficientNets.netError n d d k : ℝ) := by
  obtain ⟨q, hq, hdist⟩ := RationalCoefficientNets.coefficientNet_covers n d d k
    (WithLp.toLp 2 x) ⟨x, hx, rfl⟩
  refine ⟨q, hq, fun i => ?_⟩
  have H := (PiLp.dist_apply_le (WithLp.toLp 2 x) (QuadraticSeparation.ofRat q) i).trans hdist
  change dist (x i) (q i : ℝ) ≤ _ at H
  simpa only [Real.dist_eq, abs_sub_comm (q i : ℝ)] using H

private theorem near {n d : ℕ} (k : ℕ) (q : Labels n d → ℚ)
    (hq : q ∈ RationalCoefficientNets.coefficientNet n d d k) :
    ∃ y ∈ bounded n d,
      ∀ i, |(q i : ℝ) - y i| ≤ (RationalCoefficientNets.netError n d d k : ℝ) := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hdist⟩ := RationalCoefficientNets.coefficientNet_near n d d k q hq
  refine ⟨y, hy, fun i => ?_⟩
  exact (PiLp.dist_apply_le (QuadraticSeparation.ofRat q) (WithLp.toLp 2 y) i).trans hdist

private theorem rawOrd {n d : ℕ} (i : Labels n d) (a : ℝ) (v : Coefficients n d) :
    (a • ordinary v) i / (mRat i : ℝ) = (a • v) i := by
  have hp : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
  simp only [mRat, ordinary, Pi.smul_apply, smul_eq_mul, Rat.cast_natCast]
  field_simp [hp]

/-- Every admitted test holds for every tuple of actual convex bodies. -/
theorem valid {n d : ℕ} (hd : 0 < d) {v : Coefficients n d} (hv : v ∈ mixedLocus n d)
    {J : Finset (Labels n d)} {w : Labels n d → ℚ} (hw : ∀ i, 0 < w i)
    {a : ℚ} (ha : 0 ≤ a) {k : ℕ} (h : admitted J w a k) :
    (∑ i ∈ J, v i)^2 ≤ (a : ℝ) * energy (IntervalTests.cast w) v := by
  by_cases hv0 : v = 0
  · simp [hv0, energy]
  let c := ordinary v
  have hc : c ∈ VolumeLocus n d := hv
  have hc0 : c ≠ 0 := by
    intro hz
    apply hv0
    funext i
    have H := congrFun hz i
    change (multiplicity i : ℝ) * v i = 0 at H
    exact (mul_eq_zero.mp H).resolve_left (by exact_mod_cast (multiplicity_pos i).ne')
  let s := ∑ i, c i
  have hs : 0 < s := sum_pos_of_nonzero (volumeLocus_coefficients_nonnegative hc) hc0
  let x := s⁻¹ • c
  have hx : x ∈ bounded n d := normalized_mem_explicit_boundedLocus hd hc hs
  have hxs : ∑ i, x i = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  obtain ⟨q, hq, hδ⟩ := covers k hx
  have H := IntervalTests.sound (m := @mRat n d) (w := w)
    (fun i => by unfold mRat; exact_mod_cast multiplicity_pos i) (fun i => (hw i).le) ha h
    (x := x) (fun i => mul_nonneg (inv_nonneg.mpr hs.le) (volumeLocus_coefficients_nonnegative hc i))
    hxs hq hδ
  have he (i) : x i / (mRat i : ℝ) = (s⁻¹ • v) i := rawOrd i s⁻¹ v
  rw [show (fun i => x i / (mRat i : ℝ)) = s⁻¹ • v from funext he, energy_smul] at H
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow] at H
  apply le_of_mul_le_mul_left (a := (s⁻¹)^2) _ (sq_pos_of_pos (inv_pos.mpr hs))
  simpa only [mul_assoc, mul_left_comm (↑a : ℝ)] using H

/-- All rational constants strictly larger than the sharp constant eventually receive a
finite certificate (the statement records existence of the finite level). -/
theorem exists_certificate {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (J : Finset (Labels n d))
    (w : Labels n d → ℚ) (hw : ∀ i, 0 < w i) (a : ℚ)
    (ha : sharpConstant n d J (IntervalTests.cast w) < (a : ℝ)) :
    ∃ k, admitted J w a k := by
  apply IntervalTests.exists_admitted (K := bounded n d)
    (isCompact_boundedVolumeLocus n d isCompact_Icc) mRat w J a
    (RationalCoefficientNets.coefficientNet n d d) (RationalCoefficientNets.netError n d d)
    (RationalCoefficientNets.model n d d).error_tendsto near
  intro y hy hsum
  have hyV := boundedVolumeLocus_subset n d _ hy
  have hyn := volumeLocus_coefficients_nonnegative hyV
  let v : Coefficients n d := fun i => y i / (mRat i : ℝ)
  have he : ordinary v = y := by
    funext i
    have hp : (multiplicity i : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos i).ne'
    simp only [ordinary, v, mRat, Rat.cast_natCast]
    field_simp [hp]
  have hv : v ∈ mixedLocus n d := by
    change ordinary v ∈ VolumeLocus n d
    rwa [he]
  have hv0 : v ≠ 0 := by
    intro hz
    have hyz : y = 0 := by simpa [hz, ordinary] using he.symm
    exact ne_zero_of_sum_one hsum hyz
  have hw' (i) : 0 < IntervalTests.cast w i := by exact_mod_cast hw i
  have Hp := energy_pos hw' hv0
  have H := (sharp_inequality hn hd hv J hw').trans_lt (mul_lt_mul_of_pos_right ha Hp)
  simpa only [upper, lower, add_zero, sub_zero, max_eq_left (hyn _),
    IntervalTests.cast, energy, v] using H

/-- A natural-number code returns a rational test precisely when its finite rational
certificate passes. The net evaluation and all comparisons are executable. -/
abbrev Descriptor (n d : ℕ) := Finset (Labels n d) × (Labels n d → ℚ) × ℚ × ℕ

def enumerate (n d : ℕ) (k : ℕ) : Option (Descriptor n d) :=
  match Encodable.decode (α := Descriptor n d) k with
  | none => none
  | some (J, w, a, l) =>
    if (∀ i, 0 < w i) ∧ 0 ≤ a ∧ admitted J w a l then some (J, w, a, l) else none

theorem enumerate_encode {n d : ℕ} (J : Finset (Labels n d)) (w : Labels n d → ℚ)
    (a : ℚ) (k : ℕ) (hw : ∀ i, 0 < w i) (ha : 0 ≤ a) (hc : admitted J w a k) :
    enumerate n d (Encodable.encode ((J, w, a, k) : Descriptor n d)) = some (J, w, a, k) := by
  simp [enumerate, Encodable.encodek, hw, ha, hc]

/-- A coefficient-only enumerable family of rational diagonal quadratic inequalities,
including arbitrary repeated coefficients and every boundary stratum. -/
theorem realizes_iff_enumerated {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (v : Coefficients n d) :
    (∃ K : Fin n → Body d, Realizes K (ordinary v)) ↔ (∀ i, 0 ≤ v i) ∧
      ∀ (k : ℕ) (J : Finset (Labels n d)) (w : Labels n d → ℚ) (a : ℚ) (l : ℕ),
      enumerate n d k = some (J, w, a, l) →
        (∑ i ∈ J, v i)^2 ≤ (a : ℝ) * energy (IntervalTests.cast w) v := by
  change v ∈ mixedLocus n d ↔ _
  constructor
  · intro hv
    refine ⟨mixedLocus_nonneg hv, ?_⟩
    intro k J w a l hk
    unfold enumerate at hk
    split at hk
    · contradiction
    · split at hk
      · obtain ⟨hw, ha, hcert⟩ := ‹(∀ _, _) ∧ _ ∧ _›
        cases hk
        exact valid hd hv hw ha hcert
      · contradiction
  · rintro ⟨hpos, hall⟩
    apply (mixedLocus_iff_full_sharp hn hd v).mpr ⟨hpos, ?_⟩
    intro w hw
    by_cases hz : v = 0
    · simp [hz, energy]
    let W := IntervalTests.cast w
    have hw' (i) : 0 < W i := by dsimp [W, IntervalTests.cast]; exact_mod_cast hw i
    have hE := energy_pos hw' hz
    by_contra! hfail
    have hgap : sharpConstant n d Finset.univ W <
        (∑ i, v i)^2 / energy W v := (lt_div_iff₀ hE).mpr hfail
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hgap
    obtain ⟨l, hl⟩ := exists_certificate hn hd Finset.univ w hw a ha
    obtain ⟨z, _, hval, _⟩ := sharpConstant_attained n d hn hd Finset.univ hw'
    have hC : 0 ≤ sharpConstant n d Finset.univ W := by
      rw [hval]
      exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (hw' i).le (sq_nonneg _))
    have ha0 : 0 ≤ a := by exact_mod_cast (hC.trans ha.le)
    have H := hall _ Finset.univ w a l (enumerate_encode _ _ _ _ hw ha0 hl)
    exact (not_le_of_gt ((lt_div_iff₀ hE).mp ha')) H

end Diagonal.Geometry.RationalTests
