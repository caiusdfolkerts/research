module

public import HeineShephard.Certificates.QuadraticModule
public import HeineShephard.Certificates.Riesz
public import Mathlib.Tactic.Linarith

/-!
# Separation over the rationals

A polynomial without a strict certificate admits a normalized positive
functional taking a nonpositive value on it. We enlarge the quadratic
module by the ray through its negative, then extend the scalar functional
on constants by the rational version of the Riesz extension lemma.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Certificates

open MvPolynomial

variable {ι J : Type} [Fintype J]
variable {g : J → MvPolynomial ι ℚ} {p : MvPolynomial ι ℚ}

/-- Normalized rational-linear functionals, written in coordinates for the
topology of pointwise convergence. -/
structure State (g : J → MvPolynomial ι ℚ) (φ : MvPolynomial ι ℚ → ℝ) : Prop where
  one : φ 1 = 1
  add (a b) : φ (a + b) = φ a + φ b
  scale (r : ℚ) (a) : φ (C r * a) = (r : ℝ) * φ a
  positive (a) : Represented g a → 0 ≤ φ a

namespace State

variable {φ : MvPolynomial ι ℚ → ℝ}

theorem zero (h : State g φ) : φ 0 = 0 := by
  simpa using h.scale 0 0

theorem constant (h : State g φ) (r : ℚ) : φ (C r) = (r : ℝ) := by
  simpa [h.one] using h.scale r 1

theorem neg (h : State g φ) (a) : φ (-a) = -φ a := by
  exact eq_neg_of_add_eq_zero_left (by rw [← h.add, neg_add_cancel, h.zero])

theorem sub (h : State g φ) (a b) : φ (a - b) = φ a - φ b := by
  rw [sub_eq_add_neg, h.add, h.neg, sub_eq_add_neg]

end State

def enlarged (g : J → MvPolynomial ι ℚ) (p : MvPolynomial ι ℚ) :
    PointedCone ℚ (MvPolynomial ι ℚ) where
  carrier := {q | ∃ r : ℚ, 0 ≤ r ∧ Represented g (q + C r * p)}
  zero_mem' := ⟨0, le_rfl, by simpa using (Represented.zero (g := g))⟩
  add_mem' := by
    rintro a b ⟨r, hr, h⟩ ⟨s, hs, k⟩
    refine ⟨r + s, add_nonneg hr hs, ?_⟩
    convert h.add k using 1
    rw [map_add, add_mul]
    ac_rfl
  smul_mem' := by
    rintro ⟨c, hc⟩ a ⟨r, hr, h⟩
    refine ⟨c * r, mul_nonneg hc hr, ?_⟩
    change Represented g (c • a + C (c * r) * p)
    rw [smul_eq_C_mul, map_mul, mul_assoc, ← mul_add]
    exact h.scale hc

theorem mem_enlarged {q : MvPolynomial ι ℚ} (h : Represented g q) :
    q ∈ enlarged g p := ⟨0, le_rfl, by simpa using h⟩

theorem neg_mem_enlarged : -p ∈ enlarged g p :=
  ⟨1, zero_le_one, by simpa using (Represented.zero (g := g))⟩

variable [Fintype ι]

/-- If the new cone contains a negative constant, clearing its multiplier
produces a rational certificate. The zero multiplier case is included. -/
theorem HasBall.certified_of_negative (hg : HasBall g) {c : ℚ} (hc : c < 0)
    (h : C c ∈ enlarged g p) : Certified g p := by
  obtain ⟨r, hr, h⟩ := h
  rcases hr.eq_or_lt with hzero | hpos
  · subst r
    have hm : Represented g (C c) := by simpa using h
    obtain ⟨N, hN, _, hplus⟩ := hg.orderBound p
    have hr : 0 ≤ (N + 1) / (-c) := div_nonneg (by positivity) (neg_nonneg.mpr hc.le)
    refine ⟨1, zero_lt_one, ?_⟩
    have he : (N + 1) / (-c) * c = -(N + 1) := by field_simp [hc.ne]
    convert hplus.add (hm.scale hr) using 1
    rw [← map_mul, he, map_neg, map_add, map_one]
    ring
  · refine ⟨-(r⁻¹ * c), neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hpos) hc), ?_⟩
    convert h.scale (inv_pos.mpr hpos).le using 1
    rw [map_neg, map_mul, mul_add, ← mul_assoc, ← map_mul C r⁻¹ r, inv_mul_cancel₀ hpos.ne',
      map_one, one_mul]
    ring

theorem HasBall.separate (hg : HasBall g) (hp : ¬Certified g p) :
    ∃ φ : MvPolynomial ι ℚ → ℝ, State g φ ∧ φ p ≤ 0 := by
  let U := LinearMap.range (Algebra.linearMap ℚ (MvPolynomial ι ℚ))
  let L := (aeval (0 : ι → ℝ) : MvPolynomial ι ℚ →ₐ[ℚ] ℝ).toLinearMap
  have hc (c : ℚ) : L (C c) = c := by
    change aeval _ (C c) = _
    rw [aeval_C]
    rfl
  have hcU (c : ℚ) : C c ∈ U := ⟨c, rfl⟩
  have hpos : ∀ x : U, (x : MvPolynomial ι ℚ) ∈ enlarged g p → 0 ≤ L x := by
    rintro ⟨x, c, rfl⟩ h
    change 0 ≤ L (C c)
    rw [hc, Rat.cast_nonneg]
    exact le_of_not_gt fun hneg => hp (hg.certified_of_negative hneg h)
  have hdense (y : MvPolynomial ι ℚ) : ∃ x : U, (x : MvPolynomial ι ℚ) + y ∈ enlarged g p := by
    obtain ⟨N, _, _, h⟩ := hg.orderBound y
    exact ⟨⟨C N, hcU N⟩, mem_enlarged h⟩
  obtain ⟨f, hf, hpositive⟩ := riesz_extension (enlarged g p) (L.toPMap U) hpos hdense
  refine ⟨f, ⟨?_, f.map_add, ?_, fun a h => hpositive a (mem_enlarged h)⟩, ?_⟩
  · have ht : f (C 1) = L (C 1) := hf ⟨C 1, hcU 1⟩
    rw [hc] at ht
    simpa using ht
  · intro r a
    rw [← smul_eq_C_mul, map_smul, Rat.smul_def]
  · simpa using hpositive (-p) neg_mem_enlarged

end HeineShephard.Certificates
