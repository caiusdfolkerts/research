module

public import HeineShephard.Planar.Equality

/-! # The singular four-body stratum

We use a shear of a single column, keeping the determinant zero. Stop at
the first null vector or at a product equality. The inverse shear uses
nonnegative coefficients, so it lifts any realization at the endpoint.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace HeineShephard.Planar

variable {B : Mat 4}

theorem triangle_path {C : ℝ → Mat 4} {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ i j, Continuous fun t => C t i j)
    (h0 : Triangle (C 0)) (he : ¬ Triangle (C a)) :
    ∃ t ∈ Set.Icc (0:ℝ) a, TriangleEquality (C t) := by
  have haux (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hl : f 0 ≤ g 0) (hr : g a < f a) : ∃ t ∈ Set.Icc (0:ℝ) a, f t = g t := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc ha (hf.sub hg).continuousOn
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨sub_nonpos.mpr hl, sub_nonneg.mpr hr.le⟩)
    exact ⟨t, ht, sub_eq_zero.mp he⟩
  have hx : Continuous fun t => X (C t) := (hc _ _).mul (hc _ _)
  have hy : Continuous fun t => Y (C t) := (hc _ _).mul (hc _ _)
  have hz : Continuous fun t => Z (C t) := (hc _ _).mul (hc _ _)
  rcases le_or_gt (X (C a)) (Y (C a) + Z (C a)) with hx' | hx'
  · rcases le_or_gt (Y (C a)) (X (C a) + Z (C a)) with hy' | hy'
    · have hz' : X (C a) + Y (C a) < Z (C a) :=
        lt_of_not_ge fun h => he ⟨hx', hy', h⟩
      obtain ⟨t, ht, hh⟩ := haux _ _ hz (hx.add hy) h0.2.2 hz'
      exact ⟨t,ht,Or.inr (Or.inr hh)⟩
    · obtain ⟨t, ht, hh⟩ := haux _ _ hy (hx.add hz) h0.2.1 hy'
      exact ⟨t,ht,Or.inr (Or.inl hh)⟩
  · obtain ⟨t, ht, hh⟩ := haux _ _ hx (hy.add hz) h0.1 hx'
    exact ⟨t,ht,Or.inl hh⟩

theorem singular_positive (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hd : B.det = 0) (ht : Triangle B) (hp : ∀ i, 0 < B i i) :
    Realized B := by
  have hp' : 0 < B 0 1 := by
    rcases (hn 0 1).eq_or_lt with h | h
    · have hh := hi.minor hb hn 0 1
      rw [← h, zero_pow (by decide)] at hh
      exact False.elim ((mul_pos (hp _) (hp _)).not_ge hh)
    · exact h
  obtain ⟨a, ha, hz, hpos⟩ := hi.null_step hb hn 0 1 (hp _) hp'
  let r (t : ℝ) (k : Fin 4) := if k = 0 then t else 0
  let V (t : ℝ) (k : Fin 4) := unitVec k - r t k • unitVec 1
  let C (t : ℝ) := gram B (V t)
  have hs (t) : (C t).IsSymm := gram_symm hb _
  have hc (k l) : Continuous fun t => C t k l := by
    simp only [C, gram_apply, V, r, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, pairing_unitVec]
    split_ifs <;> fun_prop
  have hc0 : C 0 = B := by
    ext i j
    simp only [C, gram_apply, V, r, ite_self, zero_smul, sub_zero, pairing_unitVec]
  have hca : C a 0 0 = 0 := by simpa [C, gram_apply, V, r] using hz
  have hnn (t : ℝ) (hle : t ≤ a) : Nonnegative (C t) := by
    have hv : V t 0 = V a 0 + (a-t) • unitVec 1 := by simp [V,r]; module
    have hrow (j : Fin 4) : 0 ≤ B.toBilin'Aux (V t 0) (unitVec j) := by
      rw [hv, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, pairing_unitVec]
      exact add_nonneg (by simpa [V,r] using hpos j) (mul_nonneg (sub_nonneg.mpr hle) (hn _ _))
    have hr (j : Fin 4) : 0 ≤ C t 0 j := by
      by_cases hj : j = 0
      · subst j
        rw [show C t 0 0 = B.toBilin'Aux (V t 0) (V t 0) from rfl, hv]
        have hp1 : 0 ≤ B.toBilin'Aux (V a 0) (unitVec 1) := by simpa [V,r] using hpos 1
        have hp0 : B.toBilin'Aux (V a 0) (V a 0) = 0 := hca
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hp0, pairing_symm hb (unitVec 1) (V a 0), pairing_unitVec]
        have h1 := hn 1 1
        have h2 := sub_nonneg.mpr hle
        positivity
      · simpa [C, gram_apply, V, r, hj] using hrow j
    intro k l
    by_cases hk : k = 0
    · rw [hk]; exact hr _
    by_cases hl : l = 0
    · rw [hl, symm_entry (hs t)]; exact hr _
    simpa only [C, gram_apply, V, r, ite_eq_right hk, ite_eq_right hl, zero_smul, sub_zero, pairing_unitVec] using hn k l
  have hr (t : ℝ) (ht' : 0 ≤ t) (h : Realized (C t)) : Realized B := by
    apply h.of_gram (fun k => unitVec k + r t k • unitVec 1)
    · intro k l
      exact add_nonneg (unitVec_nonneg _ _) (mul_nonneg
        (show 0 ≤ r t k by unfold r; split; exact ht'; exact le_rfl) (unitVec_nonneg _ _))
    · intro k l
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        pairing_unitVec, C, gram_apply, V, show r t 1 = 0 by simp [r], zero_smul, sub_zero,
        map_sub, LinearMap.sub_apply]
      ring
  by_cases he : Triangle (C a)
  · have hd' : (C a).det = 0 := by rw [show C a = gram B (V a) from rfl, gram_eq,
      det_mul, det_mul, hd, mul_zero, zero_mul]
    exact hr a ha.le (singular_null (hs a) (hnn a le_rfl) (hi.pullback _) hd' he hca)
  · obtain ⟨t, ht', hh⟩ := triangle_path ha.le hc (by rwa [hc0]) he
    exact hr t ht'.1 (hh.realize (hs t) (hnn t ht'.2) (hi.pullback _))

theorem singular_realize (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hd : B.det = 0) (ht : Triangle B) : Realized B := by
  by_cases hp : ∀ i, 0 < B i i
  · exact singular_positive hb hn hi hd ht hp
  · push Not at hp
    obtain ⟨i,hi'⟩ := hp
    exact singular_null hb hn hi hd ht (le_antisymm hi' (hn i i))

/-- Proposition 3.5(1). -/
theorem four_singular (hb : B.IsSymm) (hn : Nonnegative B) (hd : B.det = 0) :
    IsMixedArea B ↔ AtMostOnePositive B ∧ Triangle B := by
  constructor
  · intro h
    exact ⟨h.one_positive hb (by decide), Realized.triangle ((isMixedArea_iff_matrix hb).mp h)⟩
  · rintro ⟨hi,ht⟩
    exact (singular_realize hb hn ((indexOne_iff hb).mpr hi) hd ht).isMixed

end HeineShephard.Planar
