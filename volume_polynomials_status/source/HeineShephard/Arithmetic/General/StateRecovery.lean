module

public import HeineShephard.Arithmetic.General.PrintedCubic
public import HeineShephard.Arithmetic.General.VirtualValues
public import HeineShephard.Arithmetic.General.Calibration

/-!
# Recovering both families of planar states up to translation

This supplements the geometric converse on p. 33 of *The Heine–Shephard
problem*. Contraction determines all widths. A body with those widths
has the same mixed area against every centrally symmetric test body as
the centred solution. Equality of the diagonal areas and cancellation
against a retained state then recover the body up to translation,
including when the deficit has zero area.
-/

@[expose] public section
noncomputable section

open VolumePolynomials VolumePolynomials.BodySupport MixedVolume

namespace HeineShephard.Arithmetic.General

private def reflection : P2 →L[ℝ] P2 := (-1 : ℝ) • ContinuousLinearMap.id ℝ P2

private theorem support_reflection (A : K2) (l : L2) :
    support (mapBody reflection A) l = support A (-l) := by
  rw [SeriesSupport.support_map]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp [reflection]

private theorem polar_reflection (A B : K2) :
    polar (mapBody reflection A) (mapBody reflection B) = polar A B := by
  rw [polar_map]
  have hd : |LinearMap.det reflection.toLinearMap| = 1 := by
    change |LinearMap.det ((-1 : ℝ) • (LinearMap.id : P2 →ₗ[ℝ] P2))| = 1
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, abs_neg, abs_one, one_pow]
  rw [hd, one_mul]

/-- Against a symmetric body the polar form depends only on the widths
of its first argument. The body need not have interior. -/
theorem polar_eq_of_breadth_eq {A B T : K2}
    (hw : ∀ l : L2, breadth A l = breadth B l)
    (hs : ∀ l : L2, support T (-l) = support T l) :
    polar A T = polar B T := by
  have ht : mapBody reflection T = T := by
    apply SeriesSupport.ext
    intro l
    rw [support_reflection, hs]
  have he : A + mapBody reflection A = B + mapBody reflection B := by
    apply SeriesSupport.ext
    intro l
    rw [SeriesSupport.support_add, SeriesSupport.support_add, support_reflection,
      support_reflection]
    exact hw l
  have hr (X : K2) : polar (mapBody reflection X) T = polar X T := by
    simpa only [ht] using polar_reflection X T
  have h := congrArg (fun X => polar X T) he
  simp only [polar_add_left, hr] at h
  linarith

variable {s m : ℕ} {e : Program s m} [Proper e] {Z : State m → K2}

/-- All states of a solution of the mixed-area tests agree with the
canonical centred states up to separate translations. -/
theorem MixedData.recover (hz : MixedData e Z) (j : State m) :
    ∃ v : P2, Z j = translateBody v (states e j) := by
  have hv := Virtual.valid e
  have he := empty_of_mixed hv hz
  have ha : 0 < Arithmetic.area (Z (anchor e)) := by
    have ha' := target_area hv
    change 0 < (areaQ e (anchor e) (anchor e) : ℝ) at ha'
    rw [hz.area, polar_self] at ha'
    linarith
  obtain ⟨_, _, _, _, _, hs, hi, ht⟩ := hv
  have hr := recurrence_of_tests ha (fun i => (hz.seed_test i).mp (hs i))
    (fun i b k => (hz.image_test i b k).mp (hi i b k))
    (fun i k => (hz.state_test i k).mp (ht i k))
  have hmix (i k : State m) :
      polar (Z i) (states e k) = polar (states e i) (states e k) := by
    apply polar_eq_of_breadth_eq
    · intro l
      rw [recurrence_unique hr, states_breadth he]
    · intro l
      rw [states_support he, states_support he, series_even]
  apply polar_rigidity_anchor (retained_area he (anchor_ne e))
  · exact (hmix j j).symm
  · rw [polar_comm (states e j), hmix, ← (states_mixed he).area, hz.area]
  · exact (hmix _ _).symm

namespace Printed

/-- In the normalisation of (6.3), the recovered support function is
the signed substitution LK plus a linear functional. The matrix in the
code uses the row-vector convention, so the coefficient Lⱼᵢ is basis i j. -/
theorem recover_support (hp : StrictRow e) (hz : MixedData e Z) (j : State m) :
    ∃ v : P2, ∀ l : L2,
      support ((factor e : ℝ) • Z j) l =
        l v + ∑ i, (basis e i j : ℝ) * support (K e i) l := by
  obtain ⟨v, hv⟩ := hz.recover j
  have hc : 0 < (factor e : ℝ) := Rat.cast_pos.mpr (factor_pos e)
  refine ⟨(factor e : ℝ) • v, fun l => ?_⟩
  rw [SeriesSupport.support_smul _ _ hc.le, hv, SeriesSupport.support_translate,
    states_support (empty_of_mixed (Virtual.valid e) hz), ← support_linear, mul_add,
    map_smul, smul_eq_mul, Finset.mul_sum]
  simp only [K_eq e hp, SeriesSupport.support_smul _ _ hc.le, mul_left_comm (factor e : ℝ)]

/-- The conclusion holds for both copies in *every* calibrated diagram.
No assumption on the area of the deficit state is required. -/
theorem recover_both (hp : StrictRow e) {B C : State m → K2}
    (h : (target e).Fits (place B C digit (fun _ => q s))) (j : State m) :
    ∃ u v : P2, ∀ l : L2,
      support ((factor e : ℝ) • B j) l =
        l u + ∑ i, (basis e i j : ℝ) * support (K e i) l ∧
      support ((factor e : ℝ) • C j) l =
        l v + ∑ i, (basis e i j : ℝ) * support (K e i) l := by
  have hv := Virtual.valid e
  have hb := (target_data hv B).mp (h.data (target_area hv))
  obtain ⟨u, hu⟩ := recover_support hp hb j
  obtain ⟨w, hw⟩ := h.same (target_area hv) j
  refine ⟨u, (factor e : ℝ) • w + u, fun l => ⟨hu l, ?_⟩⟩
  have hc : 0 < (factor e : ℝ) := Rat.cast_pos.mpr (factor_pos e)
  have he := hu l
  rw [SeriesSupport.support_smul _ _ hc.le] at he
  rw [SeriesSupport.support_smul _ _ hc.le, hw, SeriesSupport.support_translate, mul_add,
    he, map_add, map_smul, smul_eq_mul, add_assoc]

/-- At the scale of the printed polynomial, both copies of every state
have the support function of LK modulo a linear term. The premise is
realisation of the rational cubic in the frame fixed on pp. 32–33. -/
theorem recover_realization (hp : StrictRow e) {B C : State m → K2}
    (h : Realizes (place B C digit (fun _ => q s) ∘ coordinates)
      (realArray (polynomial e))) (j : State m) :
    ∃ u v : P2, ∀ l : L2,
      support (B j) l = l u + ∑ i, (basis e i j : ℝ) * support (K e i) l ∧
      support (C j) l = l v + ∑ i, (basis e i j : ℝ) * support (K e i) l := by
  let down (X : State m → K2) (i : State m) := (factor e : ℝ)⁻¹ • X i
  have hu : Realizes (place (down B) (down C) digit (fun _ => q s) ∘ coordinates)
      (cubic coordinates (target e).table) := by
    rw [polynomial_cast, base_cast] at h
    let f := z e ∘ coordinates
    have hf (i) : 0 < f i := z_pos e _
    have hd := stretch_realizes (fun i => (inv_pos.mpr (hf i)).le) h
    have cancel (a : Coefficients (size s m) 3) :
        stretch (fun i => (f i)⁻¹) (stretch f a) = a := by
      funext β
      simp only [stretch, mul_assoc, inv_pow, Finset.prod_inv_distrib]
      have hd' : 0 < ∏ i, f i ^ (β.1 i : ℕ) :=
        Finset.prod_pos (fun i _ => pow_pos (hf i) _)
      rw [mul_inv_cancel₀ hd'.ne', mul_one]
    have unscale :
        (fun i => (f i)⁻¹ • (place B C digit (fun _ => q s) ∘ coordinates) i) =
          place (down B) (down C) digit (fun _ => q s) ∘ coordinates := by
      funext i
      simp only [f, Function.comp_apply]
      cases coordinates i <;>
        simp [place, down, Bplane, Cplane, mapBody_smul, z, variableScale]
    rw [unscale, cancel] at hd
    exact hd
  have ht : (target e).Fits (place (down B) (down C) digit (fun _ => q s)) := by
    intro i k t
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      cubic_recovers coordinates (Diagram.symmetric (target_symm (Virtual.valid e))) hu i k t
  have hf : 0 < (factor e : ℝ) := Rat.cast_pos.mpr (factor_pos e)
  simpa only [down, smul_smul, mul_inv_cancel₀ hf.ne', one_smul] using recover_both hp ht j

end Printed

end HeineShephard.Arithmetic.General
