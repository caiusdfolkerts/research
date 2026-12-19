module

public import VolumePolynomials.LinearFrame
public import VolumePolynomials.OneBody
public import VolumePolynomials.PositiveVolumePolynomial
public import VolumePolynomials.RealizationCone

/-!
# Realizations in product frames

A choice of coordinates changes Lebesgue volume by one positive scalar.
Absorb this factor by a common dilation of all bodies. This also lets us
add the stabilizing coordinates without using a particular enumeration of
a sum of finite index types.
-/

@[expose] public section
noncomputable section
open Module MeasureTheory Set VolumePolynomials
open scoped BigOperators Pointwise

namespace HeineShephard.Arithmetic

variable {n d k : ℕ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def mix (K : Fin n → ConvexBody E) (t : Fin n → ℝ) : ConvexBody E :=
  ∑ i, t i • K i

theorem mix_map (f : E →L[ℝ] F) (K : Fin n → ConvexBody E) (t : Fin n → ℝ) :
    mix (fun i => mapBody f (K i)) t = mapBody f (mix K t) := by
  simp only [mix]
  rw [show mapBody f (∑ i, t i • K i) = ∑ i, mapBody f (t i • K i) from
    map_sum (mapBodyHom f) _ _]
  simp only [mapBody_smul]

theorem mix_add_single (K : Fin n → ConvexBody E) (i : Fin n)
    (C : ConvexBody E) (t : Fin n → ℝ) :
    mix (fun j => K j + if j = i then C else 0) t = mix K t + t i • C := by
  simp [mix, smul_add, Finset.sum_add_distrib]

theorem locus_of_product [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (hd : 0 < d) (hE : finrank ℝ E = d)
    {c : Coefficients n d} (K : Fin n → ConvexBody E) {a : ℝ} (ha : 0 < a)
    (h : ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      evaluate c t = a * volume.real (mix K t : Set E)) :
    c ∈ VolumeLocus n d := by
  let T := (LinearEquiv.ofFinrankEq (R := ℝ) E (Space d)
    (by simpa [Space] using hE)).toContinuousLinearEquiv
  let J : ℝ := LinearFrame.volumeFactor T
  have hJ : 0 < J := by exact_mod_cast LinearFrame.volumeFactor_pos T
  have hfac := mul_pos ha hJ
  have hK : (a * J)⁻¹ • c ∈ VolumeLocus n d := by
    let L := fun i => mapBody T.toContinuousLinearMap (K i)
    refine ⟨L, ?_⟩
    intro s hs
    rw [evaluate_eq_polynomial_eval]
    refine polynomial_volume_eq_of_positive volume L _ ?_ s hs
    intro t ht
    rw [← evaluate_eq_polynomial_eval]
    change evaluate _ t = volumeFunction (fun i => mapBody T.toContinuousLinearMap (K i)) t
    rw [evaluate_smul, h t ht,
      LinearFrame.realVolume_eq_factor_mul_image T (mix K t : Set E)]
    have heq : volumeFunction (fun i => mapBody T.toContinuousLinearMap (K i)) t =
        volume.real (T '' (mix K t : Set E)) := by
      change volume.real (mix (fun i => mapBody T.toContinuousLinearMap (K i)) t :
        Set (Space d)) = _
      rw [mix_map]
      rfl
    rw [heq, ← mul_assoc a (LinearFrame.volumeFactor T : ℝ), inv_mul_cancel_left₀ hfac.ne']
  simpa only [smul_smul, mul_inv_cancel₀ hfac.ne', one_smul] using
    smul_mem_volumeLocus hd hK hfac.le

/-- The sum of the two complementary coordinate copies is a Cartesian product. -/
theorem complementary_sum (C : ConvexBody E) (D : ConvexBody F) :
    ((mapBody (ContinuousLinearMap.inl ℝ E F) C +
      mapBody (ContinuousLinearMap.inr ℝ E F) D : ConvexBody (E × F)) : Set (E × F)) =
        (C : Set E) ×ˢ (D : Set F) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, he⟩
    change (a, (0 : F)) + ((0 : E), b) = (x, y) at he
    have hx : a = x := by simpa using congrArg Prod.fst he
    have hy : b = y := by simpa using congrArg Prod.snd he
    exact ⟨hx ▸ ha, hy ▸ hb⟩
  · rintro ⟨hx, hy⟩
    exact ⟨(x, 0), ⟨x, hx, rfl⟩, (0, y), ⟨y, hy, rfl⟩, by simp⟩

/-- Forward part of (6.2). No bound on the exponent of the selected
variable is needed in this direction. -/
theorem stabilize_forward (hd : 0 < d) {c : Coefficients n d}
    {c' : Coefficients n (d+k)} (i : Fin n)
    (he : ∀ t, evaluate c' t = t i ^ k * evaluate c t) (hc : c ∈ VolumeLocus n d) :
    c' ∈ VolumeLocus n (d+k) := by
  obtain ⟨K, hK⟩ := hc
  let C := fun j => mapBody (ContinuousLinearMap.inl ℝ (Space d) (Space k)) (K j)
  let D := mapBody (ContinuousLinearMap.inr ℝ (Space d) (Space k)) (unitCube k)
  apply locus_of_product (by omega) (by simp [Space]) (fun j => C j + if j = i then D else 0)
    (a := 1) zero_lt_one
  intro t ht
  dsimp only [C, D]
  rw [mix_add_single, mix_map, ← mapBody_smul, complementary_sum, one_mul,
    measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
  change evaluate c' t = volumeFunction K t * bodyVolume (t i • unitCube k)
  rw [he, hK t (fun j => (ht j).le), bodyVolume_smul _ (ht i).le, bodyVolume_unitCube, mul_one, mul_comm]

end HeineShephard.Arithmetic
