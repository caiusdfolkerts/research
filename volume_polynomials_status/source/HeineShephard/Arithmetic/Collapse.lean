module

public import HeineShephard.Arithmetic.Cross
public import Mathlib.Algebra.Order.Field.Pointwise
public import VolumePolynomials.BodyOperations
public import VolumePolynomials.LinearFrame
public import VolumePolynomials.PlanarLinearExtrusion

/-!
# Collapsing a reference body to a single segment

The stretch is allowed to be singular. No positivity assumption on the
intrinsic measure of either body or its projection is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory VolumePolynomials VolumePolynomials.PlanarExtrusion Set
open scoped Pointwise ENNReal

namespace HeineShephard.Arithmetic.Cross

variable {d k : ℕ}

def stretch (b : ℝ) : (ℝ × Space d) →L[ℝ] (ℝ × Space d) where
  toFun p := (b * p.1, p.2)
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' r p := by ext <;> simp [mul_left_comm]
  cont := by fun_prop

theorem fiber_stretch (b : ℝ) (C : Set (ℝ × Space d)) (y : Space d) :
    fiber (stretch b '' C) y = b • fiber C y := by
  ext x
  constructor
  · rintro ⟨⟨u, v⟩, huv, he⟩
    have hv : v = y := congrArg Prod.snd he
    subst v
    exact ⟨u, huv, congrArg Prod.fst he⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u, y), hu, rfl⟩

theorem projection_stretch (b : ℝ) (C : Set (ℝ × Space d)) :
    projection (stretch b '' C) = projection C := by
  rw [projection, image_image]
  rfl

theorem volume_stretch (C : Set (ℝ × Space d)) (hC : IsCompact C)
    {b : ℝ} (hb : 0 ≤ b) :
    volume.real (stretch b '' C) = b * volume.real C := by
  have h : volume (stretch b '' C) = ENNReal.ofReal b * volume C := by
    calc
      volume (stretch b '' C) = ∫⁻ y, volume (fiber (stretch b '' C) y) :=
        Measure.prod_apply_symm (hC.image (stretch b).continuous).measurableSet
      _ = ∫⁻ y, ENNReal.ofReal b * volume (fiber C y) := by
        apply lintegral_congr
        intro y
        rw [fiber_stretch, Measure.addHaar_smul_of_nonneg volume hb,
          Module.finrank_self, pow_one]
      _ = ENNReal.ofReal b * volume C := by
        have hm : Measurable (fun y => volume (fiber C y)) :=
          measurable_measure_prodMk_right hC.measurableSet
        rw [lintegral_const_mul _ hm]
        congr 1
        exact (Measure.prod_apply_symm hC.measurableSet).symm
  rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb]
  rfl

def extrusion (a : ℝ) (ha : 0 ≤ a) : ConvexBody (ℝ × Space d) where
  carrier := horizontal a
  convex' := (convex_Icc 0 a).prod (convex_singleton (0 : Space d))
  isCompact' := horizontal_compact _
  nonempty' := ⟨(0,0), ⟨le_rfl, ha⟩, rfl⟩

theorem smul_extrusion {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    ((z • extrusion (d := d) a ha : ConvexBody (ℝ × Space d)) : Set (ℝ × Space d)) =
      horizontal (z * a) := by
  have hI : z • Icc (0 : ℝ) a = Icc 0 (z*a) := by
    rw [LinearOrderedField.smul_Icc hz, mul_zero]
  change z • (Icc 0 a ×ˢ {(0 : Space d)}) = Icc 0 (z*a) ×ˢ {0}
  rw [← hI]
  ext p
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hx, hy⟩, rfl⟩
    change y = 0 at hy
    subst y
    exact ⟨⟨x, hx, rfl⟩, smul_zero _⟩
  · rcases p with ⟨u,v⟩
    rintro ⟨⟨x,hx,hxu⟩, hv⟩
    change z • x = u at hxu
    change v = 0 at hv
    subst u v
    exact ⟨(x,0), ⟨hx, rfl⟩, Prod.ext rfl (smul_zero _)⟩

def collapse (K : ConvexBody (ℝ × Space k)) : ConvexBody (ℝ × Space d) :=
  extrusion (volume.real (K : Set (ℝ × Space k))) measureReal_nonneg

def stretchOf (K : ConvexBody (ℝ × Space k)) : (ℝ × Space d) →L[ℝ] (ℝ × Space d) :=
  stretch (volume.real (projection (K : Set (ℝ × Space k))))

theorem projection_smul (z : ℝ) (C : Set (ℝ × Space k)) :
    projection (z • C) = z • projection C := by
  exact Set.image_smul_comm Prod.snd z C (fun _ => rfl)

/-- The volume identity used in (6.2), with the determinant of the change
of coordinates kept separate. -/
theorem collapse_formula (K : ConvexBody (ℝ × Space k))
    (L : ConvexBody (ℝ × Space d)) {z : ℝ} (hz : 0 < z) :
    volume.real (planeSum (L : Set (ℝ × Space d)) (z • (K : Set (ℝ × Space k)))) =
      z ^ k * volume.real ((mapBody (stretchOf K) L + z • collapse K :
        ConvexBody (ℝ × Space d)) : Set (ℝ × Space d)) := by
  have h1 : volume.real (z • (K : Set (ℝ × Space k))) =
      z ^ (k+1) * volume.real (K : Set (ℝ × Space k)) := by
    simp only [measureReal_def, Measure.addHaar_smul_of_nonneg volume hz.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hz.le _)]
    simp [Space, add_comm]
  have h2 : volume.real (z • projection (K : Set (ℝ × Space k))) =
      z ^ k * volume.real (projection (K : Set (ℝ × Space k))) := by
    simp only [measureReal_def, Measure.addHaar_smul_of_nonneg volume hz.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hz.le _)]
    simp [Space]
  rw [realVolume_planeSum L.isCompact (K.isCompact.smul z) L.convex (K.convex.smul z),
    projection_smul, h1, h2, ConvexBody.coe_add, collapse, smul_extrusion _ hz,
    realVolume_add_horizontal (mapBody (stretchOf K) L).isCompact
      (mapBody (stretchOf K) L).convex (mul_nonneg hz.le measureReal_nonneg),
    stretchOf, coe_mapBody, projection_stretch, volume_stretch _ L.isCompact measureReal_nonneg]
  ring

end HeineShephard.Arithmetic.Cross
