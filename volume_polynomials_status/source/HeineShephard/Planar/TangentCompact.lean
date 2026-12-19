module

public import HeineShephard.Planar.WeakSlope

/-! Construction of the tangent-length measure on arbitrary planar bodies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

open OAI.Paper092
variable {K : Shape} {τ : FiniteMeasure Dir}

def Balanced (τ : FiniteMeasure Dir) : Prop :=
  (∫ v, v.val.1 ∂(τ : Measure Dir)) = 0 ∧ (∫ v, v.val.2 ∂(τ : Measure Dir)) = 0

theorem Tangent.balance (h : Tangent K τ) : Balanced τ := by
  have hx := h (pointBody (0, 1))
  have hy := h (pointBody (1, 0))
  simp only [mixedArea_point_left, mul_zero, edgeSupport, support_pointBody, normal_apply,
    mul_zero, mul_one, zero_sub, sub_zero, integral_neg] at hx hy
  exact ⟨by linarith,by linarith⟩

theorem Tangent.variation (h : Tangent K τ) :
    (∫ v, |v.val.1| ∂(τ : Measure Dir)) = 2 * width K ∧
    (∫ v, |v.val.2| ∂(τ : Measure Dir)) = 2 * height K := by
  have hx := h unitY
  have hy := h unitX
  rw [mixedArea_symm, twice_mixedArea_unitY] at hx
  rw [mixedArea_symm, twice_mixedArea_unitX] at hy
  simp only [edgeSupport, support_unitY, support_unitX, integral_div] at hx hy
  exact ⟨by linarith,by linarith⟩

theorem Tangent.mass (h : Tangent K τ) : (τ.mass : ℝ) ≤ 2 * width K + 2 * height K := by
  have hx : Integrable (fun v : Dir => |v.val.1|) (τ : Measure Dir) := dir_integrable τ (by fun_prop)
  have hy : Integrable (fun v : Dir => |v.val.2|) (τ : Measure Dir) := dir_integrable τ (by fun_prop)
  have hp (v : Dir) : 1 ≤ |v.val.1| + |v.val.2| := by
    simpa only [length,v.property,Real.sqrt_one] using length_le v.val
  have hb := integral_mono (integrable_const 1) (hx.add hy) hp
  simp only [Pi.add_apply] at hb
  rw [integral_const, smul_eq_mul, mul_one, integral_add hx hy, h.variation.1,
    h.variation.2] at hb
  exact hb

theorem compact_dir {t : ℕ → FiniteMeasure Dir} {C : ℝ}
    (h : ∀ᶠ n in atTop, ((t n).mass : ℝ) ≤ C) :
    ∃ τ : FiniteMeasure Dir, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (t ∘ φ) atTop (𝓝 τ) := by
  have : Nonempty Dir := ⟨unit 0⟩
  obtain ⟨m,_,φ,hφ,hm⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := C.toNNReal)).tendsto_subseq'
    (x := fun n => (t n).mass) (h.mono fun n hn => ⟨zero_le,by
      exact_mod_cast hn.trans (Real.le_coe_toNNReal _)⟩).frequently
  obtain ⟨p,ψ,hψ,hp⟩ := CompactSpace.tendsto_subseq (fun k => (t (φ k)).normalize)
  refine ⟨m • p.toFiniteMeasure, φ ∘ ψ,hφ.comp hψ, ?_⟩
  have ht := (hm.comp hψ.tendsto_atTop).smul
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp hp)
  exact ht.congr' (.of_forall fun n => (t (φ (ψ n))).self_eq_mass_smul_normalize.symm)

theorem tangent_subsequence {p : ℕ → Shape} (hp : Tendsto p atTop (𝓝 K))
    {t : ℕ → FiniteMeasure Dir} (h : ∀ n, Tangent (p n) (t n)) :
    ∃ τ : FiniteMeasure Dir, Tangent K τ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (t ∘ φ) atTop (𝓝 τ) := by
  have hc := ((continuous_width.continuousAt.tendsto.comp hp).const_mul (2:ℝ)).add
    ((continuous_height.continuousAt.tendsto.comp hp).const_mul (2:ℝ))
  obtain ⟨τ,φ,hφ,hτ⟩ := compact_dir (t := t)
    (C := 2 * width K + 2 * height K + 1)
    ((hc.eventually (gt_mem_nhds (lt_add_one _))).mono fun n hn => (h n).mass.trans hn.le)
  exact ⟨τ,tangent_limit hτ (hp.comp hφ.tendsto_atTop) (.of_forall fun n => h (φ n)),φ,hφ,hτ⟩

theorem has_tangent_limit {p : ℕ → Shape} (hp : Tendsto p atTop (𝓝 K))
    (h : ∀ n, ∃ τ, Tangent (p n) τ) : ∃ τ, Tangent K τ := by
  choose t ht using h
  obtain ⟨τ,hτ,_⟩ := tangent_subsequence hp ht
  exact ⟨τ,hτ⟩

theorem has_tangent_pos (ha : 0 < volume.real (K : Set Plane)) : ∃ τ, Tangent K τ := by
  obtain ⟨p,hp,hlim⟩ := mem_closure_iff_seq_limit.mp (dense_finiteHullBodies (E := Plane) K)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hlim).eventually
      (lt_mem_nhds ha))
  apply has_tangent_limit (hlim.comp (tendsto_add_atTop_nat N))
  intro n
  obtain ⟨m,e,he⟩ := exists_representation (p (n+N)) (hp (n+N)) (hN _ (Nat.le_add_left N n))
  exact ⟨_,polygon_tangent he⟩

theorem small_step (n : ℕ) : (1 : ℝ) / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := by
  exact ⟨by positivity, by rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
                           linarith [Nat.cast_nonneg (α := ℝ) n]⟩

theorem has_tangent (K : Shape) : ∃ τ, Tangent K τ :=
  has_tangent_limit (squareThickening_tendsto K)
    fun n => has_tangent_pos (squareThickening_area_pos K (small_step n))

def tangent (K : Shape) := (has_tangent K).choose

theorem tangent_spec (K : Shape) : Tangent K (tangent K) := (has_tangent K).choose_spec

/-- The paper's `ρ_P` for an arbitrary planar body. -/
def corners (K : Shape) : Slope := cornerPush (tangent K)

instance finite_corners (K : Shape) (i j : Fin 2) : IsFiniteMeasure (corners K i j) :=
  finite_cornerPush _ _ _

end HeineShephard.Interaction
