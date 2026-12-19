module

public import HeineShephard.Operator.Sequences
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.LocallyConvex.WeakSpace

/-!
# Strong concavity and weak compactness in Lemma 5.6

The quadratic upper support estimate implies full strong concavity
with constant 2 on the search ball. Its superlevels are norm closed
and convex, hence weakly closed. Riesz representation carries
Banach–Alaoglu to the ball itself.
-/

@[expose] public section
noncomputable section
open Filter Set InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace HeineShephard.Spectral

variable {L : ℝ} {h k : H} {f : Signal L}

theorem Principal.tangent_derivative (hf : Principal h f) (hL : long L) (hh : tiny h) (d : H) :
    tangent h d f = fderiv ℝ (objective L) h d := by
  obtain ⟨_,_,_,_,hp⟩ := hf.analytic_family hL hh
  have hs : slope h d f = fderiv ℝ (peak L) h d := by
    rw [slope,variation_mixed,← (hf.variations hL hh d).1]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hf.nonzero))
  apply mul_left_cancel₀ (mass_pos h).ne'
  rw [mass_tangent,hs,Variation.mass_first hp d]
  ring

theorem objective_support (hL : regime L) (hh : h ∈ search L) (hk : k ∈ search L) :
    objective L k + ‖k-h‖^2 ≤ objective L h + fderiv ℝ (objective L) h (k-h) := by
  obtain ⟨f,hf⟩ := principal_exists symbol_laws base_transform hL.large.long
    (hL.large.tiny hh).small
  rw [← hf.tangent_derivative hL.large.long (hL.large.tiny hh) (k-h)]
  exact hf.objective_upper symbol_laws base_transform hL hh hk

theorem objective_strongly_concave (hL : regime L) :
    StrongConcaveOn (search L) 2 (objective L) := by
  refine ⟨convex_search L,?_⟩
  intro x hx y hy a b ha hb hab
  let m := a • x + b • y
  have hm : m ∈ search L := convex_search L hx hy ha hb hab
  have hu := objective_support hL hm hx
  have hv := objective_support hL hm hy
  have h₁ : x-m = b • (x-y) := by
    dsimp [m]
    erw [show a = 1-b by linarith,sub_smul (1:ℝ) b x,one_smul ℝ x,smul_sub b x y]
    abel
  have h₂ : y-m = -(a • (x-y)) := by
    dsimp [m]
    erw [show b = 1-a by linarith,sub_smul (1:ℝ) a y,one_smul ℝ y,smul_sub a x y]
    abel
  rw [h₁,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,map_smul,smul_eq_mul] at hu
  rw [h₂,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,map_neg,map_smul,smul_eq_mul] at hv
  change a * objective L x + b * objective L y + a * b * (2/2 * ‖x-y‖^2) ≤ objective L m
  have h₃ : a*b^2+b*a^2 = a*b := by rw [← mul_one (a*b),← hab]; ring
  linarith only [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb,
    congrArg (· * objective L m) hab,congrArg (· * ‖x-y‖^2) h₃]

theorem objective_strictly_concave (hL : regime L) :
    StrictConcaveOn ℝ (search L) (objective L) :=
  (objective_strongly_concave hL).strictConcaveOn zero_lt_two

theorem objective_superlevel (hL : regime L) (t : ℝ) :
    let A := {h ∈ search L | t ≤ objective L h}
    Convex ℝ A ∧ IsClosed A ∧ IsClosed (toWeakSpace ℝ H '' A) := by
  have hc := (objective_strictly_concave hL).concaveOn.convex_ge t
  have hcont : ContinuousOn (objective L) (search L) := fun _ hh =>
    (objective_analytic symbol_laws base_transform hL.large
      (search_extend hL.large.long hh)).continuousAt.continuousWithinAt
  have hcl : IsClosed {h ∈ search L | t ≤ objective L h} :=
    hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall (isClosed_Ici (a := t))
  refine ⟨hc,hcl,?_⟩
  rw [← closure_eq_iff_isClosed,← hc.toWeakSpace_closure ℝ,hcl.closure_eq]

theorem weak_search_compact (L : ℝ) : IsCompact (toWeakSpace ℝ H '' search L) := by
  let F : WeakDual ℝ H → WeakSpace ℝ H := fun p =>
    toWeakSpace ℝ H ((toDual ℝ H).symm p.toStrongDual)
  have hF : Continuous F := by
    refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ H).flip (g := F) ?_
    intro ℓ
    obtain ⟨y,rfl⟩ := (toDual ℝ H).surjective ℓ
    change Continuous (fun p : WeakDual ℝ H => ⟪y,(toDual ℝ H).symm p.toStrongDual⟫)
    have he (p : WeakDual ℝ H) : ⟪y,(toDual ℝ H).symm p.toStrongDual⟫ = p y := by
      rw [real_inner_comm,← toDual_apply_apply,LinearIsometryEquiv.apply_symm_apply]
      rfl
    simp_rw [he]
    exact WeakDual.eval_continuous y
  have he : F '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) (3/L)) =
      toWeakSpace ℝ H '' search L := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨(toDual ℝ H).symm z.toStrongDual,?_,rfl⟩
      erw [mem_preimage,Metric.mem_closedBall,dist_zero_right z.toStrongDual] at hz
      rw [mem_search,LinearIsometryEquiv.norm_map]
      exact hz
    rintro ⟨z,hz,rfl⟩
    refine ⟨StrongDual.toWeakDual (toDual ℝ H z),?_,?_⟩
    · erw [mem_preimage,Metric.mem_closedBall,dist_zero_right (toDual ℝ H z)]
      change ‖toDual ℝ H z‖ ≤ 3/L
      rw [LinearIsometryEquiv.norm_map]
      exact mem_search.mp hz
    change toWeakSpace ℝ H ((toDual ℝ H).symm (toDual ℝ H z)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [← he]
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) (3/L)).image hF

theorem weak_superlevel_compact (hL : regime L) (t : ℝ) :
    IsCompact (toWeakSpace ℝ H '' {h ∈ search L | t ≤ objective L h}) :=
  (weak_search_compact L).of_isClosed_subset (objective_superlevel hL t).2.2
    (image_mono fun _ hx => hx.1)

end HeineShephard.Spectral
