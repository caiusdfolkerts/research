module

public import HeineShephard.Formal.AnExp
public import HeineShephard.Formal.Lattice
public import HeineShephard.Analysis.Asymptotic

/-!
# A single restricted analytic function

A positive rational dilation puts an analytic germ on a neighborhood of
the closed unit interval. We take its zero extension. The same extension
works in every language defining the positive graph of the extremum.
-/

@[expose] public section
noncomputable section

namespace HeineShephard

open FirstOrder Filter Set
open scoped Topology

def RestrictedAnalytic (g : ℝ → ℝ) : Prop :=
  ∃ h : ℝ → ℝ, AnalyticOnNhd ℝ h (Icc (-1) 1) ∧ g = (Icc (-1) 1).indicator h

theorem RestrictedAnalytic.mem_family {g : ℝ → ℝ} (hg : RestrictedAnalytic g) :
    (fun x : Fin 1 → ℝ => g (x 0)) ∈ Real.restrictedAnalyticFamily 1 := by
  obtain ⟨h, hh, rfl⟩ := hg
  refine ⟨fun x => h (x 0), ?_, ?_⟩
  · intro x hx
    have hx' : x 0 ∈ Icc (-1 : ℝ) 1 := Real.mem_unitCube_iff.mp hx 0
    exact (hh _ hx').comp (f := fun v : Fin 1 → ℝ => v 0) (x := x)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt x)
  · ext x
    have he : x ∈ Real.unitCube 1 ↔ x 0 ∈ Icc (-1 : ℝ) 1 := by
      simp only [Real.mem_unitCube_iff, Fin.forall_fin_one, mem_Icc]
    by_cases hx : x 0 ∈ Icc (-1 : ℝ) 1 <;> simp [Set.indicator, he, hx]

theorem restrict_germ {G : ℝ → ℝ} (hG : AnalyticAt ℝ G 0) :
    ∃ (q : ℚ) (g : ℝ → ℝ), 0 < q ∧ RestrictedAnalytic g ∧
      ∀ᶠ L : ℝ in atTop, g ((1 / L) / q) = G (1 / L) := by
  obtain ⟨r, hr, h⟩ := hG.exists_ball_analyticOnNhd
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  let f := fun x : ℝ => G (x * (q : ℝ))
  refine ⟨q, (Icc (-1) 1).indicator f, Rat.cast_pos.mp hq, ⟨f, ?_, rfl⟩, ?_⟩
  · intro x hx
    have hx' : x * (q : ℝ) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hq]
      exact (mul_le_of_le_one_left hq.le (abs_le.mpr hx)).trans_lt hqr
    exact (h _ hx').comp (f := fun x => x * (q : ℝ)) (analyticAt_id.mul analyticAt_const)
  · have ht : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have ht' : Tendsto (fun L : ℝ => (1 / L) / q) atTop (𝓝 0) := by
      simpa only [zero_div] using ht.div_const (q : ℝ)
    filter_upwards [ht'.eventually (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1))] with L hL
    rw [indicator_of_mem hL]
    exact congrArg G (div_mul_cancel₀ _ hq.ne')

def PositiveLamGraph : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ lam (x 0) = x 1}

def ResidualZero (g : ℝ → ℝ) (q : ℚ) : Set ℝ :=
  {L | 0 < L / 2 ∧ lam (L / 2) = g ((1 / L) / q)}

variable {L : Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]

theorem residual_definable {g : ℝ → ℝ} (q : ℚ)
    (hl : A.Definable L PositiveLamGraph)
    (hg : A.DefinableFun L (fun x : Fin 1 → ℝ => g (x 0))) :
    A.Definable₁ L (ResidualZero g q) := by
  have hx : A.DefinableFun L (fun x : Fin 1 → ℝ => x 0) := DefinableFun.proj L
  have h2 : A.DefinableFun L (fun _ : Fin 1 → ℝ => (2 : ℝ)) := by
    simpa using (DefinableFun.nat (L := L) (A := A) (ι := Fin 1) 2)
  have hq := (DefinableFun.one.div hx).div (DefinableFun.rat q)
  have hcomp : A.DefinableFun L (fun x : Fin 1 → ℝ => g ((1 / x 0) / q)) :=
    DefinableFun.comp (g := fun (x : Fin 1 → ℝ) (_ : Fin 1) => (1 / x 0) / (q : ℝ)) (fun _ => hq) hg
  exact hl.preimage_map ((hx.div h2).pair hcomp)

theorem integers_of_expansion {G : ℝ → ℝ} {a : ℂ} {α β : ℝ}
    (h : Oscillation.Expansion G a α β) (ha : a ≠ 0) (hα : 0 < α)
    (hG : AnalyticAt ℝ G 0) (hc : ∀ᶠ x in atTop, ContinuousAt lam x) :
    ∃ g : ℝ → ℝ, RestrictedAnalytic g ∧
      ∀ (M : Language) [M.Structure ℝ] (B : Set ℝ) [FieldDefs M B],
        B.Definable M PositiveLamGraph →
        B.DefinableFun M (fun x : Fin 1 → ℝ => g (x 0)) →
        B.Definable₁ M (range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨q, g, _, hg, he⟩ := restrict_germ hG
  refine ⟨g, hg, fun M _ B _ hl hd => integers_of_late_lattice
    (residual_definable q hl hd) (div_pos Real.pi_pos hα) (h.differences hG ha hα hc ?_)⟩
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with x hx hp
  simp only [ResidualZero, mem_ofPred_eq, hx, and_iff_right (half_pos hp)]

end HeineShephard
