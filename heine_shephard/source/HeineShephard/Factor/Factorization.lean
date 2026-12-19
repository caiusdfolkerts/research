module

public import HeineShephard.Factor.FixedPoint

/-!
# Compact factorization of the convolution multiplier

The numerator of the positive half-plane factor is one minus the
transform of a real continuous density on [0,2]. Its L¹ bound works
uniformly on the whole closed upper half-plane. The product identity
is an identity of entire functions, with all denominators cleared.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Spectral

open Filter Set
open scoped Topology ComplexConjugate

namespace Factor

def numerator (f : Curve) (w : ℂ) : ℂ := 1 - half f w

theorem numerator_mul {f q : Curve} (h : f = q + T f f) (w : ℂ) :
    numerator f w * numerator f (-w) = 1 - paired q w := by
  have he : q = f - T f f := eq_sub_of_add_eq h.symm
  rw [he, paired_sub, paired_T]
  simp only [numerator, paired]
  ring

theorem isFactor {p : Parameter} {r f : Curve} (hp : energy p ≠ 0) (hr : solves p r)
    (hf : f = forcing r + T f f) (hb : lOne f ≤ 1 / 2) : IsFactor p (numerator f) where
  entire := fun w => (analyticAt_const.sub (half_entire f w)).differentiableAt
  reality := fun w => by simp only [numerator, half_conj, map_sub, map_one]
  bound := fun w hw => by
    rw [numerator, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact (half_bound f hw).trans hb
  factor := fun w => by
    rw [mul_assoc, numerator_mul hf, hr.product hp, ← hr.transform hp]
    ring

theorem numerator_analytic {a : Parameter → Curve} (ha : AnalyticAt ℝ a 0) (z : ℂ) :
    AnalyticAt ℝ (fun x : Parameter × ℂ => numerator (a x.1) x.2) (0, z) := by
  have h : AnalyticAt ℝ (fun x : Parameter × ℂ => a x.1) (0, z) :=
    ha.comp_of_eq (analyticAt_fst (p := ((0 : Parameter), z))) rfl
  exact analyticAt_const.sub ((half_analytic (a 0) z).comp_of_eq (h.prod analyticAt_snd) rfl)

theorem exists_density : ∃ a : Parameter → Curve, AnalyticAt ℝ a 0 ∧
    ∀ᶠ p in 𝓝 (0 : Parameter), IsFactor p (numerator (a p)) := by
  obtain ⟨r, hr0, har, hr⟩ := exists_resolvent
  let q : Parameter → Curve := fun p => forcing (r p)
  have hq : AnalyticAt ℝ q 0 := har.sub ((D.analyticAt _).comp har)
  have hq0 : lOne (q 0) ≤ 1 / 3 := by
    change lOne (forcing (r 0)) ≤ _
    rw [hr0, forcing_size]
  obtain ⟨a, ha, he⟩ := exists_analytic_solution hq0
  refine ⟨a ∘ q, ha.comp hq, ?_⟩
  filter_upwards [energy_pos symbol_laws, hr, hq.continuousAt.tendsto.eventually he]
    with p hp hrp hap
  exact isFactor (by linarith : energy p ≠ 0) hrp hap.1 hap.2

end Factor

theorem exists_factorization : ∃ C, Factorization C := by
  obtain ⟨a, ha, hv⟩ := Factor.exists_density
  exact ⟨fun p => Factor.numerator (a p), Factor.numerator_analytic ha 0,
    fun z => (Factor.numerator_analytic ha z).continuousAt, hv⟩

end HeineShephard.Spectral
