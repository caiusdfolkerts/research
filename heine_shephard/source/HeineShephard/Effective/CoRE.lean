/- Adapted from the earlier Folkerts development for Lean 4.36.0. See docs/Provenance.md. -/
module

public import HeineShephard.Effective.EffectiveNets

/-! The co-r.e. upper bound on all exact rational coefficient inputs.

A certificate is a rational center, a rational radius and a natural net scale.
Its verifier uses only the programs proved computable in this dependency chain.
The geometric separation theorem proves both soundness and completeness.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Pointwise

namespace MixedVolume.CoRE
open VolumePolynomials Represented CoefficientCoding EffectiveNets QuadraticSeparation

abbrev Vector (n d : ℕ) := Fin (coordinateCount n d) → ℚ
abbrev Certificate (n d : ℕ) := Vector n d × ℚ × ℕ

noncomputable def expand {n d : ℕ} (v : Vector n d) : MultiIndex n d → ℚ :=
  fun a => v (coordinateEquiv n d a)

def Nonnegative {n d : ℕ} (v : Vector n d) : Prop := ∀ i, 0≤v i

def Admission (n d : ℕ) (p : Certificate n d) : Prop :=
  0<p.2.1 ∧ ∀ q∈netList n d d p.2.2,
    (p.2.1+RationalCoefficientNets.netError n d d p.2.2)^2 < ∑ i, (p.1 i-q i)^2

noncomputable def quadraticValue {n d : ℕ} (a : Vector n d) (r : ℚ) (v : Vector n d) : ℚ :=
  (∑ i, (v i-(∑ j, v j)*a i)^2) - r^2*(∑ i, v i)^2

def Reject (n d : ℕ) (p : Vector n d × Certificate n d) : Prop :=
  ¬Nonnegative p.1 ∨ (Admission n d p.2 ∧ quadraticValue p.2.1 p.2.2.1 p.1<0)

theorem nonnegative_primitive (n d : ℕ) : PrimitivePred (@Nonnegative n d) := by
  have h : PrimitivePred (fun v : Vector n d => ∀ q ∈ List.ofFn v, 0≤q) :=
    PrimitivePred.forall_mem (PrimitivePred.le (Primitive.const 0) Primitive.snd)
    (Primitive.list_ofFn (fun i : Fin (coordinateCount n d) =>
      Primitive.fin_app.comp (Primitive.id.pair (Primitive.const i))))
  exact h.of_eq (fun v => by simp [Nonnegative])

theorem admission_effective (n d : ℕ) : EffectivePred (Admission n d) := by
  have hr : Primitive (fun p : Certificate n d => p.2.1) := Primitive.fst.comp Primitive.snd
  have hm : Primitive (fun p : Certificate n d => p.2.2) := Primitive.snd.comp Primitive.snd
  apply EffectivePred.and (PrimitivePred.lt (Primitive.const 0) hr).effective
  apply EffectivePred.forall_mem
    (p := fun p : Certificate n d × Vector n d =>
      (p.1.2.1+RationalCoefficientNets.netError n d d p.1.2.2)^2 <
        ∑ i, (p.1.1 i-p.2 i)^2)
    (f := fun p => netList n d d p.2.2)
  · apply PrimitivePred.lt
    · exact (((hr.add ((netError_primitive n d d).comp hm)).pow 2).comp Primitive.fst)
    · apply Primitive.finite_sum
      intro i
      exact ((Primitive.fin_app.comp
        ((Primitive.fst.comp Primitive.fst).pair (Primitive.const i))).sub
        (Primitive.fin_app.comp (Primitive.snd.pair (Primitive.const i)))).pow 2
  · exact (netList_effective n d d).comp hm.effective

theorem quadraticValue_primitive (n d : ℕ) :
    Primitive (fun p : Vector n d × Certificate n d => quadraticValue p.2.1 p.2.2.1 p.1) := by
  have hv (i : Fin (coordinateCount n d)) :
      Primitive (fun p : Vector n d × Certificate n d => p.1 i) :=
    Primitive.fin_app.comp (Primitive.fst.pair (Primitive.const i))
  have ht := Primitive.finite_sum hv
  apply Primitive.sub
  · apply Primitive.finite_sum
    intro i
    exact ((hv i).sub (ht.mul (Primitive.fin_app.comp
      ((Primitive.fst.comp Primitive.snd).pair (Primitive.const i))))).pow 2
  · exact ((Primitive.fst.comp (Primitive.snd.comp Primitive.snd)).pow 2).mul (ht.pow 2)

theorem reject_effective (n d : ℕ) : EffectivePred (Reject n d) :=
  ((nonnegative_primitive n d).comp Primitive.fst).not.effective.or
    (((admission_effective n d).comp Effective.snd).and
      (PrimitivePred.lt (quadraticValue_primitive n d) (Primitive.const 0)).effective)

theorem admission_iff (n d : ℕ) (p : Certificate n d) :
    Admission n d p ↔ (RationalCoefficientNets.model n d d).Admitted (expand p.1) p.2.1 p.2.2 := by
  change (0 < p.2.1 ∧ ∀ q ∈ netList n d d p.2.2,
      (p.2.1 + RationalCoefficientNets.netError n d d p.2.2)^2 <
        ∑ i, (p.1 i - q i)^2) ↔
    (0 < p.2.1 ∧ ∀ q ∈ RationalCoefficientNets.coefficientNet n d d p.2.2,
      (p.2.1 + RationalCoefficientNets.netError n d d p.2.2)^2 <
        ∑ i, (expand p.1 i - q i)^2)
  apply and_congr_right
  intro hr
  constructor
  · intro h q hq
    let qv : Vector n d := fun i => q ((coordinateEquiv n d).symm i)
    have hmem : qv∈netList n d d p.2.2 := by
      apply (mem_netList_iff n d d p.2.2 qv).mpr
      simpa [qv] using hq
    have hh := h qv hmem
    rw [←(coordinateEquiv n d).sum_comp (fun i => (p.1 i-qv i)^2)] at hh
    simpa only [qv,expand,Equiv.symm_apply_apply] using hh
  · intro h q hq
    have hh := h (expand q) ((mem_netList_iff n d d p.2.2 q).mp hq)
    simpa only [expand,
      (coordinateEquiv n d).sum_comp (fun i => (p.1 i - q i)^2)] using hh

theorem quadraticValue_cast {n d : ℕ} (a v : Vector n d) (r : ℚ) :
    quadratic (expand a) r (WithLp.toLp 2 (fun i => (expand v i : ℝ))) =
      (quadraticValue a r v : ℝ) := by
  have ht : total (WithLp.toLp 2 (fun i => (expand v i : ℝ))) = ((∑ i, v i : ℚ) : ℝ) := by
    change (∑ i, (v (coordinateEquiv n d i) : ℝ)) = _
    simpa only [Rat.cast_sum] using
      (coordinateEquiv n d).sum_comp (fun i => (v i : ℝ))
  rw [quadratic_eq_sum,ht]
  change (∑ i, ((v (coordinateEquiv n d i) : ℝ)-((∑ j,v j : ℚ) : ℝ)*
    (a (coordinateEquiv n d i) : ℝ))^2) - (r : ℝ)^2*((∑ j,v j : ℚ) : ℝ)^2 = _
  rw [(coordinateEquiv n d).sum_comp (fun i =>
    ((v i : ℝ) - ((∑ j, v j : ℚ) : ℝ) * (a i : ℝ))^2)]
  simp only [quadraticValue,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow]

theorem volumeLocus_iff_admitted (n d : ℕ) (hd : 0<d) (c : Coefficients n d) :
    c∈VolumeLocus n d ↔ (∀ i,0≤c i) ∧
      ∀ (a : MultiIndex n d → ℚ) (r : ℚ) (m : ℕ),
        (RationalCoefficientNets.model n d d).Admitted a r m →
          0≤quadratic a r (WithLp.toLp 2 c) := by
  let V : Set (QuadraticSeparation.Space (MultiIndex n d)) :=
    {x | WithLp.ofLp x∈VolumeLocus n d}
  have hz : (0 : QuadraticSeparation.Space (MultiIndex n d))∈V := zero_mem_volumeLocus hd
  have hn : ∀ x∈V, ∀ i,0≤x i := by
    intro x hx i
    obtain ⟨K,hK⟩ := hx
    exact hK.coefficients_nonnegative i
  have hnorm : ∀ x∈V, x≠0 → normalize x∈(RationalCoefficientNets.model n d d).target := by
    intro x hx hne
    have hs := total_pos (hn x hx) hne
    exact ⟨(total x)⁻¹ • WithLp.ofLp x,normalized_mem_explicit_boundedLocus hd hx hs,rfl⟩
  have hreal : ∀ x,0<total x → normalize x∈(RationalCoefficientNets.model n d d).target → x∈V := by
    intro x hs hx
    obtain ⟨y,hy,he⟩ := hx
    have hnormal : WithLp.ofLp (normalize x)∈VolumeLocus n d := by
      rw [←he]
      exact boundedVolumeLocus_subset n d _ hy
    have h := smul_mem_volumeLocus hd hnormal hs.le
    change total x • ((total x)⁻¹ • WithLp.ofLp x)∈VolumeLocus n d at h
    change WithLp.ofLp x∈VolumeLocus n d
    simpa only [smul_smul,mul_inv_cancel₀ hs.ne',one_smul] using h
  exact coefficient_characterization (RationalCoefficientNets.model n d d) V hz hn hnorm hreal
    (WithLp.toLp 2 c)

theorem rejection_iff (n d : ℕ) (hd : 0<d) (v : Vector n d) :
    (fun i => (expand v i : ℝ))∉VolumeLocus n d ↔ ∃ p : Certificate n d, Reject n d (v,p) := by
  classical
  rw [volumeLocus_iff_admitted n d hd]
  constructor
  · intro h
    by_cases hv : Nonnegative v
    · have hn : ∀ i, (0 : ℝ)≤expand v i := fun i => by exact_mod_cast hv _
      have hfail : ¬∀ (a : MultiIndex n d → ℚ) (r : ℚ) (m : ℕ),
          (RationalCoefficientNets.model n d d).Admitted a r m →
            0≤quadratic a r (WithLp.toLp 2 (fun i => (expand v i : ℝ))) := fun hh => h ⟨hn,hh⟩
      push Not at hfail
      obtain ⟨a,r,m,ha,hq⟩ := hfail
      let av : Vector n d := fun i => a ((coordinateEquiv n d).symm i)
      have hea : expand av=a := by funext i; simp [expand,av]
      refine ⟨(av,r,m),Or.inr ⟨(admission_iff n d _).mpr (by simpa only [hea] using ha),?_⟩⟩
      have hh : (quadraticValue av r v : ℝ)<0 := by
        rw [←quadraticValue_cast,hea]
        exact hq
      exact_mod_cast hh
    · exact ⟨(0,0,0),Or.inl hv⟩
  · rintro ⟨p,hp⟩ ⟨hn,hq⟩
    rcases hp with hneg | ⟨ha,hnq⟩
    · apply hneg
      intro i
      have hi : (0 : ℝ) ≤ (v i : ℝ) := by
        simpa only [expand,Equiv.apply_symm_apply] using hn ((coordinateEquiv n d).symm i)
      exact_mod_cast hi
    · have hh := hq (expand p.1) p.2.1 p.2.2 ((admission_iff n d p).mp ha)
      rw [quadraticValue_cast] at hh
      have hh' : (0 : ℚ)≤quadraticValue p.1 p.2.1 v := by exact_mod_cast hh
      exact (not_lt_of_ge hh') hnq

/-- Rejection of arbitrary rational arrays is recursively enumerable, with all
dimensions and all coefficient entries retained. -/
theorem realization_complement_re (n d : ℕ) (hd : 0<d) :
    REPred (fun c : ArrayCode n d => ¬CoefficientCoding.Realizable c) := by
  have h := effective_exists_re (reject_effective n d)
  apply h.of_eq
  intro c
  exact (rejection_iff n d hd (decode c)).symm

/-- The same rejection machine applies to the explicitly nonnegative input
type used in the restricted form of Theorem 1.1. -/
theorem nonnegative_realization_complement_re (n d : ℕ) (hd : 0<d) :
    REPred (fun c : CoefficientCoding.NonnegativeArray n d =>
      ¬CoefficientCoding.Realizable c.val) :=
  (show Partrec _ from realization_complement_re n d hd).comp
    (CoefficientCoding.nonnegative_val_primrec n d).to_comp

end MixedVolume.CoRE

end
