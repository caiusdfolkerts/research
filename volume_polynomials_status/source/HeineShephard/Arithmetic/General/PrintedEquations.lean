module

public import HeineShephard.Arithmetic.General.PrintedSeries

/-!
# The two equalities of (6.3) and the convexity criterion

The unsigned cone is constructed by an absolutely summable segment series,
including the empty word. Its recurrence is an equality of convex bodies,
without quotienting by translations.
-/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.BodySupport MixedVolume Matrix MatrixMortality

namespace HeineShephard.Arithmetic.General.Printed

variable {s m : ℕ} (e : Program s m)

def term (j : State m) (l : L2) (w : Word s) :=
  (prob (normalizedCode e) w j : ℝ) * (|l (vector e w)| / 2)

theorem term_cons (j : State m) (l : L2) (a : Letter s) (w : Word s) :
    term e j l (a :: w) =
      ∑ i, (transition e a i j : ℝ) * term e i (l.comp (T e a)) w := by
  rw [term,prob_cons,normalized_transition,vector]
  simp only [Matrix.vecMul,dotProduct,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,term,
    ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [Proper e]

theorem term_sum (h : StrictRow e) (j : State m) (l : L2) :
    HasSum (term e j l) (support (K e j) l) := by
  rw [K,SeriesSupport.support_series]
  apply ((SeriesSupport.summable_abs_image l _ (generator_summable e j)).hasSum.mul_left
    (1/2:ℝ)).congr_fun
  intro w
  have hp : 0 ≤ (prob (normalizedCode e) w j : ℝ) := Rat.cast_nonneg.mpr (prob_nonneg e h w j)
  rw [term,generator,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg hp]
  ring

/-- First equality of (6.3), evaluated on an arbitrary linear functional. -/
theorem K_series (h : StrictRow e) (j : State m) (l : L2) :
    HasSum (fun w : Word s =>
        ((p e ᵥ* wordProduct (transition e) w.reverse) j : ℝ) * support (bar (vector e w)) l)
      (support (K e j) l) := by
  apply (term_sum e h j l).congr_fun
  intro w
  rw [term,prob,normalized_initial,normalized_transition,support_bar]

theorem tail_sum (h : StrictRow e) (j : State m) (l : L2) (a : Letter s) :
    (∑' w, term e j l (a :: w)) =
      ∑ i, (transition e a i j : ℝ) * support (K e i) (l.comp (T e a)) := by
  simp_rw [term_cons]
  exact (hasSum_sum (s := Finset.univ) (fun i _ =>
    (term_sum e h i (l.comp (T e a))).mul_left (transition e a i j : ℝ))).tsum_eq

/-- The exact Minkowski recurrence, second equality of (6.3). -/
theorem K_recurrence (h : StrictRow e) (j : State m) :
    K e j = (p e j : ℝ) • E s +
      ∑ a, ∑ i, (transition e a i j : ℝ) • mapBody (T e a) (K e i) := by
  apply SeriesSupport.ext
  intro l
  rw [← (term_sum e h j l).tsum_eq,tsum_words _ (term_sum e h j l).summable,
    SeriesSupport.support_add,SeriesSupport.support_smul _ _ (Rat.cast_pos.mpr (p_pos e h j)).le]
  simp only [tail_sum e h,SeriesSupport.support_sum,SeriesSupport.support_smul _ _
    (Rat.cast_pos.mpr (h.positive _ _ _)).le,SeriesSupport.support_map]
  rw [term,prob_nil,normalized_initial,E,support_bar,vector]

omit [Proper e] in
/-- A positive common scale preserves the representability of signed
sums by the support function of an actual compact convex body. -/
theorem scaled_support {c : ℝ} (hc : 0 < c) (f : L2 → ℝ) :
    (∃ D : K2, ∀ l, support D l = c * f l) ↔ ∃ D : K2, ∀ l, support D l = f l := by
  constructor
  · rintro ⟨D,h⟩
    refine ⟨c⁻¹ • D,fun l => ?_⟩
    rw [SeriesSupport.support_smul _ _ (inv_pos.mpr hc).le,h,inv_mul_cancel_left₀ hc.ne']
  · rintro ⟨D,h⟩
    refine ⟨c • D,fun l => ?_⟩
    rw [SeriesSupport.support_smul _ _ hc.le,h]

theorem convex_deficit (h : StrictRow e) :
    (∃ D : K2, ∀ l : L2, support D l = ∑ i,
      ((cut e : ℝ) - (terminal e i : ℝ)) * support (K e i) l) ↔ Empty e := by
  have hc := (Rat.cast_pos (K := ℝ)).mpr (factor_pos e)
  rw [← deficit_convex_iff e,← scaled_support hc
    (fun l => ∑ i, (deficit e i : ℝ) * support (unsigned e i) l)]
  simp only [K_eq e h,SeriesSupport.support_smul _ _ hc.le,Finset.mul_sum,deficit,
    Rat.cast_sub,mul_left_comm (factor e : ℝ)]

end HeineShephard.Arithmetic.General.Printed
