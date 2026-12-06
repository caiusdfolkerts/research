module

public import Diagonal.Separation
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-! # Exact rational tests from coordinate enclosures on finite nets -/

open Set Filter
open scoped BigOperators Topology

namespace Diagonal.Geometry.IntervalTests

variable {ι : Type*} [Fintype ι]

def upper {k : Type*} [Field k] [LinearOrder k] (m : ι → k) (J : Finset ι)
    (q : ι → k) (δ : k) : k := (∑ i ∈ J, max (q i + δ) 0 / m i)^2

def lower {k : Type*} [Field k] [LinearOrder k] (m w q : ι → k) (δ : k) : k :=
  ∑ i, w i * (max (q i - δ) 0 / m i)^2

/-- Only net centers whose error boxes could meet the mass-one hyperplane need testing. -/
def Admitted (m : ι → ℚ) (J : Finset ι) (w : ι → ℚ) (a : ℚ)
    (net : Finset (ι → ℚ)) (δ : ℚ) : Prop :=
  ∀ q ∈ net, |(∑ i, q i) - 1| ≤ (Fintype.card ι : ℚ) * δ →
    upper m J q δ ≤ a * lower m w q δ

instance (m : ι → ℚ) (J : Finset ι) (w : ι → ℚ) (a : ℚ)
    (net : Finset (ι → ℚ)) (δ : ℚ) : Decidable (Admitted m J w a net δ) := by
  unfold Admitted
  infer_instance

abbrev cast (x : ι → ℚ) : ι → ℝ := fun i => (x i : ℝ)

omit [Fintype ι] in
private theorem cast_upper (m : ι → ℚ) (J : Finset ι) (q : ι → ℚ) (δ : ℚ) :
    ((upper m J q δ : ℚ) : ℝ) = upper (cast m) J (cast q) (δ : ℝ) := by
  simp [upper, cast, Rat.cast_max]

private theorem cast_lower (m w q : ι → ℚ) (δ : ℚ) :
    ((lower m w q δ : ℚ) : ℝ) = lower (cast m) (cast w) (cast q) (δ : ℝ) := by
  simp [lower, cast, Rat.cast_max]

theorem sound {m w : ι → ℚ} (hm : ∀ i, 0 < m i) (hw : ∀ i, 0 ≤ w i)
    {a : ℚ} (ha : 0 ≤ a) {net : Finset (ι → ℚ)} {δ : ℚ} {J : Finset ι}
    (h : Admitted m J w a net δ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) {q : ι → ℚ} (hq : q ∈ net)
    (hd : ∀ i, |(q i : ℝ) - x i| ≤ (δ : ℝ)) :
    (∑ i ∈ J, x i / (m i : ℝ))^2 ≤
      (a : ℝ) * Diagonal.Separation.energy (cast w) (fun i => x i / (m i : ℝ)) := by
  have hb : |(∑ i, (q i : ℝ)) - 1| ≤ (Fintype.card ι : ℝ) * δ := by
    rw [← hs, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |(q i : ℝ) - x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, (δ : ℝ) := Finset.sum_le_sum (fun i _ => hd i)
      _ = _ := by simp
  have hq' := h q hq (by exact_mod_cast hb)
  have hc : upper (cast m) J (cast q) (δ : ℝ) ≤
      (a : ℝ) * lower (cast m) (cast w) (cast q) (δ : ℝ) := by
    rw [← cast_upper, ← cast_lower, ← Rat.cast_mul]
    exact_mod_cast hq'
  have hm' (i) : (0 : ℝ) < m i := by exact_mod_cast hm i
  have hi (i) : x i ≤ max ((q i : ℝ) + δ) 0 := by
    exact (by linarith [(abs_le.mp (hd i)).1] : x i ≤ (q i : ℝ) + δ).trans (le_max_left _ _)
  have lo (i) : max ((q i : ℝ) - δ) 0 ≤ x i :=
    max_le (by linarith [(abs_le.mp (hd i)).2]) (hx i)
  apply le_trans _ (hc.trans _)
  · apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => div_nonneg (hx i) (hm' i).le)
    exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_right (hi i) (hm' i).le)
  · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast ha)
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hw i)
    exact pow_le_pow_left₀ (div_nonneg (le_max_right _ _) (hm' i).le)
      (div_le_div_of_nonneg_right (lo i) (hm' i).le) 2

/-- Every strict bound on the mass-one part of a compact target has a finite rational
certificate. Each center is within the stated coordinate error of the target. -/
theorem exists_admitted {K : Set (ι → ℝ)} (hK : IsCompact K)
    (m w : ι → ℚ) (J : Finset ι) (a : ℚ)
    (net : ℕ → Finset (ι → ℚ)) (δ : ℕ → ℚ)
    (hδ : Tendsto (fun k => (δ k : ℝ)) atTop (𝓝 0))
    (near : ∀ k, ∀ q ∈ net k, ∃ y ∈ K, ∀ i, |(q i : ℝ) - y i| ≤ (δ k : ℝ))
    (strict : ∀ y ∈ K, (∑ i, y i) = 1 →
      upper (cast m) J y 0 < (a : ℝ) * lower (cast m) (cast w) y 0) :
    ∃ k, Admitted m J w a (net k) (δ k) := by
  classical
  by_contra! h
  have bad (k : ℕ) : ∃ q ∈ net k, |(∑ i, q i) - 1| ≤ (Fintype.card ι : ℚ) * δ k ∧
      a * lower m w q (δ k) < upper m J q (δ k) := by
    simpa [Admitted] using h k
  choose q hq hb he using bad
  choose y hy hd using fun k => near k (q k) (hq k)
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hK.tendsto_subseq hy
  have heps : Tendsto (fun k => (δ (φ k) : ℝ)) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
  have hqz : Tendsto (fun k => cast (q (φ k))) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have H := (tendsto_pi_nhds.mp hlim i)
    have Herr : Tendsto (fun k => dist (y (φ k) i) (cast (q (φ k)) i)) atTop (𝓝 0) := by
      apply squeeze_zero (fun k => dist_nonneg) _ heps
      intro k
      simpa only [Real.dist_eq, abs_sub_comm (y (φ k) i), cast] using hd (φ k) i
    exact H.congr_dist Herr
  have ht := hqz.prodMk_nhds heps
  have hsum : Tendsto (fun k => ∑ i, cast (q (φ k)) i) atTop (𝓝 (∑ i, z i)) :=
    (show Continuous (fun x : ι → ℝ => ∑ i, x i) by fun_prop).continuousAt.tendsto.comp hqz
  have hzsum : (∑ i, z i) = 1 := by
    have Hb : |(∑ i, z i) - 1| ≤ (Fintype.card ι : ℝ) * 0 :=
      le_of_tendsto_of_tendsto' ((hsum.sub tendsto_const_nhds).abs) (heps.const_mul _) (fun k => by
        dsimp [cast]
        exact_mod_cast hb (φ k))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using Hb))
  have HU : Continuous (fun t : (ι → ℝ) × ℝ => upper (cast m) J t.1 t.2) := by
    unfold upper
    fun_prop
  have HL : Continuous (fun t : (ι → ℝ) × ℝ => (a : ℝ) * lower (cast m) (cast w) t.1 t.2) := by
    unfold lower
    fun_prop
  apply (not_lt_of_ge _ (strict z hz hzsum))
  apply le_of_tendsto_of_tendsto' (HL.continuousAt.tendsto.comp ht) (HU.continuousAt.tendsto.comp ht)
  intro k
  change (a : ℝ) * lower (cast m) (cast w) (cast (q (φ k))) (δ (φ k) : ℝ) ≤
    upper (cast m) J (cast (q (φ k))) (δ (φ k) : ℝ)
  rw [← cast_upper, ← cast_lower, ← Rat.cast_mul]
  exact_mod_cast (he (φ k)).le

end Diagonal.Geometry.IntervalTests
