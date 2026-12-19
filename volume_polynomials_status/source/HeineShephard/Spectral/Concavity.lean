module

public import HeineShephard.Spectral.Objective
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Analysis.Normed.Module.Convex

/-! Strict midpoint concavity and existence on closed convex subsets
of the search ball. No compactness assertion on the infinite-dimensional
ball is required. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace HeineShephard.Spectral

def regime (L : ℝ) : Prop := 10^10 ≤ L

variable {L : ℝ} {h k : H} {f : Signal L}

theorem regime.large (hL : regime L) : large L := le_trans (by norm_num) hL

theorem regime.bound (hL : regime L) : 10^18 * gap L ≤ 1 := by
  rw [gap,← div_eq_mul_one_div,div_le_iff₀ (sq_pos_of_pos hL.large.pos)]
  have hp := pow_le_pow_left₀ (by norm_num) (show (10:ℝ)^10 ≤ L from hL) 2
  linarith

theorem eventual_regime : ∀ᶠ L in atTop, regime L := eventually_ge_atTop _

theorem Principal.objective_upper (hf : Principal h f) (s : SymbolLaws) (b : BaseTransform)
    (hL : regime L) (hh : h ∈ search L) (hk : k ∈ search L) :
    objective L k + ‖k-h‖^2 ≤ objective L h + tangent h (k-h) f := by
  have hu := le_trans (le_abs_self _) (hf.objective_tangent s b hL.large
    (search_extend hL.large.long hh) (search_extend hL.large.long hk))
  linarith only [hu,mul_le_mul_of_nonneg_right hL.bound (sq_nonneg ‖k-h‖)]

theorem objective_dist (s : SymbolLaws) (b : BaseTransform)
    (hL : regime L) (hh : h ∈ search L) (hk : k ∈ search L) :
    objective L k ≤ objective L h + 160016 * (1/L) * ‖k-h‖ := by
  obtain ⟨f,hf⟩ := principal_exists s b hL.large.long (hL.large.tiny hh).small
  have hu := hf.objective_upper s b hL hh hk
  have hv := le_trans (le_abs_self _) (hf.tangent_norm s b hL.large
    (search_extend hL.large.long hh) (k-h))
  linarith [sq_nonneg ‖k-h‖]

theorem convex_search (L : ℝ) : Convex ℝ (search L) := convex_closedBall _ _

theorem objective_midpoint (s : SymbolLaws) (b : BaseTransform)
    (hL : regime L) (hh : h ∈ search L) (hk : k ∈ search L) :
    objective L h + objective L k + (dist h k)^2 / 2 ≤
      2 * objective L (midpoint ℝ h k) := by
  let m := midpoint ℝ h k
  have hm : m ∈ search L := (convex_search L).midpoint_mem hh hk
  obtain ⟨f,hf⟩ := principal_exists s b hL.large.long (hL.large.tiny hm).small
  have hu := hf.objective_upper s b hL hm hh
  have hv := hf.objective_upper s b hL hm hk
  have he : k - m = -(h - m) := by
    rw [neg_sub]
    exact (right_sub_midpoint (R := ℝ) h k).trans (midpoint_sub_left (R := ℝ) h k).symm
  have hd : ‖h-m‖ = (2:ℝ)⁻¹ * dist h k := by
    rw [← dist_eq_norm,dist_comm]
    simp [m]
  rw [he,norm_neg,tangent_neg] at hv
  rw [hd] at hu hv
  change _ ≤ 2 * objective L m
  linarith only [hu,hv]

theorem maximizing_cauchy (s : SymbolLaws) (b : BaseTransform)
    (hL : regime L) {W : Set H} (hc : Convex ℝ W) (hs : W ⊆ search L) {u : ℕ → H}
    (hu : ∀ n, u n ∈ W) {a : ℝ} (hb : ∀ h ∈ W, objective L h ≤ a)
    (ht : Tendsto (fun n => objective L (u n)) atTop (𝓝 a)) : CauchySeq u := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hp : a - ε^2/4 < a := sub_lt_self _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hp))
  refine ⟨N,?_⟩
  intro i hi j hj
  have hv := objective_midpoint s b hL (hs (hu i)) (hs (hu j))
  have hw := hb _ (hc.midpoint_mem (hu i) (hu j))
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  linarith only [hv,hw,hN i hi,hN j hj]

theorem objective_maximum (s : SymbolLaws) (b : BaseTransform) (hL : regime L)
    {W : Set H} (hc : Convex ℝ W) (hcl : IsClosed W) (hs : W ⊆ search L) (hn : W.Nonempty) :
    ∃ h ∈ W, ∀ k ∈ W, objective L k ≤ objective L h := by
  have hb : BddAbove (objective L '' W) := by
    refine ⟨2,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (objective_bounds s b hL.large (search_extend hL.large.long (hs hw))).2
  let a := sSup (objective L '' W)
  have hu (w : H) (hw : w ∈ W) : objective L w ≤ a := le_csSup hb (mem_image_of_mem _ hw)
  obtain ⟨v,-,ht,hv⟩ := exists_seq_tendsto_sSup (hn.image (objective L)) hb
  choose u hmem he using hv
  have ht' : Tendsto (fun n => objective L (u n)) atTop (𝓝 a) := by
    simp_rw [he]
    exact ht
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (maximizing_cauchy s b hL hc hs hmem hu ht')
  have hx := hcl.mem_of_tendsto hw (Eventually.of_forall hmem)
  refine ⟨w,hx,fun k hk => (hu k hk).trans ?_⟩
  have hy : Tendsto (fun n => objective L w + 160016 * (1/L) * ‖u n - w‖)
      atTop (𝓝 (objective L w)) := by
    simpa using (tendsto_const_nhds (x := objective L w)).add
      (((hw.sub (tendsto_const_nhds (x := w))).norm).const_mul (160016 * (1/L)))
  exact le_of_tendsto_of_tendsto' ht' hy (fun n => objective_dist s b hL (hs hx) (hs (hmem n)))

end HeineShephard.Spectral
