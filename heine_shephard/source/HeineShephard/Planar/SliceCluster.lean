module

public import HeineShephard.Planar.SliceLower

/-! # The upper cluster value and a first-order characterization -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter VolumePolynomials
open scoped Topology
namespace HeineShephard.Interaction

variable {e f w : ℝ} {k : ℕ}

theorem Cluster.sequence (h : Cluster k e f w) :
    ∃ R u b c : ℕ → ℝ, (∀ n, feasible k (R n) (u n) (b n) (c n)) ∧
      Tendsto R atTop atTop ∧ Tendsto b atTop (𝓝 (1-e/2)) ∧
      Tendsto c atTop (𝓝 (1-f/2)) ∧ Tendsto (fun n => u n - R n) atTop (𝓝 w) := by
  choose R u b c hR hfeas hb hc hu using
    fun n : ℕ => h n (1/(n+1:ℝ)) (by positivity)
  have ht {a : ℕ → ℝ} {x : ℝ} (hx : ∀ n, |a n - x| < 1/(n+1:ℝ)) :
      Tendsto a atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn
    rw [Real.dist_eq]
    exact (hx n).trans hn
  exact ⟨R,u,b,c,hfeas,tendsto_atTop_mono (fun n => (hR n).le) tendsto_natCast_atTop_atTop,
    ht hb,ht hc,ht hu⟩

theorem Cluster.limit (h : Cluster k e f w) : ∃ E, w ≤ E ∧ BodyRegion e f (2*E) := by
  obtain ⟨R,u,b,c,hf,hR,hb,hc,hu⟩ := h.sequence
  choose T E hT hE hregion hbound using fun n =>
    slice_upper (hf n).1 (hf n).2.1 (hf n).2.2.1 (hf n).2.2.2.1 (hf n).2.2.2.2
  have hh (n) := (hbound n).simple (hf n).1 (hE n)
  have hlim : Tendsto T atTop (𝓝 1) := by
    have ht : Tendsto (fun n => 4 / R n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hR
    have hs : Tendsto (fun n => 1-T n) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun n => (hh n).1) (fun n => (hh n).2.1)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hs
  have hen {b : ℕ → ℝ} {e : ℝ} (ht : Tendsto b atTop (𝓝 (1-e/2))) :
      Tendsto (fun n => 2*(1-b n*T n)) atTop (𝓝 e) := by
    have he := (tendsto_const_nhds (x := (2:ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub (ht.mul hlim))
    rw [show 2 * (1 - (1-e/2)*1) = e by ring] at he
    exact he
  obtain ⟨z,hz,φ,hφ,hz'⟩ := isCompact_Icc.tendsto_subseq hE
  have hu' := (hu.mul hlim).comp hφ.tendsto_atTop
  rw [mul_one] at hu'
  refine ⟨z, le_of_tendsto_of_tendsto hu' hz' (Eventually.of_forall fun n => (hh (φ n)).2.2), ?_⟩
  have hlim' := ((hen hb).comp hφ.tendsto_atTop).prodMk_nhds
    (((hen hc).comp hφ.tendsto_atTop).prodMk_nhds ((tendsto_const_nhds (x := (2:ℝ))).mul hz'))
  exact body_region_compact.isClosed.mem_of_tendsto hlim'
    (Eventually.of_forall fun n => hregion (φ n))

theorem cluster_max (k : ℕ) (he : e ∈ Ioo (0:ℝ) 2) (hf : f ∈ Ioo (0:ℝ) 2) :
    IsGreatest {w | Cluster k e f w} (bodyJ e f / 2) := by
  constructor
  · have h : BodyRegion e f (2*(bodyJ e f/2)) := by
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact bodyJ_attained (Ioo_subset_Icc_self he) (Ioo_subset_Icc_self hf)
    exact h.cluster k he.2 hf.2
  · intro w hw
    obtain ⟨E,hE,hh⟩ := Cluster.limit hw
    linarith only [hE,hh.le]

theorem cluster_graph (k : ℕ) (he : e ∈ Ioo (0:ℝ) 2) (hf : f ∈ Ioo (0:ℝ) 2) :
    bodyJ e f = w ↔ Cluster k e f (w/2) ∧ ∀ z, Cluster k e f z → z ≤ w/2 := by
  have h := cluster_max k he hf
  constructor
  · rintro rfl
    exact h
  · intro hh
    have heq := h.unique (show IsGreatest {z | Cluster k e f z} (w/2) from hh)
    linarith only [heq]

end HeineShephard.Interaction
