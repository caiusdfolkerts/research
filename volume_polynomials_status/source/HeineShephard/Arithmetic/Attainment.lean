module

public import HeineShephard.Arithmetic.ShearFormula
public import HeineShephard.Arithmetic.GlobalBound
public import HeineShephard.Arithmetic.Profile

/-! The geometric minimum is attained in the part of the affine
section where calibration is valid. A change of optimal area detects
the phase transitions without introducing trigonometric parameters
in the first-order definition. -/

@[expose] public section
noncomputable section
open VolumePolynomials Filter
open scoped Topology

namespace HeineShephard.Arithmetic.Shear

def eligible (m k : ℕ) (A V : ℝ) : Prop :=
  1/2 < A ∧ lifted m k A V ∈ VolumeLocus (4+m) (3+k)

def attains (m k : ℕ) (l A V : ℝ) : Prop :=
  eligible m k A V ∧ ∀ B W, eligible m k B W → V - A + l*A ≤ W - B + l*B

def detected (m k : ℕ) (x : ℝ) : Prop :=
  ∃ l A V B W : ℝ, 0 < l ∧ l < 1/4 ∧ attains m k l A V ∧
    attains m k l B W ∧ A ≠ B ∧ l*x = 4*(V - A + l*A)

variable {m k n : ℕ} {l A B V W θ : ℝ} {u : Vertices}

theorem Optimal.attain (ho : Optimal n l u) (hl : 0 < l) (hl' : l < 1/4)
    (m k : ℕ) :
    ∃ V, attains m k l (massArea n u) V ∧
      V - massArea n u + l*massArea n u = score n l u := by
  obtain ⟨K,hh,ha,hm⟩ := ho.toPath.zonogon
  have hv : mixed K - massArea n u + l*massArea n u = score n l u := by
    rw [hm,score]
    ring
  refine ⟨mixed K,⟨⟨ho.large hl',(lifted_iff m k (ho.large hl')).mpr
    ⟨K,hh,ha,rfl⟩⟩,?_⟩,hv⟩
  intro B W h
  obtain ⟨P,hp,rfl,rfl⟩ := (lifted_iff m k h.1).mp h.2
  exact hv.trans_le (ho.body_bound hl hp)

theorem attained_value (h : attains m k l A V) (ho : Optimal n l u)
    (hl : 0 < l) (hl' : l < 1/4) :
    V - A + l*A = score n l u := by
  obtain ⟨W,hw,he⟩ := ho.attain hl hl' m k
  exact le_antisymm ((h.2 _ _ hw.1).trans_eq he) (he.symm.trans_le (hw.2 _ _ h.1))

theorem attained_area_antitone {l' : ℝ} (h : attains m k l A V)
    (h' : attains m k l' B W) (hlt : l < l') : B ≤ A := by
  by_contra! ha
  linarith [h.2 _ _ h'.1,h'.2 _ _ h.1,mul_pos (sub_pos.mpr hlt) (sub_pos.mpr ha)]

theorem phase_pos (hn : 0 < n) (h₁ : angle (n+1) ≤ θ) (h₂ : θ ≤ angle n) :
    0 < rate θ := by
  have ht := (angle_pos (Nat.succ_pos n)).trans_le h₁
  simpa using rate_strict ⟨le_rfl,Real.pi_pos.le⟩ ⟨ht.le,h₂.trans (angle_mem hn).2⟩ ht

theorem unique_open (hn : 2 ≤ n) (h₁ : angle (n+1) < θ) (h₂ : θ < angle n)
    (hl : rate θ < 1/4) (h : attains m k (rate θ) A V) :
    massArea n (profile n θ) = A := by
  have hn' : 0 < n := by omega
  have ht := (angle_pos (Nat.succ_pos n)).trans h₁
  have hc := profile_area_continuous hn' ht h₂.le
  have hm : θ ∈ Set.Icc 0 Real.pi := ⟨ht.le,h₂.le.trans (angle_mem hn').2⟩
  have hnbr : ∀ᶠ a in 𝓝 θ, angle (n+1) < a ∧ a < angle n ∧ rate a < 1/4 :=
    (eventually_gt_nhds h₁).and ((eventually_lt_nhds h₂).and
      (rate_continuous.continuousAt.eventually (Iio_mem_nhds hl)))
  apply le_antisymm
  · apply le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto _ (𝓝[>] θ) _)
    filter_upwards [hnbr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha ha'
    obtain ⟨W,hw,-⟩ := (profile_optimal hn ha.1.le ha.2.1.le).attain
      (phase_pos hn' ha.1.le ha.2.1.le) ha.2.2 m k
    exact attained_area_antitone h hw (rate_strict hm
      ⟨ht.le.trans (le_of_lt ha'),ha.2.1.le.trans (angle_mem hn').2⟩ ha')
  · apply ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto _ (𝓝[<] θ) _)
    filter_upwards [hnbr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha ha'
    obtain ⟨W,hw,-⟩ := (profile_optimal hn ha.1.le ha.2.1.le).attain
      (phase_pos hn' ha.1.le ha.2.1.le) ha.2.2 m k
    exact attained_area_antitone hw h (rate_strict
      ⟨((angle_pos (Nat.succ_pos n)).trans ha.1).le,ha.2.1.le.trans (angle_mem hn').2⟩ hm ha')

end HeineShephard.Arithmetic.Shear
