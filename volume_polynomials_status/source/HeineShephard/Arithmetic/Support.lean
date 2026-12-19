module

public import HeineShephard.Arithmetic.Phases

/-! # Support and uniqueness in the open phases

For every optimal finite distribution the nonzero weights occupy
exactly N consecutive sites in the open N-th phase. The proof keeps
track of arbitrary zero padding on either side. -/

@[expose] public section
noncomputable section
open Real Finset

namespace HeineShephard.Arithmetic.Shear

variable {n m k : ℕ} {l : ℝ} {u v : Vertices}

/-- Strict coercivity below the transition excludes other minimizers
on a fixed interval. -/
theorem Stationary.unique (hu : Stationary n l u) (hp : Path n u)
    (hn : 2 ≤ n) (hl : l < cut n) (hv : Path n v) (he : score n l v ≤ score n l u) :
    ∀ j ≤ n, v j = u j := by
  let w : Vertices := fun j => v j - u j
  have hw : EndsZero n w := by simp [EndsZero,w,hp.start,hp.finish,hv.start,hv.finish]
  have ha : vary u w 1 = v := by funext i; simp [vary,w]
  rw [← ha,score_vary,hu.first hw,mul_zero,add_zero,one_pow,one_mul,
    add_le_iff_nonpos_right,quad] at he
  have hz : normSq n w ≤ 0 := by
    by_contra! hw'
    linarith [(sine_mode hn).picone hw,mul_lt_mul_of_pos_right hl hw']
  intro j hj
  rcases hj.eq_or_lt with h|h
  · rw [h,hp.finish,hv.finish]
  by_contra hv'
  have hw' : w j ≠ 0 := sub_ne_zero.mpr hv'
  exact hz.not_gt (sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,mem_range.mpr h,sq_pos_of_ne_zero hw'⟩)

theorem Optimal.price_le_cut (hu : Optimal n l u) (hn : 2 ≤ n)
    (hp : ∀ j < n, 0 < step u j) : l ≤ cut n := by
  have hs := sine_mode hn
  by_contra! hl
  have hq : quad n l (sineMode n) < 0 := by
    rw [hs.quad_eq]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) (hs.norm_pos hn)
  obtain ⟨v,hv,hd,hv',hf⟩ : ∃ v, EndsZero n v ∧ (∃ j < n, step v j < 0) ∧
      quad n l v < 0 ∧ firstVariation n l u v ≤ 0 := by
    rcases le_total (firstVariation n l u (sineMode n)) 0 with h|h
    · exact ⟨_,hs.1,hs.falls hn,hq,h⟩
    exact ⟨_,hs.1.neg,hs.rises hn,by simpa using hq,by simpa using h⟩
  obtain ⟨t,ht,hp',-⟩ := hit_boundary hu.toPath hp hv hd
  have h := hu.lower _ _ hp'
  rw [score_vary] at h
  linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hf,mul_neg_of_pos_of_neg (sq_pos_of_pos ht) hv']

theorem Optimal.no_gaps (hu : Optimal (m+1) l u) (hl : 0 < l)
    (hk : k ≤ m) (hz : step u k = 0) : u k = 0 ∨ u k = 1 := by
  let f (j : ℕ) := (step u j)^2/2 + l*(u j*(1-u j))
  have he : score m l (skipAt u k) = ∑ i ∈ range m, skipAt f k i := by
    rw [score_sum]
    apply sum_congr rfl
    intro i _
    rw [step_skip hz]
    simp only [skipAt,f]
    split <;> rfl
  have hb := hu.lower m _ (hu.toPath.skip hk hz)
  rw [he,score_sum,sum_skip f hk,add_le_iff_nonpos_right] at hb
  have hu' := hu.bounds (show k ≤ m + 1 by omega)
  by_contra! hn
  have hf : 0 < f k := by
    simp only [f,hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,zero_add]
    exact mul_pos hl (mul_pos (hu'.1.lt_of_ne hn.1.symm) (sub_pos.mpr (hu'.2.lt_of_ne hn.2)))
  exact hb.not_gt hf

theorem Path.pad_right (hu : Path m u) (hm : m < n) (l : ℝ) :
    ∃ v, Path n v ∧ score n l v = score m l u ∧ step v (n-1) = 0 := by
  obtain _|n := n
  · omega
  obtain ⟨w,hw,he⟩ := hu.extend (show m ≤ n by omega) l
  let v : Vertices := fun j => if j ≤ n then w j else 1
  have hv (j : ℕ) (hj : j ≤ n) : v j = w j := ite_eq_left hj
  have hstep (j : ℕ) (hj : j < n) : step v j = step w j := by
    rw [step,hv _ hj,hv _ hj.le,step]
  have hz : step v n = 0 := by simp [step,v,hw.finish]
  refine ⟨v,⟨(hv _ (Nat.zero_le n)).trans hw.start,by simp [v],?_⟩,?_,hz⟩
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · rw [hstep _ h]
      exact hw.inc _ h
    · rw [h,hz]
  rw [← he,score_sum,score_sum,sum_range_succ,hz,hv _ le_rfl,hw.finish]
  norm_num
  apply sum_congr rfl
  intro j hj
  rw [hstep _ (mem_range.mp hj),hv _ (mem_range.mp hj).le]

theorem Optimal.open_support (hu : Optimal m l u)
    (hn : 2 ≤ n) (h₁ : cut (n+1) < l) (h₂ : l < cut n) :
    ∃ a : ℕ, a+n ≤ m ∧ ∀ j ≤ n, u (a+j) = profile n (argument l) j := by
  obtain ⟨ha,hb,he⟩ := phase_arguments hn h₁.le h₂.le
  have ht := (angle_pos (Nat.succ_pos n)).trans_le ha
  have hn' : 0 < n := by omega
  have hp := profile_path hn' ht hb
  have hs : Stationary n l (profile n (argument l)) := by
    simpa only [he] using (profile_stationary (n := n) (θ := argument l))
  have hl := (cut_pos (Nat.succ_pos n)).trans h₁
  induction m generalizing u with
  | zero => exact (lt_irrefl _ hu.toPath.pos).elim
  | succ m ih =>
    rcases lt_trichotomy (m+1) n with h|h|h
    · obtain ⟨v,hv,hv',hz⟩ := hu.toPath.pad_right h l
      have he' := hs.unique hp hn h₂ hv (hv'.trans_le (hu.lower _ _ hp))
      have hs' := profile_strict hn' ht hb (n-1) (by omega)
      rw [step,← he' _ (by omega),← he' _ (by omega)] at hs'
      exact (hs'.ne hz.symm).elim
    · subst n
      exact ⟨0,by omega,fun j hj => by
        rw [Nat.zero_add]
        exact hs.unique hp hn h₂ hu.toPath (hu.lower _ _ hp) j hj⟩
    have hlong : cut (m+1) < l := (cut_le (Nat.succ_pos n) h).trans_lt h₁
    obtain ⟨k,hk,hz⟩ : ∃ k ≤ m, step u k = 0 := by
      by_contra! hg
      exact hlong.not_ge (hu.price_le_cut (by omega)
        (fun j hj => (hu.inc _ hj).lt_of_ne (hg j (by omega)).symm))
    have hv := hu.toPath.skip hk hz
    have ho := hu.of_same_score hv
      (le_antisymm (hu.toPath.shorten hk hz hl.le) (hu.lower _ _ hv))
    obtain ⟨a,hma,hja⟩ := ih ho
    rcases hu.no_gaps hl hk hz with hk₀|hk₁
    · refine ⟨a+1,by omega,?_⟩
      intro j hj
      rw [← hja j hj,show a+1+j = a+j+1 by omega,skipAt]
      split
      · rename_i h'
        apply le_antisymm
        · exact (hu.monotone h' (by omega)).trans
            (hk₀.le.trans (hu.bounds (by omega)).1)
        exact hu.monotone (by omega) (by omega)
      rfl
    refine ⟨a,by omega,?_⟩
    intro j hj
    rw [← hja j hj,skipAt]
    split
    · rfl
    rename_i h'
    apply le_antisymm (hu.monotone (by omega) (by omega))
    exact (hu.bounds (by omega)).2.trans (hk₁.ge.trans (hu.monotone (by omega) (by omega)))

theorem Path.padded_score (hu : Path m u) (hv : Path n v) (hk : k+n ≤ m)
    (he : ∀ j ≤ n, u (k+j) = v j) (l : ℝ) : score m l u = score n l v := by
  let f (j : ℕ) := (step u j)^2/2 + l*(u j*(1-u j))
  have hz (j : ℕ) (hj : j ≤ k) : u j = 0 := by
    apply le_antisymm _ (hu.bounds (by omega)).1
    exact (hu.monotone hj (by omega)).trans_eq (by simpa [hv.start] using he 0 (Nat.zero_le _))
  have ho (j : ℕ) (hj : k+n ≤ j) (hj' : j ≤ m) : u j = 1 := by
    apply le_antisymm (hu.bounds hj').2
    exact (hv.finish.symm.trans (he n le_rfl).symm).trans_le (hu.monotone hj hj')
  have h₁ : ∑ j ∈ range k, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    simp [f,step,hz _ hj',hz _ hj'.le]
  have h₂ : ∑ j ∈ range m, f j = ∑ j ∈ range (k+n), f j := by
    symm
    apply sum_subset (range_mono hk)
    intro j hj hj'
    simp only [mem_range,not_lt] at hj hj'
    simp [f,step,ho _ hj' hj.le,ho (j+1) (by omega) hj]
  rw [score_sum,score_sum,h₂,sum_range_add,h₁,zero_add]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp only [f,step,Nat.add_assoc,he _ hj',he _ hj'.le]

theorem open_optimal_iff (hu : Path m u)
    (hn : 2 ≤ n) (h₁ : cut (n+1) < l) (h₂ : l < cut n) :
    Optimal m l u ↔ ∃ a : ℕ, a+n ≤ m ∧ ∀ j ≤ n, u (a+j) = profile n (argument l) j := by
  refine ⟨fun h => h.open_support hn h₁ h₂,?_⟩
  rintro ⟨a,ha,h⟩
  have ho := phase_optimal hn h₁.le h₂.le
  exact ho.of_same_score hu (hu.padded_score ho.toPath ha h l)

/-- The trigonometric formula for the weights of every minimizing
finite distribution, with arbitrary integer translation. -/
theorem Optimal.open_weights (hu : Optimal m l u)
    (hn : 2 ≤ n) (h₁ : cut (n+1) < l) (h₂ : l < cut n) :
    ∃ a : ℕ, a+n ≤ m ∧
      (∀ i < m, 0 < step u i ↔ a ≤ i ∧ i < a+n) ∧
      ∀ j < n, step u (a+j) =
        sin (argument l / 2) / sin (n*argument l/2) *
          cos (((j:ℝ)+1-((n:ℝ)+1)/2)*argument l) := by
  obtain ⟨a,ha,h⟩ := hu.open_support hn h₁ h₂
  obtain ⟨hl,hb,-⟩ := phase_arguments hn h₁.le h₂.le
  have ht := (angle_pos (Nat.succ_pos n)).trans_le hl
  have hn' : 0 < n := by omega
  have hp := profile_path hn' ht hb
  have he (j : ℕ) (hj : j < n) : step u (a+j) = step (profile n (argument l)) j := by
    rw [step,step,Nat.add_assoc,h _ hj,h _ hj.le]
  refine ⟨a,ha,?_,fun j hj => (he j hj).trans (profile_weights _ _ _)⟩
  intro i hi
  constructor
  · intro hpos
    have hz : u a = 0 := by simpa [hp.start] using h 0 (Nat.zero_le n)
    have ho := (h n le_rfl).trans hp.finish
    rw [step,sub_pos] at hpos
    constructor
    · by_contra! hh
      linarith [hu.monotone hh (show a ≤ m by omega),(hu.bounds hi.le).1]
    by_contra! hh
    linarith [hu.monotone hh hi.le,(hu.bounds hi).2]
  rintro ⟨hi₀,hi₁⟩
  rw [← Nat.add_sub_of_le hi₀,he _ (by omega)]
  exact profile_strict hn' ht hb _ (by omega)

/-- The exterior comparison for the last weight, including the
one-site case. -/
theorem exterior_iff {θ : ℝ} (hn : 0 < n) (ht : 0 < θ) (hu : θ ≤ angle n) :
    step (profile n θ) (n-1) ≤ rate θ ↔ cut (n+1) ≤ rate θ := by
  have hc := hu.trans (angle_mem hn).2
  have hs : 0 < sin (n*θ/2) := pos_of_mul_pos_right (profile_denom hn ht hu) (by norm_num)
  have hs' := sin_pos_of_pos_of_lt_pi (half_pos ht) (show θ/2 < π by linarith [pi_pos])
  have he : step (profile n θ) (n-1) - rate θ =
      sin (θ/2) / sin (n*θ/2) * cos (((n:ℝ)+1)*θ/2) := by
    rw [profile_weights,Nat.cast_sub hn,Nat.cast_one,
      show ((n:ℝ)-1+1-((n:ℝ)+1)/2)*θ = n*θ/2-θ/2 by ring,
      show ((n:ℝ)+1)*θ/2 = n*θ/2+θ/2 by ring,cos_sub,cos_add]
    have ht' : rate θ = 2 * sin (θ/2)^2 := by
      rw [rate,sin_sq_eq_half_sub,show 2*(θ/2) = θ by ring]
      ring
    rw [ht',div_mul_eq_mul_div,div_mul_eq_mul_div,sub_eq_iff_eq_add]
    apply (mul_right_cancel₀ hs.ne')
    rw [add_mul,div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne']
    ring
  have hm : ((n:ℝ)+1)*θ/2 ∈ Set.Icc 0 π := by
    constructor
    · positivity
    linarith [angle_bound hn hu]
  have hm' : π/2 ∈ Set.Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have he' (x : ℝ) : sin (θ/2) / sin (n*θ/2) * x ≤ 0 ↔ x ≤ 0 := by
    have h' := div_pos hs' hs
    exact ⟨fun h => le_of_not_gt (fun hx => h.not_gt (mul_pos h' hx)),
      fun h => mul_nonpos_of_nonneg_of_nonpos h'.le h⟩
  rw [← sub_nonpos,he,he',
    ← cos_pi_div_two,strictAntiOn_cos.le_iff_ge hm hm',cut,
    rate_strict.le_iff_le (angle_mem (Nat.succ_pos n)) ⟨ht.le,hc⟩,
    angle,Nat.cast_succ,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end HeineShephard.Arithmetic.Shear
