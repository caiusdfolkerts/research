module

public import HeineShephard.Arithmetic.BoundaryStep

/-! The distinguished parameter values and their first Dirichlet
eigenvectors. -/

@[expose] public section
noncomputable section

open Real
namespace HeineShephard.Arithmetic.Shear

def rate (θ : ℝ) : ℝ := 1 - cos θ

def angle (n : ℕ) : ℝ := π / n

def cut (n : ℕ) : ℝ := rate (angle n)

theorem rate_strict : StrictMonoOn rate (Set.Icc 0 π) := by
  intro x hx y hy h
  exact sub_lt_sub_left (strictAntiOn_cos hx hy h) _

@[simp] theorem rate_zero : rate 0 = 0 := by simp [rate]

theorem rate_continuous : Continuous rate := continuous_const.sub continuous_cos

variable {n m : ℕ}

theorem angle_pos (hn : 0 < n) : 0 < angle n := div_pos pi_pos (by positivity)

theorem angle_mem (hn : 0 < n) : angle n ∈ Set.Icc 0 π := by
  refine ⟨(angle_pos hn).le,?_⟩
  exact div_le_self pi_pos.le (by exact_mod_cast hn)

theorem angle_lt (hn : 0 < n) (hnm : n < m) : angle m < angle n := by
  apply div_lt_div_of_pos_left pi_pos (by positivity)
  exact_mod_cast hnm

theorem angle_mul (hn : 0 < n) : (n : ℝ) * angle n = π := by
  unfold angle
  field_simp

theorem cut_pos (hn : 0 < n) : 0 < cut n := by
  have h := rate_strict ⟨le_rfl,pi_pos.le⟩ (angle_mem hn) (angle_pos hn)
  rwa [rate_zero] at h

theorem cut_lt (hn : 0 < n) (hnm : n < m) : cut m < cut n :=
  rate_strict (angle_mem (by omega)) (angle_mem hn) (angle_lt hn hnm)

theorem cut_le (hn : 0 < n) (hnm : n ≤ m) : cut m ≤ cut n := by
  rcases lt_or_eq_of_le hnm with h|h
  · exact (cut_lt hn h).le
  · rw [h]

theorem cut_four : 1/4 < cut 4 := by
  norm_num only [cut,rate,angle,Nat.cast_ofNat,cos_pi_div_four]
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem cut_five : cut 5 < 1/4 := by
  norm_num only [cut,rate,angle,Nat.cast_ofNat,cos_pi_div_five]
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), sqrt_nonneg (5:ℝ)]

theorem cut_small (hn : 5 ≤ n) : cut n < 1/4 :=
  lt_of_le_of_lt (cut_le (by norm_num) hn) cut_five

theorem small_cut_index (hn : 0 < n) (h : cut n < 1/4) : 5 ≤ n := by
  by_contra! h'
  exact (cut_le hn (show n ≤ 4 by omega)).not_gt (h.trans cut_four)

theorem find_phase {l : ℝ} (hl : 0 < l) (hl' : l < 1/4) :
    ∃ n : ℕ, 4 ≤ n ∧ ∃ θ : ℝ, angle (n+1) < θ ∧ θ ≤ angle n ∧ rate θ = l := by
  let θ := arccos (1-l)
  have ht : 0 < θ := arccos_pos.mpr (by linarith)
  have he : rate θ = l := by
    rw [rate, show cos θ = 1-l from cos_arccos (by linarith) (by linarith)]
    ring
  have ht' : θ < angle 4 := by
    apply (rate_strict.lt_iff_lt ⟨ht.le, arccos_le_pi _⟩ (angle_mem (by norm_num))).mp
    rw [he]
    exact hl'.trans cut_four
  let n := ⌊π/θ⌋₊
  have hn : 4 ≤ n := by
    apply Nat.le_floor
    rw [le_div_iff₀ ht]
    unfold angle at ht'
    norm_num at ht' ⊢
    linarith
  refine ⟨n,hn,θ,?_,?_,he⟩
  · have h := (div_lt_iff₀ ht).mp (show π/θ < (n:ℝ)+1 from Nat.lt_floor_add_one _)
    rw [angle,div_lt_iff₀ (by positivity),Nat.cast_add,Nat.cast_one]
    linarith
  · have h := (le_div_iff₀ ht).mp (Nat.floor_le (div_pos pi_pos ht).le)
    rw [angle,le_div_iff₀ (by positivity)]
    unfold n
    linarith

def sineMode (n : ℕ) (j : ℕ) : ℝ := sin (j * angle n)

theorem sine_step (x θ : ℝ) :
    (sin x - sin (x-θ)) - (sin (x+θ) - sin x) = 2 * rate θ * sin x := by
  rw [rate, sin_sub, sin_add]
  ring

theorem sine_mode (hn : 2 ≤ n) : Mode n (cut n) (sineMode n) := by
  have hn' : 0 < n := by omega
  refine ⟨⟨by simp [sineMode], by rw [sineMode, angle_mul hn', sin_pi]⟩, ?_, ?_⟩
  · intro j hj hj'
    apply sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (angle_pos hn'))
    rw [← angle_mul hn']
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hj') (angle_pos hn')
  · intro j _
    simp only [step,sineMode,cut,Nat.cast_add,Nat.cast_one]
    convert sine_step (((j:ℝ)+1)*angle n) (angle n) using 1
    ring_nf

end HeineShephard.Arithmetic.Shear
