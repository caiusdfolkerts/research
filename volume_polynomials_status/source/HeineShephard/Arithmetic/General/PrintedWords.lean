module

public import HeineShephard.Arithmetic.General.PrintedScale

/-!
# Equal slopes and cancellation over the full free monoid

The fibers of the direction function consist of a reduced word followed by
any number of second letters. The row correction telescopes on these fibers.
The same cancellation works in a single absolutely convergent sum over words.
-/

@[expose] public section
noncomputable section
open Matrix MatrixMortality

namespace HeineShephard.Arithmetic.General.Printed

variable {s m : ℕ}

def more (w : Word s) := w ++ [1]

theorem more_inj : Function.Injective (more (s := s)) :=
  fun _ _ h => List.append_cancel_right h

theorem reduced_iff (w : Word s) : reduced w ↔ w ∉ Set.range more := by
  constructor
  · rintro hr ⟨v,rfl⟩
    simp [more,reduced] at hr
  · intro h h'
    apply h
    cases hw : w.reverse with
    | nil => simp [hw] at h'
    | cons a v =>
      have ha : a = 1 := by simpa [hw] using h'
      refine ⟨v.reverse,?_⟩
      rw [more,← ha,← List.reverse_cons,← hw,List.reverse_reverse]

theorem slope_more (w : Word s) : slope (more w) = slope w := by
  induction w with
  | nil => exact slope_second
  | cons a w ih =>
    change slope (a :: more w) = slope (a :: w)
    rw [slope_cons,ih,slope_cons]

theorem slope_replicate (w : Word s) (k : ℕ) :
    slope (w ++ List.replicate k 1) = slope w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ',← List.append_assoc]
    exact (slope_more _).trans ih

theorem reduce (w : Word s) :
    ∃ v : Word s, reduced v ∧ ∃ k : ℕ, w = v ++ List.replicate k 1 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],reduced_nil,0,rfl⟩
  | append_singleton w a ih =>
    by_cases ha : a = 1
    · obtain ⟨v,hv,k,rfl⟩ := ih
      exact ⟨v,hv,k+1,by rw [List.replicate_succ',List.append_assoc,ha]⟩
    · exact ⟨w ++ [a],by simpa [reduced] using ha,0,by simp⟩

theorem fiber {v : Word s} (hv : reduced v) (w : Word s) :
    slope w = slope v ↔ ∃ k : ℕ, w = v ++ List.replicate k 1 := by
  constructor
  · obtain ⟨u,hu,k,rfl⟩ := reduce w
    rw [slope_replicate]
    intro h
    exact ⟨k,by rw [reduced_injective hu hv h]⟩
  · rintro ⟨k,rfl⟩
    exact slope_replicate _ _

/-- Cancellation of all non-reduced words, without imposing an order on the sum. -/
theorem collapse {F : Word s → ℝ} (hf : Summable F) {y : ℝ}
    (h : HasSum (fun w => if reduced w then F w else 0) y) :
    HasSum (fun w => F w - F (more w)) y := by
  let G : Word s → ℝ := fun w => if reduced w then 0 else F w
  have hg : ∀ w, w ∉ Set.range more → G w = 0 := by
    intro w hw
    exact ite_eq_left ((reduced_iff _).mpr hw)
  have hs : HasSum G ((∑' w, F w) - y) := by
    apply (hf.hasSum.sub h).congr_fun
    intro w
    dsimp only [G]
    split <;> simp
  have hs' : HasSum (fun w => F (more w)) ((∑' w, F w) - y) := by
    apply ((more_inj.hasSum_iff hg).mpr hs).congr_fun
    intro w
    simp [G,reduced_iff]
  simpa only [sub_sub_cancel] using hf.hasSum.sub hs'

variable (e : Program s m)

theorem normalized_prob (w : Word s) (j : State m) :
    prob (normalizedCode e) w j =
      (prob e w j - rho e * prob e (more w) j) / (1 - rho e) := by
  have h : prob e (more w) =
      (initial e ᵥ* transition e 1) ᵥ* wordProduct (transition e) w.reverse := by
    simp [prob,more,Matrix.vecMul_vecMul]
  rw [h,prob,normalized_transition,normalized_initial]
  simp only [prob,p,Matrix.vecMul,dotProduct,div_mul_eq_mul_div,sub_mul,mul_assoc,
    ← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]

def originalMass (j : State m) (w : Word s) : ℝ :=
  (rho e : ℝ)^w.length * (prob e w j : ℝ)

def atom (j : State m) (w : Word s) : ℝ :=
  r s * (rho e : ℝ)^w.length * (prob (normalizedCode e) w j : ℝ)

theorem atom_eq (j : State m) (w : Word s) :
    atom e j w = (factor e : ℝ) * (originalMass e j w - originalMass e j (more w)) := by
  rw [atom,normalized_prob,factor,originalMass,originalMass]
  simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,rQ_cast,
    show (more w).length = w.length+1 by simp [more],pow_succ]
  ring

variable [Proper e]

theorem mass_le (j : State m) (w : Word s) :
    ‖originalMass e j w‖ ≤ (rho e : ℝ)^w.length := by
  have hp : (0:ℝ) ≤ (rho e : ℝ)^w.length := pow_nonneg (Rat.cast_pos.mpr (rho_pos e)).le _
  rw [originalMass,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg hp (Rat.cast_nonneg.mpr ((prob_laws e w).2 j)))]
  exact mul_le_of_le_one_right hp (by exact_mod_cast prob_le e w j)

theorem original_summable (j : State m) : Summable (originalMass e j) :=
  (summable_pow_length _ (Rat.cast_pos.mpr (rho_pos e)).le (rho_contract e)).of_norm_bounded
    (mass_le e j)

theorem atom_summable (j : State m) : Summable (atom e j) := by
  have h := original_summable e j
  simp_rw [funext (atom_eq e j)]
  exact (h.sub (h.comp_injective more_inj)).mul_left _

/-- The aggregate row in the displayed formula following (6.3). -/
theorem aggregate (v : Word s) (j : State m) :
    HasSum (fun k : ℕ => (rho e : ℝ)^k *
        (prob (normalizedCode e) (v ++ List.replicate k 1) j : ℝ))
      ((prob e v j : ℝ) / (1 - (rho e : ℝ))) := by
  let F (k : ℕ) := (rho e : ℝ)^k * (prob e (v ++ List.replicate k 1) j : ℝ)
  have hρ : 0 < (rho e : ℝ) := Rat.cast_pos.mpr (rho_pos e)
  have hρ' : (rho e : ℝ) < 1 := by exact_mod_cast rho_lt e
  have hf : Summable F := by
    apply (summable_geometric_of_lt_one hρ.le hρ').of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ F k from mul_nonneg (pow_nonneg hρ.le _)
        (Rat.cast_nonneg.mpr ((prob_laws e _).2 j)))]
    exact mul_le_of_le_one_right (pow_nonneg hρ.le _) (by exact_mod_cast prob_le e _ j)
  have hs : HasSum (fun k => F k - F (k+1)) (F 0) := by
    have hh : HasSum (fun k => F (k+1)) (∑' k, F (k+1)) :=
      (hf.comp_injective Nat.succ_injective).hasSum
    have ht := hf.hasSum.sub hh
    rw [hf.tsum_eq_zero_add,add_sub_cancel_right] at ht
    exact ht
  have h0 : F 0 = (prob e v j : ℝ) := by simp [F]
  rw [← h0]
  apply (hs.div_const (1-(rho e : ℝ))).congr_fun
  intro k
  simp only [F,normalized_prob,List.replicate_succ',← List.append_assoc,
    more,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,pow_succ]
  ring

end HeineShephard.Arithmetic.General.Printed
