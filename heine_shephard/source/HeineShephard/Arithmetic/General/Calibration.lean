module

public import HeineShephard.Arithmetic.General.Diagram

/-! # Calibration of all reference segments in the common frame -/

@[expose] public section
noncomputable section
open VolumePolynomials

namespace HeineShephard.Arithmetic.General

variable {s m : ℕ}

variable {e : Program s m} {B C : State m → K2} {a b : Letter s → ℝ}

theorem digit_injective : Function.Injective (digit (s := s)) := by
  intro u v h
  apply Fin.ext
  exact_mod_cast (add_right_cancel (show (u.val:ℝ)+1 = v.val+1 from h))

theorem pair_same_sign (hb : ∀ i : Letter s, |b i| = q s) :
    ∃ i j, i ≠ j ∧ b i = b j := by
  by_cases h : b 0 = b 1
  · exact ⟨0,1,by simp,h⟩
  by_cases h' : b 0 = b (third s)
  · have hn : (0 : Letter s) ≠ third s := by
      intro he
      have hval := congrArg Fin.val he
      simp [third] at hval
    exact ⟨0,third s,hn,h'⟩
  refine ⟨1,third s,third_ne.symm,?_⟩
  have hs (i : Letter s) := (abs_eq (q_pos s).le).mp (hb i)
  rcases hs 0 with h₀|h₀ <;> rcases hs 1 with h₁|h₁ <;>
    rcases hs (third s) with h₂|h₂ <;>
    first | exact h₁.trans h₂.symm | exact (h (h₀.trans h₁.symm)).elim |
      exact (h' (h₀.trans h₂.symm)).elim

theorem pair_central (h : (target e).Fits (place B C a b)) (i j : Letter s) :
    |(0-a i)*(1-b j) - (1-b i)*(0-a j)| = (q s-1) * |digit i - digit j| := by
  have he := h (.S i) (.S j) .I
  simp only [place, Diagram.table, target, central, triple_rrr] at he
  exact he

theorem common_sign (h : (target e).Fits (place B C a b)) (hb : ∀ i, |b i| = q s) :
    ∃ z : ℝ, |z| = q s ∧ b = fun _ => z := by
  obtain ⟨i,j,hij,hb'⟩ := pair_same_sign hb
  have ha : a i ≠ a j := by
    intro he
    have hd : 0 < (q s-1) * |digit i - digit j| :=
      mul_pos (sub_pos.mpr (by unfold q; linarith [r_pos s])) (abs_pos.mpr (sub_ne_zero.mpr (digit_injective.ne hij)))
    rw [← pair_central h, he, hb', mul_comm, sub_self, abs_zero] at hd
    exact lt_irrefl _ hd
  refine ⟨b i, hb i, ?_⟩
  funext k
  have he : triple (ref (a i) (b i)) (ref (a k) (b k)) (ref (a j) (b j)) = 0 :=
    h (.S i) (.S k) (.S j)
  rw [triple_rrr, ← hb', sub_self,zero_mul,sub_zero,abs_eq_zero] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ha.symm))).symm

theorem pair_distance (hv : Valid e) {q : ℝ}
    (h : (target e).Fits (place B C a (fun _ => q))) (i j : Letter s) :
    |a i-a j| = |digit i - digit j| := by
  have he := h (.C (anchor e)) (.S i) (.S j)
  simp only [place, Diagram.table, triple_CSS, h.height_C (target_area hv)] at he
  exact mul_right_cancel₀ (target_height hv).ne' he

theorem signs_fixed (hv : Valid e) (h : (target e).Fits (place B C a b))
    (hb : ∀ i, |b i| = q s) : b = fun _ => q s := by
  obtain ⟨z,hq,rfl⟩ := common_sign h hb
  have he := h (.S 0) (.S 1) .I
  simp only [place, Diagram.table, central, triple_SSI, pair_distance hv h,
    target, digit_first, digit_second] at he
  norm_num at he
  have he' : z = q s := by
    rcases (abs_eq (q_pos s).le).mp hq with hq|hq
    · exact hq
    · rw [hq,abs_of_neg (by linarith [q_pos s] : -q s - 1 < 0)] at he
      linarith
  rw [he']

theorem distances_slide (hd : ∀ i j, |a i - a j| = |digit i - digit j|) :
    ∃ u v : ℝ, |u| = 1 ∧ (fun i => u*a i + v*(q s-1)) = digit := by
  let u := a 1 - a 0
  have hr : |u| = 1 := by
    unfold u
    rw [hd, digit_second, digit_first]
    norm_num
  have hs (i j : Letter s) : (a i-a j)^2 = (digit i-digit j)^2 := by
    rw [← sq_abs, ← sq_abs (digit i-digit j), hd]
  refine ⟨u,(1-u*a 0)/(q s-1),hr,?_⟩
  funext i
  rw [div_mul_cancel₀ _ (by unfold q; linarith [r_pos s] : q s - 1 ≠ 0)]
  have h₀ := hs i 0
  have h₁ := hs i 1
  have h₂ := hs 1 0
  simp only [digit_first,digit_second] at h₀ h₁ h₂
  unfold u
  nlinarith

theorem calibrated (hv : Valid e)
    (hc : cubic coordinates (target e).table ∈ VolumeLocus (size s m) 3) :
    ∃ Z, MixedData e Z := by
  obtain ⟨B,C,a,b,h,hb⟩ := Diagram.normalized coordinates (target_symm hv)
    (target_area hv) (target_height hv) hc
  have he := signs_fixed hv h hb
  subst b
  obtain ⟨r,s,hr,hs⟩ := distances_slide (pair_distance hv h)
  obtain ⟨B',C',hf⟩ := h.move r s hr
  rw [hs] at hf
  exact ⟨B',(target_data hv B').mp (hf.data (target_area hv))⟩

theorem valid_cubic_iff [Proper e] (hv : Valid e) :
    cubic coordinates (target e).table ∈ VolumeLocus (size s m) 3 ↔
      Empty e := by
  constructor
  · intro h
    exact (planar_criterion e).mp ⟨hv,calibrated hv h⟩
  · intro he
    exact Diagram.data_locus coordinates (q_ge s)
      ((target_data hv _).mpr (states_mixed he))

end HeineShephard.Arithmetic.General
