module

public import HeineShephard.Arithmetic.DigitDiagram

/-!
# Calibrating the four reference vectors

With both planes already fixed, the four second coordinates have absolute
value five. Two of the first three have the same sign. Their independence
and the vanishing triple with any third reference force all signs to
agree. The remaining determinants and quotient heights remove the sign
ambiguity and determine all horizontal distances.
-/

@[expose] public section
noncomputable section
open VolumePolynomials

namespace HeineShephard.Arithmetic.Six

variable {e : Program} {B C : State → K2} {a b : Letter → ℝ}

theorem digit_injective : Function.Injective digit := by
  intro u v h
  apply Fin.ext
  exact_mod_cast (add_right_cancel (show (u.val:ℝ)+1 = v.val+1 from h))

theorem pair_same_sign (hb : ∀ i : Letter, |b i| = 5) :
    ∃ i j, i ≠ j ∧ b i = b j := by
  by_cases h : b 0 = b 1
  · exact ⟨0,1,by decide,h⟩
  by_cases h' : b 0 = b 2
  · exact ⟨0,2,by decide,h'⟩
  refine ⟨1,2,by decide,?_⟩
  have hs (i : Letter) := (abs_eq (by norm_num : (0:ℝ) ≤ 5)).mp (hb i)
  rcases hs 0 with h₀|h₀ <;> rcases hs 1 with h₁|h₁ <;> rcases hs 2 with h₂|h₂ <;>
    first | exact h₁.trans h₂.symm | exact (h (h₀.trans h₁.symm)).elim |
      exact (h' (h₀.trans h₂.symm)).elim

theorem pair_central (h : (target e).Fits (place B C a b)) (i j : Letter) :
    |(0-a i)*(1-b j) - (1-b i)*(0-a j)| = 4 * |digit i - digit j| := by
  have he := h (.S i) (.S j) .I
  simp only [place, Diagram.table, target, central, triple_rrr] at he
  norm_num at he ⊢
  exact he

theorem common_sign (h : (target e).Fits (place B C a b)) (hb : ∀ i, |b i| = 5) :
    ∃ q : ℝ, |q| = 5 ∧ b = fun _ => q := by
  obtain ⟨i,j,hij,hb'⟩ := pair_same_sign hb
  have ha : a i ≠ a j := by
    intro he
    have hd : 0 < 4 * |digit i - digit j| :=
      mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr (digit_injective.ne hij)))
    rw [← pair_central h, he, hb', mul_comm, sub_self, abs_zero] at hd
    exact lt_irrefl _ hd
  refine ⟨b i, hb i, ?_⟩
  funext k
  have he : triple (ref (a i) (b i)) (ref (a k) (b k)) (ref (a j) (b j)) = 0 :=
    h (.S i) (.S k) (.S j)
  rw [triple_rrr, ← hb', sub_self,zero_mul,sub_zero,abs_eq_zero] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ha.symm))).symm

theorem pair_distance (hv : Valid e) {q : ℝ}
    (h : (target e).Fits (place B C a (fun _ => q))) (i j : Letter) :
    |a i-a j| = |digit i - digit j| := by
  have he := h (.C anchor) (.S i) (.S j)
  simp only [place, Diagram.table, triple_CSS, h.height_C (target_area hv)] at he
  exact mul_right_cancel₀ (target_height hv).ne' he

theorem signs_fixed (hv : Valid e) (h : (target e).Fits (place B C a b))
    (hb : ∀ i, |b i| = 5) : b = fun _ => 5 := by
  obtain ⟨q,hq,rfl⟩ := common_sign h hb
  have he := h (.S 0) (.S 1) .I
  simp only [place, Diagram.table, central, triple_SSI, pair_distance hv h,
    target, digit_first, digit_second] at he
  norm_num at he
  have he' : q = 5 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 5)).mp hq with hq|hq
    · exact hq
    · rw [hq] at he
      norm_num at he
  rw [he']

theorem distances_slide (hd : ∀ i j, |a i - a j| = |digit i - digit j|) :
    ∃ r s : ℝ, |r| = 1 ∧ (fun i => r*a i + s*(5-1)) = digit := by
  let r := a 1 - a 0
  have hr : |r| = 1 := by
    unfold r
    rw [hd, digit_second, digit_first]
    norm_num
  have hs (i j : Letter) : (a i-a j)^2 = (digit i-digit j)^2 := by
    rw [← sq_abs, ← sq_abs (digit i-digit j), hd]
  refine ⟨r,(1-r*a 0)/4,hr,?_⟩
  funext i
  have h₀ := hs i 0
  have h₁ := hs i 1
  have h₂ := hs 1 0
  simp only [digit_first,digit_second] at h₀ h₁ h₂
  unfold r
  nlinarith

theorem calibrated (hv : Valid e)
    (hc : cubic coordinates (target e).table ∈ VolumeLocus 17 3) :
    ∃ Z, MixedData e Z := by
  obtain ⟨B,C,a,b,h,hb⟩ := Diagram.normalized coordinates (target_symm hv)
    (target_area hv) (target_height hv) hc
  have he := signs_fixed hv h hb
  subst b
  obtain ⟨r,s,hr,hs⟩ := distances_slide (pair_distance hv h)
  obtain ⟨B',C',hf⟩ := h.move r s hr
  rw [hs] at hf
  exact ⟨B',(target_data hv B').mp (hf.data (target_area hv))⟩

theorem valid_cubic_iff (hv : Valid e) :
    cubic coordinates (target e).table ∈ VolumeLocus 17 3 ↔
      ¬ MatrixMortality.Undecidability.CodeHalts e := by
  constructor
  · intro h
    exact (planar_criterion e).mp ⟨hv,calibrated hv h⟩
  · intro he
    exact Diagram.data_locus coordinates (by norm_num [target])
      ((target_data hv _).mpr (states_mixed he))

end HeineShephard.Arithmetic.Six
