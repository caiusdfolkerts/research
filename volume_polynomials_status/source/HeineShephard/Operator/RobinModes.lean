module

public import HeineShephard.Operator.RobinSign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Explicit modes and the Robin phase condition

The phase at the left endpoint is arctan(sκ). The right endpoint
equation is equivalent to sin(2(rκ+arctan(sκ))) = 0. A conserved
quadratic energy proves uniqueness up to an overall scalar.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HeineShephard.Spectral.Robin

def angle (r s k : ℝ) := r*k + arctan (s*k)

def wave (r s k x : ℝ) := sin (k*(x+r) + arctan (s*k))

def velocity (r s k x : ℝ) := k * cos (k*(x+r) + arctan (s*k))

variable {r s k : ℝ} {u v : ℝ → ℝ}

theorem wave_derivatives (r s k x : ℝ) :
    HasDerivAt (wave r s k) (velocity r s k x) x ∧
      HasDerivAt (velocity r s k) (-k^2 * wave r s k x) x := by
  have h : HasDerivAt (fun y => k*(y+r)+arctan (s*k)) k x := by
    simpa using (((hasDerivAt_id' x).add_const r).const_mul k).add_const (arctan (s*k))
  constructor
  · convert h.sin using 1 <;> try rfl
    rw [velocity,mul_comm]
  · convert h.cos.const_mul k using 1 <;> try rfl
    rw [wave]
    ring

theorem wave_left (r s k : ℝ) : s * velocity r s k (-r) = wave r s k (-r) := by
  simp only [wave,velocity,neg_add_cancel,mul_zero,zero_add,sin_arctan,cos_arctan]
  ring

theorem wave_positive (r : ℝ) (hs : 0 < s) (hk : 0 < k) : 0 < wave r s k (-r) := by
  simpa only [wave,neg_add_cancel,mul_zero,zero_add] using sin_arctan_pos.mpr (mul_pos hs hk)

theorem wave_right_iff (r s k : ℝ) :
    s * velocity r s k r = -wave r s k r ↔ sin (2 * angle r s k) = 0 := by
  let p := k*(r+r)+arctan (s*k)
  have he : 2 * angle r s k = p + arctan (s*k) := by unfold angle p; ring
  have ht : sin (arctan (s*k)) = s*k*cos (arctan (s*k)) := by rw [sin_arctan,cos_arctan]; ring
  rw [he,sin_add,ht,show sin p * cos (arctan (s*k)) + cos p * (s*k*cos (arctan (s*k))) =
    (s * velocity r s k r + wave r s k r)*cos (arctan (s*k)) by unfold velocity wave p; ring,
    mul_eq_zero,or_iff_left (cos_arctan_pos _).ne',eq_neg_iff_add_eq_zero]

theorem wave_problem (h : sin (2 * angle r s k) = 0) :
    Problem r s (-k^2) (wave r s k) (velocity r s k) :=
  ⟨fun x _ => (wave_derivatives r s k x).1,fun x _ => (wave_derivatives r s k x).2,
    wave_left r s k,(wave_right_iff r s k).mpr h⟩

theorem Problem.multiple (hp : Problem r s (-k^2) u v) (hs : 0 < s) (hk : 0 < k) :
    ∃ c : ℝ, ∀ x ∈ Icc (-r) r, u x = c * wave r s k x ∧ v x = c * velocity r s k x := by
  let c := u (-r) / wave r s k (-r)
  let F := fun x => u x - c * wave r s k x
  let G := fun x => v x - c * velocity r s k x
  have hf : F (-r) = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (wave_positive r hs hk).ne').symm
  have hg : G (-r) = 0 := by
    have h : s * G (-r) = F (-r) := by
      unfold G F
      rw [mul_sub,hp.left,mul_left_comm s c,wave_left]
    exact (mul_eq_zero.mp (h.trans hf)).resolve_left hs.ne'
  have hd (x : ℝ) (hx : x ∈ Icc (-r) r) :
      HasDerivAt F (G x) x ∧ HasDerivAt G (-k^2 * F x) x := by
    obtain ⟨hu,hv⟩ := wave_derivatives r s k x
    refine ⟨(hp.first x hx).sub (hu.const_mul c),?_⟩
    convert (hp.second x hx).sub (hv.const_mul c) using 1
    dsimp only [F]
    ring
  have hE : ∀ x ∈ Icc (-r) r, HasDerivAt (fun y => k^2 * (F y)^2 + (G y)^2) 0 x := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := hd x hx
    convert ((h₁.pow 2).const_mul (k^2)).add (h₂.pow 2) using 1
    norm_num
    ring
  refine ⟨c,fun x hx => ?_⟩
  have h := constant_of_zero hE hx
  simp only [hf,hg,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h
  have hf' : k^2 * F x ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (G x)]) (by positivity)
  have hg' : G x ^ 2 = 0 := by linarith
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hf').resolve_left (by positivity))),
    sub_eq_zero.mp (sq_eq_zero_iff.mp hg')⟩

theorem Problem.characterization (hp : Problem r s (-k^2) u v) (hs : 0 < s) (hk : 0 < k)
    (hn : ∃ x ∈ Ioo (-r) r, u x ≠ 0) :
    sin (2 * angle r s k) = 0 ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Icc (-r) r, u x = c * wave r s k x := by
  obtain ⟨c,hc⟩ := hp.multiple hs hk
  obtain ⟨x,hx,hx'⟩ := hn
  have h₀ : c ≠ 0 := by
    intro he
    apply hx'
    rw [(hc x (Ioo_subset_Icc_self hx)).1,he,zero_mul]
  refine ⟨(wave_right_iff r s k).mp ?_,c,h₀,fun y hy => (hc y hy).1⟩
  have h := hp.right
  obtain ⟨hu,hv⟩ := hc r ⟨hx.1.le.trans hx.2.le,le_rfl⟩
  rw [hu,hv,mul_left_comm s c,← mul_neg] at h
  exact mul_left_cancel₀ h₀ h

end HeineShephard.Spectral.Robin
