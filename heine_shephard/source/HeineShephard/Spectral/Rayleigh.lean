module

public import HeineShephard.Spectral.Channel

/-! The bilinear forms, their Rayleigh quotient, and the first gap.
The lower bound on the mean separates the first mode from every
mean-zero fluctuation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace HeineShephard.Spectral

abbrev Form (L : ℝ) := Signal L →L[ℝ] Signal L →L[ℝ] ℝ

def Q (L : ℝ) (h : H) : Form L :=
  (innerSL ℝ).bilinearComp (synthesis L h) (synthesis L h)

def scalarProduct (L : ℝ) : Form L := innerSL ℝ

def formSub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E →L[ℝ] E →L[ℝ] ℝ) := a - b

def B (L : ℝ) (h : H) : Form L := formSub ((2:ℝ) • scalarProduct L) (Q L h)

def losses (L : ℝ) (h : H) : Set ℝ :=
  {r | ∃ f : Signal L, f ≠ 0 ∧ r = B L h f f / ‖f‖^2}

def firstLoss (L : ℝ) (h : H) := sInf (losses L h)

def peak (L : ℝ) (h : H) := 2 - firstLoss L h

def J (L : ℝ) (h : H) : Form L := formSub (B L h) (firstLoss L h • scalarProduct L)

variable {L : ℝ} {h k : H}

theorem Q_eq (h : H) (f g : Signal L) :
    Q L h f g = ⟪synthesis L h f, synthesis L h g⟫ := rfl

theorem Q_diag (h : H) (f : Signal L) : Q L h f f = sqNorm (conv f.val (profile h)) := by
  rw [Q_eq,real_inner_self_eq_norm_sq,synthesis_norm_sq]

theorem B_eq (h : H) (f g : Signal L) : B L h f g = 2 * ⟪f,g⟫ - Q L h f g := rfl

theorem B_diag (h : H) (f : Signal L) : B L h f f = loss h f.val := by
  rw [B_eq,Q_diag,real_inner_self_eq_norm_sq,loss,Band.norm_sq]

theorem B_symm (h : H) (f g : Signal L) : B L h f g = B L h g f := by
  rw [B_eq,B_eq,Q_eq,Q_eq,real_inner_comm f,real_inner_comm (synthesis L h f)]

theorem B_bound (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (f : Signal L) : gap L * ‖f‖^2 ≤ B L h f f := by
  rw [B_diag,← Band.norm_sq]
  exact f.window.gap_uniform s b hL hh

theorem B_mean (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (f : Signal L) :
    20 * gap L * (‖f‖^2 - (mean L f)^2/(L+2)) ≤ B L h f f := by
  rw [B_diag,← Band.norm_sq,mean_eq]
  exact f.window.gap_with_mean s b hL hh

theorem B_compare (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (hk : small k) (f : Signal L) : B L h f f ≤ 200 * B L k f f := by
  rw [B_diag,B_diag]
  exact f.window.weight_compare s b hL hh hk

theorem losses_bdd (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    gap L ∈ lowerBounds (losses L h) := by
  rintro _ ⟨f,hf,rfl⟩
  rw [le_div_iff₀ (by positivity)]
  exact B_bound s b hL hh f

theorem losses_test (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    ∃ r ∈ losses L h, r ≤ 8 * gap L := by
  let f := (test_window L).wrap
  have hf : ‖f‖^2 = L/2 := (test_window L).sq_wrap.trans (norm_test hL.pos)
  have hp : 0 < ‖f‖^2 := hf.symm ▸ half_pos hL.pos
  have hn : f ≠ 0 := fun he => by simp [he] at hp
  have he : B L h f f = loss h (test L) := by
    rw [B_diag,loss,loss,ae_sqNorm (test_window L).coe_wrap,
      conv_congr (test_window L).coe_wrap (Filter.EventuallyEq.refl _ _)]
  refine ⟨_,⟨f,hn,rfl⟩,?_⟩
  rw [div_le_iff₀ hp,he,hf,← norm_test hL.pos]
  exact sine_gap s b hL hh

theorem first_bounds (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    gap L ≤ firstLoss L h ∧ firstLoss L h ≤ 8 * gap L := by
  obtain ⟨r,hr,h⟩ := losses_test s b hL hh
  have hl := losses_bdd s b hL hh
  exact ⟨le_csInf ⟨r,hr⟩ hl,(csInf_le ⟨_,hl⟩ hr).trans h⟩

theorem peak_bounds (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    2 - 8 * gap L ≤ peak L h ∧ peak L h ≤ 2 - gap L := by
  obtain ⟨hl,hu⟩ := first_bounds s b hL hh
  exact ⟨sub_le_sub_left hu _,sub_le_sub_left hl _⟩

theorem peak_large (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h) :
    1 ≤ peak L h := by
  linarith [hL.gap_small,(peak_bounds s b hL hh).1]

theorem J_eq (h : H) (f g : Signal L) :
    J L h f g = B L h f g - firstLoss L h * ⟪f,g⟫ := rfl

theorem J_peak (h : H) (f g : Signal L) :
    J L h f g = peak L h * ⟪f,g⟫ - Q L h f g := by
  rw [J_eq,B_eq,peak]
  ring

theorem J_symm (h : H) (f g : Signal L) : J L h f g = J L h g f := by
  rw [J_eq,J_eq,B_symm,real_inner_comm f]

theorem J_nonneg (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (f : Signal L) : 0 ≤ J L h f f := by
  by_cases hf : f = 0
  · simp [hf]
  rw [J_eq,real_inner_self_eq_norm_sq,sub_nonneg,← le_div_iff₀ (by positivity)]
  exact csInf_le ⟨_,losses_bdd s b hL hh⟩ ⟨f,hf,rfl⟩

theorem peak_upper (s : SymbolLaws) (b : BaseTransform) (hL : long L) (hh : small h)
    (f : Signal L) : Q L h f f ≤ peak L h * ‖f‖^2 := by
  have hu := J_nonneg s b hL hh f
  rwa [J_peak,real_inner_self_eq_norm_sq,sub_nonneg] at hu

end HeineShephard.Spectral
