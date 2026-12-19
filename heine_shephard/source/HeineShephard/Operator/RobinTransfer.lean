module

public import HeineShephard.Operator.RobinModes

/-!
# Equivalence of Robin modes and compressed eigenfunctions

To reverse the differential equation, subtract the proposed multiple
of the eigenfunction from its Green response. The difference solves the
homogeneous equation with positive coefficient and therefore vanishes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HeineShephard.Spectral.Robin

def symbolValue (s k : ℝ) := k^2/(1+s^2*k^2)

def mode (r s k : ℝ) := truncate (-r) r (wave r s k)

variable {r s k t : ℝ} {u v f : ℝ → ℝ}

theorem Problem.green (hp : Problem r s (-k^2) u v) (hs : 0 < s) (hu : Continuous u)
    {x : ℝ} (hx : x ∈ Icc (-r) r) :
    response r s u x = (1-s^2*symbolValue s k) * u x := by
  let c := (1+s^2*k^2)⁻¹
  have hc : 1-s^2*symbolValue s k = c := by
    dsimp only [symbolValue,c]
    field_simp
    ring
  let F := fun y => response r s u y - c * u y
  let G := fun y => rate r s u y - c * v y
  have h : Problem r s (1/s^2) F G := by
    constructor
    · exact fun y hy =>
        (green_equation_continuous hs hu r y).1.sub ((hp.first y hy).const_mul c)
    · intro y hy
      have hd := (green_equation_continuous hs hu r y).2.sub ((hp.second y hy).const_mul c)
      convert hd using 1
      dsimp only [F,c]
      field_simp
      ring
    · unfold G F
      rw [mul_sub,left_condition hs,mul_left_comm s c,hp.left]
    · unfold G F
      rw [mul_sub,right_condition hs,mul_left_comm s c,hp.right]
      ring
  rw [hc]
  by_contra hn
  exact (h.negative hs ⟨x,hx,sub_ne_zero.mpr hn⟩).not_ge (by positivity)

theorem truncate_nonzero (hr : 0 < r) (hu : Continuous u) (hn : u (-r) ≠ 0) :
    0 < sqNorm (truncate (-r) r u) := by
  have hw := truncate_window hu (-r) r
  by_contra! hn'
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg (truncate (-r) r u x))
    hw.mem.integrable_sq).mp (le_antisymm hn' (sqNorm_nonneg _))
  have ha : u =ᵐ[volume.restrict (Icc (-r) r)] (fun _ => 0) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [he] with x hx hm
    change truncate (-r) r u x ^ 2 = 0 at hx
    rw [truncate,indicator_of_mem hm] at hx
    exact sq_eq_zero_iff.mp hx
  have he' := Measure.eqOn_Icc_of_ae_eq volume (show -r ≠ r by linarith) ha
    hu.continuousOn continuousOn_const
  exact hn (he' (show -r ∈ Icc (-r) r from ⟨le_rfl,by linarith⟩))

theorem Problem.eigen (hp : Problem r s (-k^2) u v) (hs : 0 < s) (hr : 0 < r)
    (hu : Continuous u) (hn : u (-r) ≠ 0) :
    Eigen r s (symbolValue s k) (truncate (-r) r u) := by
  have hw := truncate_window hu (-r) r
  refine ⟨hw,truncate_nonzero hr hu hn,(equation_iff hs hw).mpr ?_⟩
  have h (x : ℝ) (hx : x ∈ Icc (-r) r) : truncate (-r) r u x = u x := indicator_of_mem hx _
  refine Eventually.of_forall fun x hx => ?_
  rw [response_congr (Eventually.of_forall h) s hx,hp.green hs hu hx,h x hx]

theorem mode_eigen (hs : 0 < s) (hr : 0 < r) (hk : 0 < k)
    (h : sin (2 * angle r s k) = 0) : Eigen r s (symbolValue s k) (mode r s k) :=
  (wave_problem h).eigen hs hr
    (continuous_iff_continuousAt.mpr fun x => (wave_derivatives r s k x).1.continuousAt) (wave_positive r hs hk).ne'

theorem Eigen.is_mode (he : Eigen r s t f) (hs : 0 < s) :
    ∃ k : ℝ, 0 < k ∧ sin (2 * angle r s k) = 0 ∧ t = symbolValue s k ∧
      ∃ c : ℝ, c ≠ 0 ∧ f =ᵐ[volume] c • mode r s k := by
  have ht := he.bounds hs
  have hq : 0 < 1-s^2*t := by
    have h := (lt_div_iff₀ (by positivity : 0 < s^2)).mp ht.2
    linarith
  let k := Real.sqrt (t / (1-s^2*t))
  have hk : 0 < k := sqrt_pos.mpr (div_pos ht.1 hq)
  have hsq : k^2 = t/(1-s^2*t) := sq_sqrt (div_pos ht.1 hq).le
  obtain ⟨u,v,hp,ha,hn⟩ := he.regularity hs
  rw [show -t/(1-s^2*t) = -k^2 by rw [hsq,neg_div]] at hp
  obtain ⟨h,c,hc,hc'⟩ := hp.characterization hs hk hn
  refine ⟨k,hk,h,?_,c,hc,?_⟩
  · rw [symbolValue,eq_div_iff (by positivity)]
    linarith [(eq_div_iff hq.ne').mp hsq]
  filter_upwards [ha,he.window.supp] with x hx h₀
  by_cases hm : x ∈ Icc (-r) r
  · rw [← hx hm,hc' x hm,Pi.smul_apply,smul_eq_mul,mode,truncate,indicator_of_mem hm]
  simp [h₀ hm,mode,truncate,hm]

end HeineShephard.Spectral.Robin
