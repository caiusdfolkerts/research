module

public import HeineShephard.Arithmetic.General.Polynomial
public import HeineShephard.Arithmetic.General.PrintedEquations

/-!
# Positive diagonal changes of variables on ordinary coefficient arrays

This lets us put back the exact scale in (6.3) in both copies of the state
bodies, while leaving all of the reference segments unchanged.
-/

@[expose] public section
noncomputable section
open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General.Printed

section Dilation

variable {n d : ℕ} {R : Type} [CommSemiring R]

def stretch (v : Fin n → R) (c : MultiIndex n d → R) (β : MultiIndex n d) : R :=
  c β * ∏ i, v i ^ (β.1 i : ℕ)

theorem evaluate_stretch (v : Fin n → ℝ) (c : Coefficients n d) (t : Fin n → ℝ) :
    evaluate (stretch v c) t = evaluate c (fun i => v i * t i) := by
  simp only [evaluate,stretch,mul_pow,Finset.prod_mul_distrib,mul_assoc]

theorem stretch_cast (v : Fin n → ℚ) (c : RationalArray n d) :
    realArray (stretch v c) = stretch (fun i => (v i : ℝ)) (realArray c) := by
  funext β
  simp only [realArray,stretch,Rat.cast_mul,Rat.cast_prod,Rat.cast_pow]

theorem stretch_primrec {X : Type} [Primcodable X] {v : X → Fin n → ℚ}
    {c : X → RationalArray n d} (hv : ∀ i, RationalPrimrec (fun x => v x i))
    (hc : ∀ β, RationalPrimrec (fun x => c x β)) (β : MultiIndex n d) :
    RationalPrimrec (fun x => stretch (v x) (c x) β) :=
  (hc β).mul (finite_prod fun i => (hv i).pow _)

theorem stretch_realizes {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i)
    {c : Coefficients n d} {K : Fin n → Body d} (h : Realizes K c) :
    Realizes (fun i => v i • K i) (stretch v c) := by
  intro t ht
  rw [evaluate_stretch,h _ (fun i => mul_nonneg (hv i) (ht i))]
  simp only [volumeFunction,weightedSum,smul_smul,mul_comm]

theorem stretch_iff {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (c : Coefficients n d) :
    stretch v c ∈ VolumeLocus n d ↔ c ∈ VolumeLocus n d := by
  constructor
  · rintro ⟨K,h⟩
    have hh := stretch_realizes (fun i => (inv_pos.mpr (hv i)).le) h
    have hs : stretch (fun i => (v i)⁻¹) (stretch v c) = c := by
      funext β
      simp only [stretch,mul_assoc,inv_pow,Finset.prod_inv_distrib]
      have hp : 0 < ∏ i, v i ^ (β.1 i : ℕ) :=
        Finset.prod_pos (fun i _ => pow_pos (hv i) _)
      rw [mul_inv_cancel₀ hp.ne',mul_one]
    rw [hs] at hh
    exact ⟨_,hh⟩
  · rintro ⟨K,h⟩
    exact ⟨_,stretch_realizes (fun i => (hv i).le) h⟩

theorem stretch_squarefree {v : Fin n → ℝ} {c : Coefficients n d} {i : Fin n}
    (h : SquarefreeAt i c) : SquarefreeAt i (stretch v c) := by
  intro β hβ
  apply h β
  intro hz
  exact hβ (by simp [stretch,hz])

theorem body_cubic {ι : Type} (u : Fin n ≃ ι) (K : ι → K3) :
    Realizes (K ∘ u) (cubic u (bodyTable K)) :=
  fun t ht => evaluate_bodyTable dim3 u K t ht

theorem stretch_cubic {ι : Type} (u : Fin n ≃ ι) (K : ι → K3)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    stretch (v ∘ u) (cubic u (bodyTable K)) =
      cubic u (bodyTable (fun i => v i • K i)) :=
  (stretch_realizes (fun i => hv (u i)) (body_cubic u K)).unique (body_cubic _ _)

end Dilation

variable {s m : ℕ} (e : Program s m)

/-- References retain unit scale, while both state copies use r/(1−ρ). -/
def variableScale : Variables s m → ℚ
  | .B _ | .C _ => factor e
  | .S _ | .I => 1

def z (i : Variables s m) : ℝ := variableScale e i

theorem z_pos (i : Variables s m) : 0 < z e i := by
  apply Rat.cast_pos.mpr
  cases i <;> first | exact factor_pos e | exact zero_lt_one

theorem variableScale_primrec (i : Variables s m) :
    RationalPrimrec (fun e : Program s m => variableScale e i) := by
  cases i <;> first | exact factor_primrec | exact const _

theorem substitute_scale (t : Variables s m → ℝ) :
    substitute e (fun i => z e i * t i) = (fun i => z e i * substitute e t i) := by
  funext i
  cases i <;> simp only [substitute,z,variableScale,Finset.mul_sum,mul_left_comm (factor e : ℝ)]

variable [Proper e]

def bodies : Variables s m → K3 := place (K e) (K e) digit (fun _ => q s)

theorem bodies_eq (h : StrictRow e) :
    bodies e = (fun i => z e i • placement e i) := by
  funext i
  cases i <;> simp [bodies,placement,place,K_eq e h,z,variableScale,Bplane,Cplane,mapBody_smul]

theorem body_polynomial (h : StrictRow e) :
    cubic coordinates (bodyTable (bodies e)) =
      stretch (z e ∘ coordinates) (cubic coordinates (bodyTable (placement e))) := by
  rw [bodies_eq e h,stretch_cubic _ _ _ (fun i => (z_pos e i).le)]

end HeineShephard.Arithmetic.General.Printed
