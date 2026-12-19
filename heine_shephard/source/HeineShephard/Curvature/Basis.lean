module

public import HeineShephard.Curvature.SphereMean
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Rational orthogonal spherical harmonics

The rational Gram form is computed with (4.4). Its orthogonalization
takes place over ℚ. The dimension formula for harmonic homogeneous
polynomials, used over both ℚ and ℝ, lets us test completeness arithmetically.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open MvPolynomial MeasureTheory Metric Module
open scoped RealInnerProductSpace

variable {d l N : ℕ}

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℚ
abbrev castPoly {d : ℕ} := MvPolynomial.map (σ := Fin d) (algebraMap ℚ ℝ)

def harmonicDim (d l : ℕ) : ℕ :=
  if l ≤ 1 then d.multichoose l else d.multichoose l - d.multichoose (l - 2)

@[simp]
theorem harmonicDim_zero (d : ℕ) : harmonicDim d 0 = 1 := by simp [harmonicDim]

theorem harmonicDim_eq (K : Type) [Field K] [CharZero K] (d l : ℕ) :
    harmonicDim d l = finrank K (harmonicSubmodule (Fin d) K l) := by
  unfold harmonicDim
  split
  next hl => rw [finrank_harmonicSubmodule_of_le_one hl, Fintype.card_fin]
  next hl =>
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    rw [finrank_harmonicSubmodule_add_two, Fintype.card_fin, Nat.add_sub_cancel]

theorem harmonicDim_pos (hd : 2 ≤ d) (l : ℕ) : 0 < harmonicDim d l := by
  have hp (n k : ℕ) (hn : 1 ≤ n) : 0 < n.multichoose k := by
    rw [Nat.multichoose_eq]
    exact Nat.choose_pos (by omega)
  have hm (k : ℕ) : d.multichoose k < d.multichoose (k + 1) := by
    obtain ⟨m, he⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [he, Nat.multichoose_succ_succ]
    have := hp m (k + 1) (by omega)
    omega
  unfold harmonicDim
  split
  · exact hp _ _ (by omega)
  · exact Nat.sub_pos_of_lt (strictMono_nat_of_lt_succ hm (by omega))

theorem castPoly_injective : Function.Injective (castPoly (d := d)) :=
  MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective

theorem cast_harmonic {p : Poly d} (hp : p ∈ harmonicSubmodule (Fin d) ℚ l) :
    castPoly p ∈ harmonicSubmodule (Fin d) ℝ l := by
  rw [mem_harmonicSubmodule_iff] at hp ⊢
  refine ⟨fun a ha => hp.1 (d := a) (fun he => ha (by rw [castPoly, coeff_map, he, map_zero])), ?_⟩
  have he := congrArg castPoly hp.2
  simpa only [castPoly, laplacian_apply, map_sum, pderiv_map, map_zero] using he

def meanLinear (d : ℕ) : Poly d →ₗ[ℚ] ℚ :=
  let l : (Fin d →₀ ℕ) → ℚ →ₗ[ℚ] ℚ := fun a => LinearMap.mulRight ℚ (sphereMonomial a)
  { toFun := fun p => Finsupp.lsum ℚ l p.coeff
    map_add' := by
      intro p q
      rw [show (p + q).coeff = p.coeff + q.coeff by ext; simp, map_add]
    map_smul' := by
      intro r p
      rw [show (r • p).coeff = r • p.coeff by ext; simp, map_smul]
      rfl }

theorem meanLinear_apply (p : Poly d) : meanLinear d p = sphereMean p := by
  rfl

private def gram (d l : ℕ) : LinearMap.BilinForm ℚ (harmonicSubmodule (Fin d) ℚ l) :=
  LinearMap.mk₂ ℚ (fun p q => meanLinear d (p.val * q.val))
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)

private theorem gram_apply (p q : harmonicSubmodule (Fin d) ℚ l) :
    gram d l p q = sphereMean (p.val * q.val) :=
  meanLinear_apply _

structure RationalBasis (d l N : ℕ) (F : ℕ → Poly d) : Prop where
  cardinal : N = harmonicDim d l
  constant : l = 0 → F 0 = 1
  harmonic : ∀ b, b < N → F b ∈ harmonicSubmodule (Fin d) ℚ l
  nonzero : ∀ b, b < N → F b ≠ 0
  orthogonal : ∀ b c, b < N → c < N → b ≠ c → sphereMean (F b * F c) = 0

theorem exists_rationalBasis (d l : ℕ) :
    ∃ F : ℕ → Poly d, RationalBasis d l (harmonicDim d l) F := by
  by_cases h : l = 0
  · subst l
    rw [harmonicDim_zero]
    refine ⟨fun _ => 1, by simp, fun _ => rfl, ?_, fun _ _ => one_ne_zero, ?_⟩
    · intro _ _
      rw [harmonicSubmodule_eq_of_le_one (by decide : 0 ≤ 1)]
      exact isHomogeneous_one _ _
    · intro b c hb hc hbc
      omega
  have hsymm : LinearMap.IsSymm (gram d l) := by
    constructor
    intro p q
    rw [gram_apply, gram_apply, mul_comm, RingHom.id_apply]
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  rw [harmonicDim_eq ℚ]
  let F := fun b : ℕ => if hb : b < finrank ℚ (harmonicSubmodule (Fin d) ℚ l)
    then (e ⟨b, hb⟩).val else 0
  refine ⟨F, (harmonicDim_eq ℚ d l).symm, fun hl => (h hl).elim, ?_, ?_, ?_⟩
  · intro b hb
    simp only [F, dite_eq_left hb]
    exact (e _).property
  · intro b hb
    simp only [F, dite_eq_left hb]
    exact fun he => e.ne_zero ⟨b, hb⟩ (Subtype.ext he)
  · intro b c hb hc hbc
    simp only [F, dite_eq_left hb, dite_eq_left hc, ← gram_apply]
    exact he (fun h => hbc (congrArg Fin.val h))

end HeineShephard.Curvature
