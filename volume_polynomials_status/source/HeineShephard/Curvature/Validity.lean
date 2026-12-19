module

public import HeineShephard.Curvature.Probes
public import HeineShephard.Curvature.RationalSpectrum

/-!
# Correct rational tables

A single choice of rational orthogonal bases determines all masses,
multipliers, and probe coordinates, and therefore every finite system,
in every number of bodies. The semantic identities of Lemma 4.1 are
consequences of these arithmetic table specifications.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open Filter MvPolynomial
open scoped Topology

variable {d l : ℕ}

theorem traceFactor_ne_zero (hd : 2 ≤ d) (hl : l ≠ 1) : (traceFactor d l : ℝ) ≠ 0 := by
  have he : (traceFactor d l : ℝ) = (1 - l) * ((l : ℝ) + d - 1) := by
    unfold traceFactor
    push_cast
    ring
  rw [he]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hl.symm))
    (by linarith [Nat.cast_nonneg (α := ℝ) l])

namespace Tables

structure Valid (B : Tables d) : Prop where
  dimension : 2 ≤ d
  basis : ∀ l, RationalBasis d l (B.count l) (B.H l)
  masses : B.mass = massQ d
  multipliers : ∀ k l, B.multiplier k l = multiplierQ d k l (B.count l) (B.H l)
  probes : ∀ hd : 0 < d, B.probe = Curvature.probe ⟨0, hd⟩

theorem exists_valid (hd : 2 ≤ d) : ∃ B : Tables d, B.Valid := by
  choose H hH using exists_rationalBasis d
  refine ⟨⟨harmonicDim d, H, massQ d,
    (fun k l => multiplierQ d k l (harmonicDim d l) (H l)),
    Curvature.probe ⟨0, by omega⟩⟩, hd, hH, rfl, fun _ _ => rfl, fun _ => rfl⟩

variable {B : Tables d}

theorem Valid.pos (hB : B.Valid) : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) hB.dimension

theorem Valid.dense (hB : B.Valid) : B.DenseProbes := by
  intro u
  unfold Tables.point
  rw [hB.probes hB.pos]
  exact probe_dense _ u

theorem Valid.unit (hB : B.Valid) (j : ℕ) : WithLp.toLp 2 (B.point ℝ j) ∈ Sphere d := by
  unfold Tables.point
  rw [hB.probes hB.pos]
  exact probe_unit _ _

theorem Valid.mass (hB : B.Valid) (k : ℕ) : (B.mass k : ℝ) = Curvature.mass d k := by
  rw [hB.masses, massQ_eq]

theorem Valid.multiplier (hB : B.Valid) (k l : ℕ) :
    (B.multiplier k l : ℝ) = Curvature.multiplier d k l := by
  rw [hB.multipliers, (hB.basis l).multiplierQ_eq hB.pos]

theorem Valid.errorSq (hB : B.Valid) (k : ℕ) :
    (B.errorSq k : ℝ) = Curvature.errorSq d k := by
  unfold Tables.errorSq Curvature.errorSq
  push_cast
  rw [hB.mass, hB.mass]

theorem Valid.tendsto_errorSq (hB : B.Valid) :
    Tendsto (fun k => (B.errorSq k : ℝ)) atTop (𝓝 0) := by
  simp_rw [hB.errorSq]
  exact Curvature.tendsto_errorSq hB.pos

theorem Valid.tendsto_multiplier (hB : B.Valid) (l : ℕ) :
    Tendsto (fun k => (B.multiplier k l : ℝ)) atTop (𝓝 1) := by
  simp_rw [hB.multiplier]
  exact Curvature.tendsto_multiplier hB.dimension l

theorem Valid.harmonic (hB : B.Valid) (a : B.Mode) :
    B.basisPoly a ∈ harmonicSubmodule (Fin d) ℚ a.val.1 :=
  (hB.basis a.val.1).harmonic _ a.property.2

theorem Valid.gamma (hB : B.Valid) (a : B.Mode) : 0 < (B.gamma a : ℝ) :=
  energy_pos hB.pos (hB.harmonic a) ((hB.basis _).nonzero _ a.property.2)

theorem Valid.factor (hB : B.Valid) (a : B.Mode) : (traceFactor d a.val.1 : ℝ) ≠ 0 :=
  traceFactor_ne_zero hB.dimension a.property.1

theorem Valid.weight (hB : B.Valid) (k : ℕ) (a : B.Mode) :
    (B.weight k a : ℝ) = Curvature.multiplier d k a.val.1 /
      ((B.gamma a : ℝ) * (traceFactor d a.val.1 : ℝ)) := by
  rw [Tables.weight, Rat.cast_div, Rat.cast_mul, hB.multiplier]

theorem sum_active (B : Tables d) (k : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ B.active k, f a.val.1 a.val.2 =
      ∑ l ∈ Finset.range (k + 1), if l = 1 then 0 else ∑ b : Fin (B.count l), f l b := by
  let g : ℕ × ℕ → ℝ := fun a => f a.1 a.2
  have hd : Set.PairwiseDisjoint (↑(Finset.range (k+1)) : Set ℕ)
      (fun l => (Finset.range (B.count l)).image fun b => (l, b)) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    rintro _ hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hy
    exact hab (congrArg Prod.fst he.symm)
  rw [active, Finset.sum_subtype_eq_sum_filter g, Finset.sum_filter, Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ he => congrArg Prod.snd he)]
  by_cases hl : l = 1
  · simp [hl]
  · rw [ite_eq_right hl, Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i hi => by
      rw [ite_eq_left ⟨hl, Finset.mem_range.mp hi⟩]

end Tables
end HeineShephard.Curvature
