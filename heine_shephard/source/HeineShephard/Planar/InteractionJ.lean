module

public import HeineShephard.Planar.InteractionLaw
public import HeineShephard.Planar.DefinableSlice

/-! The unrestricted matrix-measure maximum J and the cubic cluster value. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter VolumePolynomials
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace HeineShephard.Interaction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PlanarInteraction
open HeineShephard.Planar

variable {e f z : ℝ}

theorem region_iff : Region e f z ↔ BodyRegion e f z := by
  constructor
  · rintro ⟨ρ,σ,hρ,hσ,h₁,h₂,h₃⟩
    obtain ⟨B,hB,rfl⟩ := unit_iff.mp hρ
    obtain ⟨C,hC,rfl⟩ := unit_iff.mp hσ
    obtain ⟨Q,hQ,_⟩ := interaction_law hB hC
    exact ⟨B,C,Q,hB,hC,hQ,(corners_energy hB).symm.trans h₁,
      (corners_energy hC).symm.trans h₂,(interaction_energy hB hC hQ).symm.trans h₃⟩
  · rintro ⟨B,C,Q,hB,hC,hQ,rfl,rfl,rfl⟩
    exact ⟨corners B,corners C, unit_iff.mpr ⟨B,hB,rfl⟩,unit_iff.mpr ⟨C,hC,rfl⟩,
      corners_energy hB,corners_energy hC,interaction_energy hB hC hQ⟩

theorem J_eq (e f : ℝ) : J e f = bodyJ e f := by simp only [J,bodyJ,region_iff]

theorem region_compact : IsCompact {x : ℝ × ℝ × ℝ | Region x.1 x.2.1 x.2.2} := by
  simpa only [region_iff] using body_region_compact

theorem Region.le (h : Region e f z) : z ≤ J e f :=
  (region_iff.mp h).le.trans_eq (J_eq _ _).symm

theorem J_attained (he : e ∈ Icc (0:ℝ) 2) (hf : f ∈ Icc (0:ℝ) 2) :
    Region e f (J e f) := by
  rw [J_eq,region_iff]
  exact bodyJ_attained he hf

theorem J_max (he : e ∈ Icc (0:ℝ) 2) (hf : f ∈ Icc (0:ℝ) 2) :
    IsGreatest {z | Region e f z} (J e f) :=
  ⟨J_attained he hf,fun _ hz => Region.le hz⟩

theorem J_range (he : e ∈ Icc (0:ℝ) 2) (hf : f ∈ Icc (0:ℝ) 2) : J e f ∈ Icc (0:ℝ) 2 :=
  (region_iff.mp (J_attained he hf)).range

theorem I_range {ρ : Slope} (h : Admissible 1 1 ρ) : I ρ ∈ Icc (0:ℝ) 2 := by
  obtain ⟨B,hB,rfl⟩ := unit_iff.mp h
  rw [corners_energy hB]
  exact energy_range hB

theorem exists_energy (he : e ∈ Icc (0:ℝ) 2) :
    ∃ ρ : Slope, Admissible 1 1 ρ ∧ I ρ = e := by
  obtain ⟨K,hK,hh⟩ := energy_exists he
  exact ⟨_,unit_iff.mpr ⟨K,hK,rfl⟩,(corners_energy hK).trans hh⟩

theorem J_cluster (k : ℕ) (he : e ∈ Ioo (0:ℝ) 2) (hf : f ∈ Ioo (0:ℝ) 2) :
    IsGreatest {z | Cluster k e f z} (J e f / 2) := by
  rw [J_eq]
  exact cluster_max k he hf

theorem J_definable {L : FirstOrder.Language} [L.Structure ℝ]
    {A : Set ℝ} [FieldDefs L A] {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d)
    (hv : A.Definable L (VolumeLocus n d)) :
    A.Definable L {x : Fin 3 → ℝ | x 0 ∈ Ioo (0:ℝ) 2 ∧ x 1 ∈ Ioo (0:ℝ) 2 ∧
      J (x 0) (x 1) = x 2} := by
  simpa only [J_eq] using bodyJ_definable hn hd hv

end HeineShephard.Interaction
