module

public import HeineShephard.Planar.SliceCluster
public import HeineShephard.Formal.Field
public import VolumePolynomials.ExtraVariables

/-! # Defining the upper cluster value from volume coefficients

All constants used to build the coefficient arrays are rational. Quantifier
steps are Mathlib definability operations in the original language.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open VolumePolynomials FirstOrder Set

namespace HeineShephard.Interaction

variable {L : Language} [L.Structure ℝ] {A : Set ℝ} [FieldDefs L A]
  {ι : Type} {R u b c e f z : (ι → ℝ) → ℝ} {n d k : ℕ}

namespace FO

omit [FieldDefs L A] in
theorem both {P Q : (ι → ℝ) → Prop}
    (hp : A.Definable L {x | P x}) (hq : A.Definable L {x | Q x}) :
    A.Definable L {x | P x ∧ Q x} := hp.inter hq

theorem two : A.DefinableFun L (fun _ : ι → ℝ => (2:ℝ)) := by
  simpa using DefinableFun.nat (ι := ι) (L := L) (A := A) 2

theorem abs_lt_def (he : A.DefinableFun L e) (hf : A.DefinableFun L f) :
    A.Definable L {x | |e x| < f x} := by
  simp only [abs_lt]
  exact both (hf.neg.lt he) (he.lt hf)

theorem Ioo_def (he : A.DefinableFun L e) (hf : A.DefinableFun L f)
    (hz : A.DefinableFun L z) :
    A.Definable L {x | z x ∈ Ioo (e x) (f x)} := both (he.lt hz) (hz.lt hf)

theorem finite_sum {κ : Type} {g : κ → (ι → ℝ) → ℝ}
    (s : Finset κ) (h : ∀ i, A.DefinableFun L (g i)) :
    A.DefinableFun L (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact DefinableFun.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem restrict_locus (hn : 3 ≤ n) (hv : A.Definable L (VolumeLocus n d)) :
    A.Definable L (VolumeLocus 3 d) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h : A.DefinableMap L (extraVariables (m := 3) (d := d) m) := by
    intro β
    simp_rw [← extraVariableCoordinate_eval]
    simp only [extraVariableCoordinate,MvPolynomial.eval_sum]
    apply finite_sum
    intro α
    by_cases h : Finsupp.mapDomain (Fin.castAdd m) (exponent α) = exponent β
    · simp only [h,ite_true,MvPolynomial.eval_X]
      exact DefinableFun.proj L
    · simp only [ite_eq_right h,map_zero]
      exact DefinableFun.zero
  exact (show (extraVariables (m := 3) (d := d) m) ⁻¹' VolumeLocus (3+m) d =
      VolumeLocus 3 d from Set.ext fun _ => extraVariables_mem_iff _)
    ▸ hv.preimage_map h

theorem correction (k : ℕ) :
    A.DefinableFun L (fun _ : ι → ℝ => HigherLift.correction k) :=
  (two.mul ((DefinableFun.nat k).add DefinableFun.one)).div ((DefinableFun.nat k).add two)

theorem coefficients_map (k : ℕ) (hR : A.DefinableFun L R) (hu : A.DefinableFun L u)
    (hb : A.DefinableFun L b) (hc : A.DefinableFun L c) :
    A.DefinableMap L (fun x => coefficients k (R x) (u x) (b x) (c x)) := by
  intro β
  simp_rw [coefficients_eq_terms]
  apply finite_sum
  intro j
  by_cases h : HigherLift.termExponent k j = exponent β
  · simp only [h,ite_true]
    fin_cases j
    · exact (correction k).mul hu
    · exact (correction k).mul hu
    · exact hb
    · exact hb
    · exact hc.mul hR
    · exact hc
    · exact hR.add DefinableFun.one
  · simp only [ite_eq_right h]
    exact DefinableFun.zero

theorem feasible_def (hv : A.Definable L (VolumeLocus 3 (3+k)))
    (hR : A.DefinableFun L R) (hu : A.DefinableFun L u)
    (hb : A.DefinableFun L b) (hc : A.DefinableFun L c) :
    A.Definable L {x | feasible k (R x) (u x) (b x) (c x)} :=
  both (DefinableFun.one.lt hR) (both (hR.le hu)
    (both (DefinableFun.zero.lt hb) (both (DefinableFun.zero.lt hc)
      (hv.preimage_map (coefficients_map k hR hu hb hc)))))

theorem cluster_def (hv : A.Definable L (VolumeLocus 3 (3+k))) :
    A.Definable L {x : Fin 3 → ℝ | Cluster k (x 0) (x 1) (x 2)} := by
  unfold Cluster
  apply Definable.forall_real
  apply Definable.forall_real
  apply Definable.imp (DefinableFun.zero.lt (DefinableFun.proj L))
  apply Definable.exists_real
  apply Definable.exists_real
  apply Definable.exists_real
  apply Definable.exists_real
  apply both ((DefinableFun.proj L).lt (DefinableFun.proj L))
  apply both (feasible_def hv (DefinableFun.proj L) (DefinableFun.proj L)
    (DefinableFun.proj L) (DefinableFun.proj L))
  apply both (abs_lt_def ((DefinableFun.proj L).sub
    (DefinableFun.one.sub ((DefinableFun.proj L).div two))) (DefinableFun.proj L))
  apply both (abs_lt_def ((DefinableFun.proj L).sub
    (DefinableFun.one.sub ((DefinableFun.proj L).div two))) (DefinableFun.proj L))
  exact abs_lt_def (((DefinableFun.proj L).sub (DefinableFun.proj L)).sub
    (DefinableFun.proj L)) (DefinableFun.proj L)

theorem cluster_args (hv : A.Definable L (VolumeLocus 3 (3+k)))
    (he : A.DefinableFun L e) (hf : A.DefinableFun L f) (hz : A.DefinableFun L z) :
    A.Definable L {x | Cluster k (e x) (f x) (z x)} := by
  have h : A.DefinableMap L (fun x => ![e x,f x,z x]) := by
    intro i
    fin_cases i
    · exact he
    · exact hf
    · exact hz
  exact (cluster_def hv).preimage_map h

end FO

open FO

theorem bodyJ_definable (hn : 3 ≤ n) (hd : 3 ≤ d) (hv : A.Definable L (VolumeLocus n d)) :
    A.Definable L {x : Fin 3 → ℝ | x 0 ∈ Ioo (0:ℝ) 2 ∧ x 1 ∈ Ioo (0:ℝ) 2 ∧
      bodyJ (x 0) (x 1) = x 2} := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  have hv' := restrict_locus hn hv
  have hiff (x : Fin 3 → ℝ) :
      (x 0 ∈ Ioo (0:ℝ) 2 ∧ x 1 ∈ Ioo (0:ℝ) 2 ∧ bodyJ (x 0) (x 1) = x 2) ↔
      (x 0 ∈ Ioo (0:ℝ) 2 ∧ x 1 ∈ Ioo (0:ℝ) 2 ∧ Cluster k (x 0) (x 1) (x 2/2) ∧
        ∀ z, Cluster k (x 0) (x 1) z → z ≤ x 2/2) :=
    and_congr_right fun he => and_congr_right fun hf => cluster_graph k he hf
  simp_rw [hiff]
  apply both (Ioo_def DefinableFun.zero two (DefinableFun.proj L))
  apply both (Ioo_def DefinableFun.zero two (DefinableFun.proj L))
  apply both (cluster_args hv' (DefinableFun.proj L) (DefinableFun.proj L)
    ((DefinableFun.proj L).div two))
  apply Definable.forall_real
  apply Definable.imp (cluster_args hv' (DefinableFun.proj L) (DefinableFun.proj L)
    (DefinableFun.proj L))
  exact (DefinableFun.proj L).le ((DefinableFun.proj L).div two)

end HeineShephard.Interaction
