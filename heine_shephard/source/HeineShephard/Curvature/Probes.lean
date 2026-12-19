module

public import HeineShephard.Curvature.Limits
public import HeineShephard.Curvature.Plane
public import HeineShephard.Curvature.DataEncoding

/-!
# Dense rational probes by stereographic projection

Probe 1 is the omitted pole. The remaining probes enumerate the rational
coordinates of its stereographic chart, with repetition allowed.
-/

@[expose] public section

noncomputable section

namespace HeineShephard.Curvature

open Metric Set

variable {d : ℕ} {K : Type} [Field K]

def otherSq (a : Fin d) (x : Fin d → K) : K :=
  ∑ i ∈ Finset.univ.erase a, x i ^ 2

def stereo (a : Fin d) (x : Fin d → K) (i : Fin d) : K :=
  if i = a then (otherSq a x - 1) / (otherSq a x + 1)
  else 2 * x i / (otherSq a x + 1)

theorem otherSq_nonneg (a : Fin d) (x : Fin d → ℝ) : 0 ≤ otherSq a x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[fun_prop]
theorem continuous_otherSq (a : Fin d) : Continuous (otherSq (K := ℝ) a) := by
  unfold otherSq
  fun_prop

@[fun_prop]
theorem continuous_stereo (a : Fin d) : Continuous (stereo (K := ℝ) a) := by
  have h (x : Fin d → ℝ) : otherSq a x + 1 ≠ 0 := (by linarith [otherSq_nonneg a x])
  apply continuous_pi
  intro i
  unfold stereo
  split <;> fun_prop

theorem stereo_cast (a : Fin d) (x : Fin d → ℚ) :
    (fun i => ((stereo a x i : ℚ) : ℝ)) = stereo a (fun i => (x i : ℝ)) := by
  ext i
  unfold stereo otherSq
  split <;> push_cast <;> rfl

theorem otherSq_unit (a : Fin d) (u : Sphere d) :
    otherSq a u.val.ofLp = 1 - u.val a ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq u.val
  rw [norm_eq_of_mem_sphere, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  exact eq_sub_of_add_eq' h.symm

theorem stereo_unit (a : Fin d) (x : Fin d → ℝ) :
    WithLp.toLp 2 (stereo a x) ∈ Sphere d := by
  have hden : 0 < otherSq a x + 1 := by linarith [otherSq_nonneg a x]
  have he : ∑ i ∈ Finset.univ.erase a, (stereo a x i) ^ 2 =
      2 ^ 2 * otherSq a x / (otherSq a x + 1) ^ 2 := by
    conv_rhs => lhs; rhs; rw [otherSq]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [stereo, ite_eq_right (Finset.mem_erase.mp hi).1, div_pow, mul_pow]
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), he, stereo, ite_eq_left rfl]
  field_simp
  ring

theorem stereo_inverse (a : Fin d) (u : Sphere d) (hu : u.val a ≠ 1) :
    stereo a (fun i => u.val i / (1 - u.val a)) = u.val.ofLp := by
  have h : 1 - u.val a ≠ 0 := sub_ne_zero.mpr hu.symm
  have ht : otherSq a (fun i => u.val i / (1 - u.val a)) =
      (1 + u.val a) / (1 - u.val a) := by
    rw [otherSq]
    simp_rw [div_pow, ← Finset.sum_div]
    rw [← otherSq, otherSq_unit]
    field_simp
    ring
  have hs : (1 + u.val a) / (1 - u.val a) + 1 = 2 / (1 - u.val a) := by
    field_simp
    ring
  ext i
  rw [stereo, ht, hs]
  split
  next he => subst i; field_simp; ring
  next => field_simp

def chart (d j : ℕ) (i : Fin d) : ℚ := (Data.enumerate (List ℚ) j).getD i 0

theorem chart_surjective (d : ℕ) : Function.Surjective (chart d) := by
  intro x
  obtain ⟨j, hj⟩ := Data.enumerate_surjective (List ℚ) (List.ofFn x)
  exact ⟨j, funext fun i => by simp [chart, hj, List.getD_eq_getElem?_getD, i.isLt]⟩

def probe (a : Fin d) : ℕ → Fin d → ℚ
  | 0 | 1 => fun i => if i = a then 1 else 0
  | j + 2 => stereo a (chart d j)

def probePoint (a : Fin d) (j : ℕ) : Fin d → ℝ := fun i => (probe a j i : ℝ)

theorem probe_pole (a : Fin d) : probePoint a 1 = (axis a).val.ofLp := by
  ext i
  simp [probePoint, probe, axis, PiLp.single_apply]
  split <;> simp

theorem probe_stereo (a : Fin d) (j : ℕ) :
    probePoint a (j + 2) =
      stereo a (fun i => ((chart d j) i : ℝ)) :=
  stereo_cast _ _

theorem probe_unit (a : Fin d) (j : ℕ) :
    WithLp.toLp 2 (probePoint a j) ∈ Sphere d := by
  match j with
  | 0 => change WithLp.toLp 2 (probePoint a 1) ∈ Sphere d
         rw [probe_pole]
         exact (axis a).property
  | 1 => rw [probe_pole]; exact (axis a).property
  | m + 2 => rw [probe_stereo]; exact stereo_unit _ _

theorem probe_dense (a : Fin d) (u : Sphere d) :
    u.val.ofLp ∈ closure (range (fun j : ℕ => probePoint a (j + 1))) := by
  by_cases hu : u.val a = 1
  · have he : u.val = (axis a).val := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      have h : ‖u.val - (axis a).val‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
          real_inner_comm, inner_axis, hu]
        norm_num
      exact sq_eq_zero_iff.mp h
    exact subset_closure ⟨0, by rw [he]; exact probe_pole a⟩
  rw [← stereo_inverse a u hu]
  let T : (Fin d → ℚ) → Fin d → ℝ := fun x i => (x i : ℝ)
  have hd : DenseRange T := DenseRange.piMap (X := fun _ : Fin d => ℚ)
    (Y := fun _ => ℝ) (f := fun _ => (fun q : ℚ => (q : ℝ))) (fun _ => Rat.denseRange_cast)
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_stereo a) ⟨_, hd _, rfl⟩)
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  obtain ⟨j, rfl⟩ := chart_surjective d x
  refine ⟨j + 1, ?_⟩
  dsimp only
  rw [probe_stereo]

end HeineShephard.Curvature
