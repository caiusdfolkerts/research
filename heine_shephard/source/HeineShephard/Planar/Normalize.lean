module

public import HeineShephard.Planar.Code
public import Mathlib.Tactic.LinearCombination

/-! # Uniform boundedness after width normalization

Normalize the total horizontal width to one. On each track subtract its
average slope before the vertical rescaling. The two shifts have opposite
signs because of closure. The triangle inequality bounds the new vertical
components directly by the sum of pairwise slope distances. In particular
compactification does not need any lower bound for the individual areas.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace HeineShephard.Planar

variable {n k s t : ℕ} {m : Vec n} {B : Mat n}

def mass (B : Mat n) : ℝ := ∑ i, ∑ j, B i j

namespace Track

variable (T : Track m k)

theorem distanceSum_nonneg (i j : Fin n) : 0 ≤ T.distanceSum i j :=
  sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (T.nonneg u _) (T.nonneg v _)) (abs_nonneg _)

theorem a_le (u : Fin (k+1)) (i : Fin n) : T.a u i ≤ m i := by
  rw [← T.total i]
  exact single_le_sum (fun v _ => T.nonneg v i) (mem_univ _)

include T in
theorem m_nonneg (i : Fin n) : 0 ≤ m i := (T.nonneg 0 i).trans (T.a_le 0 i)

include T in
theorem m_le_sum (i : Fin n) : m i ≤ ∑ j, m j :=
  single_le_sum (fun j _ => T.m_nonneg j) (mem_univ _)

def moment : ℝ := ∑ j, T.rise j

def totalDistance : ℝ := ∑ i, ∑ j, T.distanceSum i j

theorem totalDistance_nonneg : 0 ≤ T.totalDistance :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => T.distanceSum_nonneg i j

theorem deviation_bound (u : Fin (k+1)) (i : Fin n) :
    |T.a u i * ((∑ j, m j) * T.r u - T.moment)| ≤ T.totalDistance := by
  have heq : T.a u i * ((∑ j, m j) * T.r u - T.moment) =
      ∑ j, ∑ v, T.a u i * T.a v j * (T.r u - T.r v) := by
    unfold moment
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← T.total j, rise, sum_mul, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  rw [heq]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (single_le_sum (s := univ) (f := fun i => ∑ j, T.distanceSum i j)
    (fun i _ => sum_nonneg fun j _ => T.distanceSum_nonneg i j) (mem_univ i))
  apply sum_le_sum
  intro j _
  apply (abs_sum_le_sum_abs _ _).trans
  unfold distanceSum
  simp only [abs_mul, abs_of_nonneg (T.nonneg _ _)]
  exact single_le_sum (f := fun a => ∑ b, T.a a i * T.a b j * |T.r a - T.r b|)
    (fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (T.nonneg a i) (T.nonneg b j)) (abs_nonneg _)) (mem_univ u)

variable (hM : 0 < ∑ j, m j)

def normalized (hM : 0 < ∑ j, m j) : Track (fun i => m i / ∑ j, m j) k where
  a := fun u i => T.a u i / ∑ j, m j
  r := fun u => (∑ j, m j) * ((∑ j, m j) * T.r u - T.moment)
  nonneg := fun u i => div_nonneg (T.nonneg u i) hM.le
  total := by
    intro i
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, T.total]
  mono := fun _ _ h => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (T.mono h) hM.le) _) hM.le

theorem normalized_product (u : Fin (k+1)) (i : Fin n) :
    (T.normalized hM).a u i * (T.normalized hM).r u =
      T.a u i * ((∑ j, m j) * T.r u - T.moment) := by
  change T.a u i / (∑ j, m j) * ((∑ j, m j) * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']

theorem normalized_rise (i : Fin n) :
    (T.normalized hM).rise i = (∑ j, m j) * T.rise i - m i * T.moment := by
  unfold rise
  simp_rw [T.normalized_product]
  rw [← T.total i, mul_sum, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  ring

theorem normalized_dist (i j : Fin n) :
    (T.normalized hM).distanceSum i j = T.distanceSum i j := by
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have hr : (T.normalized hM).r u - (T.normalized hM).r v =
      (∑ j, m j) ^ 2 * (T.r u - T.r v) := by
    unfold normalized
    dsimp
    ring
  rw [hr, abs_mul, abs_of_nonneg (sq_nonneg _)]
  simp only [normalized]
  field_simp

theorem normalized_a_le (u : Fin (k+1)) (i : Fin n) : (T.normalized hM).a u i ≤ 1 :=
  (div_le_one hM).mpr ((T.a_le u i).trans (T.m_le_sum i))

end Track

theorem Boundary.total (P : Boundary B s t) :
    P.lo.totalDistance + P.hi.totalDistance = 4 * mass B := by
  simp only [Track.totalDistance, mass, mul_sum, P.dist, sum_add_distrib]

theorem Boundary.moment_closed (P : Boundary B s t) :
    P.lo.moment + P.hi.moment = 0 := by
  rw [Track.moment, Track.moment, ← sum_add_distrib]
  exact sum_eq_zero fun i _ => P.closed i

theorem Boundary.total_width_pos (P : Boundary B s t) (hne : B ≠ 0) : 0 < ∑ i, P.m i := by
  by_contra! h
  have hm (i : Fin n) := le_antisymm ((P.lo.m_le_sum i).trans h) (P.lo.m_nonneg i)
  have hz {l : ℕ} (T : Track P.m l) (u : Fin (l+1)) (i : Fin n) : T.a u i = 0 :=
    le_antisymm ((T.a_le u i).trans (hm i).le) (T.nonneg u i)
  apply hne
  ext i j
  simpa [Track.distanceSum, hz] using P.dist i j

def Boundary.normalize (P : Boundary B s t) (h : 0 < ∑ i, P.m i) : Boundary B s t where
  m := fun i => P.m i / ∑ j, P.m j
  lo := P.lo.normalized h
  hi := P.hi.normalized h
  closed := by
    intro i
    rw [Track.normalized_rise, Track.normalized_rise]
    linear_combination (∑ j, P.m j) * P.closed i - P.m i * P.moment_closed
  dist := by
    intro i j
    rw [Track.normalized_dist, Track.normalized_dist]
    exact P.dist i j

theorem Boundary.bounded_edges (P : Boundary B s t) (hne : B ≠ 0) :
    ∃ e : Code n (Slots s t), Balanced e ∧ edgeMatrix e = B ∧
      ∀ i u, |(e i u).1| ≤ 1 ∧ |(e i u).2| ≤ 4 * mass B := by
  let h := P.total_width_pos hne
  let Q := P.normalize h
  refine ⟨edgeFamily Q.lo Q.hi, Q.balanced, Q.edgeMatrix_eq, ?_⟩
  intro i u
  rcases u with u | u
  · change |1 * (P.lo.normalized h).a u i| ≤ 1 ∧
      |(P.lo.normalized h).a u i * (P.lo.normalized h).r u| ≤ _
    rw [one_mul, abs_of_nonneg ((P.lo.normalized h).nonneg u i), Track.normalized_product,
      ← P.total]
    exact ⟨P.lo.normalized_a_le h u i, (P.lo.deviation_bound u i).trans
      (le_add_of_nonneg_right P.hi.totalDistance_nonneg)⟩
  · change |-1 * (P.hi.normalized h).a u i| ≤ 1 ∧
      |(P.hi.normalized h).a u i * (P.hi.normalized h).r u| ≤ _
    rw [neg_one_mul, abs_neg, abs_of_nonneg ((P.hi.normalized h).nonneg u i),
      Track.normalized_product, ← P.total]
    exact ⟨P.hi.normalized_a_le h u i, (P.hi.deviation_bound u i).trans
      (le_add_of_nonneg_left P.lo.totalDistance_nonneg)⟩

end HeineShephard.Planar
