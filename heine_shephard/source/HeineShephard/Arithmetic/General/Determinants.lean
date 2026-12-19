module

public import HeineShephard.Arithmetic.General.BarExpansion

/-!
# Expansions in the absolute affine determinants on page 31

The positive state bodies have four kinds of measured quantities. Height
and width are one-word sums. Mixed area and cross-area use all ordered
pairs of finite words, with neither equal lengths nor distinct directions
required. Each of the four equalities is an absolutely convergent sum.
-/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.BodySupport MixedVolume

namespace HeineShephard.Arithmetic.General.Printed

variable {s m : ℕ}

private theorem pair_sum {ι : Type} {F : ι × ι → ℝ} {g : ι → ℝ} {t : ℝ}
    (hn : ∀ p, 0 ≤ F p) (h : ∀ u, HasSum (fun v => F (u,v)) (g u))
    (ht : HasSum g t) : HasSum F t := by
  have he : (fun u => ∑' v, F (u,v)) = g := funext fun u => (h u).tsum_eq
  have hs : Summable F := (summable_prod_of_nonneg hn).mpr
    ⟨fun u => (h u).summable,he.symm ▸ ht.summable⟩
  have hh : ∑' p, F p = t := by
    rw [hs.tsum_prod]
    exact (congrArg tsum he).trans ht.tsum_eq
  exact hh ▸ hs.hasSum

variable (e : Program s m) [Proper e]

theorem breadth_expansion (h : StrictRow e) (i : State m) (l : L2) :
    HasSum (fun w => |l (dir w)| * atom e i w) (breadth (K e i) l) := by
  apply ((segment_sum e h i l).add (segment_sum e h i (-l))).congr_fun
  intro w
  simp only [support_bar,_root_.neg_apply,abs_neg]
  ring

theorem height_sum (h : StrictRow e) (i : State m) :
    HasSum (atom e i) (ht (K e i)) := by
  simpa [dir,ht] using breadth_expansion e h i yAxis

theorem width_sum (h : StrictRow e) (a : Letter s) (i : State m) :
    HasSum (fun w => |-digit a + r s * slope w| * atom e i w) (W (K e i) a) := by
  apply (breadth_expansion e h i (normal a)).congr_fun
  intro w
  simp only [normal_apply,dir,mul_one,sub_eq_neg_add]

theorem polar_pair (h : StrictRow e) (i j : State m) (L : K2)
    (M : P2 →L[ℝ] P2) (hL : ∀ l : L2, breadth L l = breadth (K e j) (l.comp M)) :
    HasSum (fun p : Word s × Word s =>
      |detDir (dir p.1) (M (dir p.2))| * (atom e i p.1 * atom e j p.2))
      (polar (K e i) L) := by
  refine pair_sum (fun p => mul_nonneg (abs_nonneg _) (mul_nonneg
    (atom_nonneg e h i p.1) (atom_nonneg e h j p.2))) ?_ (polar_expansion e h i L)
  intro u
  rw [bar_polar,hL]
  apply ((breadth_expansion e h j ((detDir (dir u)).comp M)).mul_left
    (atom e i u)).congr_fun
  intro v
  rw [ContinuousLinearMap.comp_apply]
  ring

theorem mix_sum (h : StrictRow e) (i j : State m) :
    HasSum (fun p : Word s × Word s =>
      |slope p.1 - slope p.2| * (atom e i p.1 * atom e j p.2))
      (polar (K e i) (K e j)) := by
  apply (polar_pair e h i j (K e j) (ContinuousLinearMap.id ℝ P2)
    (fun _ => rfl)).congr_fun
  intro p
  simp [dir]

theorem cross_sum (h : StrictRow e) (i : State m) (a : Letter s) (j : State m) :
    HasSum (fun p : Word s × Word s =>
      |-digit a + q s * slope p.1 - slope p.2| * (atom e i p.1 * atom e j p.2))
      (polar (K e i) (image a (K e j))) := by
  apply (polar_pair e h i j (image a (K e j)) (branch a)
    (fun l => breadth_map _ _ l)).congr_fun
  intro p
  simp only [dir,detDir_apply,branch_apply]
  congr 2
  ring

end HeineShephard.Arithmetic.General.Printed
