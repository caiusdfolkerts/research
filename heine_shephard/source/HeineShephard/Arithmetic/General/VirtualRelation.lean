module

public import HeineShephard.Arithmetic.General.VirtualStates

/-! # The signed recurrence as a Minkowski identity in four positive sums -/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.BodySupport MixedVolume
open HeineShephard.Arithmetic.Six (pos neg pos_nonneg neg_nonneg pos_sub_neg)

namespace HeineShephard.Arithmetic.General.Virtual

variable {s m : ℕ} (e : Program s m)

theorem balanced (j : State m) (x y a : ℝ) (u v : Letter s → State m → ℝ) :
    x + combination e j neg a u + combination e j pos a v + neg (source e j) * a =
      y + combination e j pos a u + combination e j neg a v + pos (source e j) * a ↔
    x-y = combination e j Rat.cast a (fun b i => u b i - v b i) := by
  have diff (b : Letter s → State m → ℝ) :
      combination e j pos a b - combination e j neg a b = combination e j Rat.cast a b := by
    rw [combination,combination,combination,add_sub_add_comm]
    simp only [← Finset.sum_sub_distrib,← sub_mul,pos_sub_neg]
  have hs : combination e j Rat.cast a (fun b i => u b i - v b i) =
      combination e j Rat.cast a u - combination e j Rat.cast a v + (source e j : ℝ) * a := by
    simp only [combination,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [hs,← diff,← diff, ← pos_sub_neg (source e j)]
  constructor <;> intro h <;> linarith

variable [Proper e]

theorem balanced_states (j : State m) :
    (states e j).P + chunk e j (fun i => (states e i).P) neg +
      chunk e j (fun i => (states e i).N) pos + neg (source e j) • General.seed s =
    (states e j).N + chunk e j (fun i => (states e i).P) pos +
      chunk e j (fun i => (states e i).N) neg + pos (source e j) • General.seed s := by
  apply SeriesSupport.ext
  intro l
  simp only [SeriesSupport.support_add,chunk_support e j _ _ pos_nonneg,
    chunk_support e j _ _ neg_nonneg,SeriesSupport.support_smul _ _ (pos_nonneg _),
    SeriesSupport.support_smul _ _ (neg_nonneg _)]
  have hu : support (General.seed s) l = |l (dir ([] : Word s))|/2 := by
    simp [General.seed,support_bar]
  rw [hu,balanced,states_support,series_recurrence e j l]
  simp only [combination,states_support,add_div,Finset.sum_div,mul_div_assoc]

theorem polar_one (j : State m) (K : K2) :
    Arithmetic.polar (states e j).P K - Arithmetic.polar (states e j).N K =
      (source e j : ℝ) * Arithmetic.polar (General.seed s) K + ∑ a, ∑ i,
        (coeff e a j i : ℝ) * (Arithmetic.polar (General.image a (states e i).P) K -
          Arithmetic.polar (General.image a (states e i).N) K) := by
  have h := congrArg (fun L => Arithmetic.polar L K) (balanced_states e j)
  simp only [polar_add_left,chunk_polar e j _ _ pos_nonneg,chunk_polar e j _ _ neg_nonneg,
    polar_smul_left _ _ (pos_nonneg _),polar_smul_left _ _ (neg_nonneg _)] at h
  rw [balanced] at h
  exact h

def PolarTest (j : State m) (Z : State m → V) (U : V) : Prop :=
  polar (Z j) U = (source e j : ℝ) * polar (seed s) U +
    ∑ a, ∑ i, (coeff e a j i : ℝ) * polar (image a (Z i)) U

theorem states_test (j : State m) (U : V) : PolarTest e j (states e) U := by
  simp only [PolarTest,polar,seed,polar_zero_left,sub_zero,image]
  rw [polar_one,polar_one,add_sub_add_comm]
  simp only [← Finset.sum_sub_distrib,← mul_sub]

end HeineShephard.Arithmetic.General.Virtual
