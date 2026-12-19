module

public import HeineShephard.Arithmetic.EdgePair
public import VolumePolynomials.CornerAreaIdentity

/-! Exact finite-slope integral formulas for pairs of polygons. -/

@[expose] public section
noncomputable section
open Finset VolumePolynomials VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner

namespace HeineShephard.Arithmetic.Shear

variable {ι : Type} [Fintype ι]

def moment (w t : ι → ℝ) := ∑ i, w i * |t i|

theorem Law.sum_overlap {w q : ι → ℝ} (hw : Law w) (hq : Law q) (t s : ι → ℝ) :
    (∑ i, ∑ j, w i * q j * (|t i| + |s j| - |t i - s j|)) =
      moment w t + moment q s - ∑ i, ∑ j, w i * q j * |t i - s j| := by
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  congr 2
  · unfold moment
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,← mul_sum,hq.2,mul_one]
  · unfold moment
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul,← sum_mul,hw.2,one_mul]

variable {e f : ι → P2} {t s : ι → ℝ} {K L : K2}

theorem edge_laws (h : Represents K e) (hh : height K = 1) :
    Law (up ∘ e) ∧ Law (dn ∘ e) :=
  ⟨⟨fun _ => le_max_right _ _,h.signed_variation.2.1.trans hh⟩,
    ⟨fun _ => le_max_right _ _,h.signed_variation.2.2.2.trans hh⟩⟩

theorem edge_width (h : Represents K e) (he : ∀ i, Aligned (e i) (t i)) :
    2 * width K = (∑ i, flat (e i)) + moment (up ∘ e) t + moment (dn ∘ e) t := by
  rw [← h.total_variation.1]
  simp only [fun i => (he i).width,sum_add_distrib,moment,Function.comp_apply]

theorem edge_polar (h : Represents K e) (k : Represents L f)
    (hh : height K = 1) (hk : height L = 1)
    (he : ∀ i, Aligned (e i) (t i)) (hf : ∀ i, Aligned (f i) (s i))
    (hp : up ∘ f = up ∘ e) (hq : dn ∘ f = dn ∘ e) :
    2 * polar K L = (∑ i, flat (e i)) + (∑ i, flat (f i)) +
      spacing (up ∘ e) t s + spacing (dn ∘ e) t s := by
  have hw := edge_width h he
  have hv := edge_width k hf
  rw [hp,hq] at hv
  obtain ⟨hu,hd⟩ := edge_laws h hh
  have hc : 2 * cornerPairing e f =
      (moment (up ∘ e) t + moment (up ∘ e) s - spacing (up ∘ e) t s) +
      (moment (dn ∘ e) t + moment (dn ∘ e) s - spacing (dn ∘ e) t s) := by
    unfold spacing cornerPairing
    rw [← hu.sum_overlap hu,← hd.sum_overlap hd]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [pair_split (he i) (hf j), add_mul]
    simp only [Function.comp_apply,show up (f j) = up (e j) from congrFun hp j,
      show dn (f j) = dn (e j) from congrFun hq j]
  rw [polar,h.mixedArea_identity k,hh,hk]
  linarith

theorem represents_shear (h : Represents K e) :
    Represents (shear K) (R ∘ e) := by
  intro A
  let U := tilt (-1) 1
  have hinv : mapBody R (mapBody U A) = A := by
    rw [mapBody_comp]
    simp only [U,R,tilt_comp,mul_one,neg_add_cancel,tilt_id]
    exact ConvexBody.ext (by simp)
  have hp := polar_tilt (mapBody U A) K 1 1
  change polar (mapBody R _) (shear K) = _ at hp
  rw [hinv,abs_one,one_mul] at hp
  change polar A (shear K) = 2 * PlanarMixedForm.mixedArea _ (mapBody U A) K at hp
  rw [h] at hp
  change polar A (shear K) = _
  rw [hp]
  apply sum_congr rfl
  intro i _
  rw [support_mapBody]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp [U]
  ring

theorem edges_formula (h : Represents K e) (hh : height K = 1) :
    4 * area K = 2 * (∑ i, flat (e i)) +
      energy (up ∘ e) (slope ∘ e) + energy (dn ∘ e) (slope ∘ e) ∧
    4 * (mixed K - area K) =
      collision (up ∘ e) (slope ∘ e) + collision (dn ∘ e) (slope ∘ e) := by
  have he : ∀ i, Aligned (e i) ((slope ∘ e) i) := fun _ => aligned_slope _
  have hs : height (shear K) = 1 := by
    rw [height,ht_volume,shear,R,ht_tilt,abs_one,one_mul,← ht_volume]
    exact hh
  have ha := edge_polar h h hh hh he he rfl rfl
  have hm := edge_polar h (represents_shear h) hh hs he
    (fun i => (he i).shear) (funext (fun _ => up_R _)) (funext (fun _ => dn_R _))
  rw [polar_self] at ha
  rw [polar_eq,spacing_shift,spacing_shift] at hm
  simp only [Function.comp_apply,flat_R] at hm
  unfold energy at *
  constructor <;> linarith

end HeineShephard.Arithmetic.Shear
