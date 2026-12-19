module

public import HeineShephard.Operator.RobinBasis
public import HeineShephard.Operator.WeakPair

/-!
# Weak compactness for the variational comparison

The constraint removes every mode preceding j. Testing the
autocorrelation against the cutoff Green kernel proves continuity
of the quadratic form under weak convergence on the unit ball.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology ENNReal

namespace HeineShephard.Spectral.Robin

variable {r s : ℝ} {j : ℕ} {x y : Space r}

def reflected (x : Space r) : Space r := x.window.mirror_box.wrap

theorem norm_reflected (x : Space r) : ‖reflected x‖ = ‖x‖ := by
  have h : sqNorm (mirror x.val) = sqNorm x.val :=
    integral_neg_eq_self (fun t => (x.val t)^2) volume
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [reflected,Window.sq_wrap,h,Band.norm_sq]

theorem inner_reflected (x y : Space r) : ⟪reflected x,y⟫ = ⟪x,reflected y⟫ := by
  rw [← Band.inner_eq,← Band.inner_eq]
  have h (x y : Space r) : product (reflected x).val y.val = product (mirror x.val) y.val :=
    integral_congr_ae (x.window.mirror_box.coe_wrap.mul (EventuallyEq.refl _ _))
  rw [h,product_symm x.val,h]
  unfold product mirror
  rw [← integral_neg_eq_self (fun t => x.val (-t) * y.val t) volume]
  simp [mul_comm]

theorem operator_form (s : ℝ) (x : Space r) :
    ⟪operator r s x,x⟫ = product (conv x.val (reflected x).val) (cutoff s (2*r)) := by
  change ⟪applyGreen s x,x⟫ = _
  rw [green_pairing s x x le_rfl,reflected,
    conv_congr (EventuallyEq.refl _ _) x.window.mirror_box.coe_wrap,product_conv,product_conv,
    cutoff_even,x.window.assoc (cutoff_window _ _) x.window.mirror_box,
    x.window.assoc x.window.mirror_box (cutoff_window _ _),conv_comm (mirror x.val)]

theorem weak_quadratic (s : ℝ) {u : ℕ → Space r}
    (hu : ∀ n, ‖u n‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hw : Joint.WeakLimit u x) :
    Tendsto (fun n => ⟪operator r s (u n),u n⟫) atTop (𝓝 ⟪operator r s x,x⟫) := by
  have hg : Joint.WeakLimit (fun n => reflected (u n)) (reflected x) := by
    intro y
    simp_rw [inner_reflected]
    exact hw _
  simp_rw [operator_form]
  exact hw.pair hg hu (fun n => (norm_reflected _).trans_le (hu n))
    ((norm_reflected _).trans_le hx) (cutoff_window _ _)

def Admissible (s : ℝ) (j : ℕ) (x : Space r) : Prop :=
  ∀ i : ℕ, 0 < i → i < j → ⟪x,vector r s i⟫ = 0

theorem vector_admissible (hr : 0 < r) (hs : 0 < s) (hj : 0 < j) :
    Admissible s j (vector r s j) :=
  fun _ hi hij => vector_orthogonal hr hs hj hi hij.ne'

theorem Admissible.smul (hx : Admissible s j x) (c : ℝ) : Admissible s j (c • x) := by
  intro i hi hij
  rw [real_inner_smul_left x (vector r s i) c,hx i hi hij,mul_zero]

theorem Admissible.add (hx : Admissible s j x) (hy : Admissible s j y) : Admissible s j (x+y) := by
  intro i hi hij
  rw [inner_add_left,hx i hi hij,hy i hi hij,zero_add]

theorem Admissible.sub (hx : Admissible s j x) (hy : Admissible s j y) : Admissible s j (x-y) := by
  intro i hi hij
  rw [inner_sub_left,hx i hi hij,hy i hi hij,sub_self]

theorem Admissible.invariant (hx : Admissible s j x) (hr : 0 < r) (hs : 0 < s) :
    Admissible s j (operator r s x) := by
  intro i hi hij
  rw [symmetric,vector_eq hr hs hi,real_inner_smul_right x (vector r s i) (greenLevel r s i),
    hx i hi hij,mul_zero]

def values (r s : ℝ) (j : ℕ) : Set ℝ :=
  {t | ∃ x : Space r, Admissible s j x ∧ ‖x‖ ≤ 1 ∧ ⟪operator r s x,x⟫ = t}

theorem values_compact (r s : ℝ) (j : ℕ) : IsCompact (values r s j) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology L2R := by infer_instance
  apply IsSeqCompact.isCompact
  intro t ht
  change ∀ n, ∃ x : Space r, Admissible s j x ∧ ‖x‖ ≤ 1 ∧ ⟪operator r s x,x⟫ = t n at ht
  choose u hu hn he using ht
  obtain ⟨x,hx,φ,hφ,hw⟩ := GeneralPeak.weak_subsequence hn
  have hm : Admissible s j x := by
    intro i hi hij
    exact tendsto_nhds_unique (hw _) (by simp [fun n => hu n i hi hij])
  refine ⟨_,⟨x,hm,hx,rfl⟩,φ,hφ,?_⟩
  refine (weak_quadratic s (u := u ∘ φ) (fun n => hn _) hx hw).congr' ?_
  exact Eventually.of_forall fun n => he _

end HeineShephard.Spectral.Robin
