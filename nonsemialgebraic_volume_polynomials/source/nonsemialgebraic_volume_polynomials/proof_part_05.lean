module

public import nonsemialgebraic_volume_polynomials.proof_part_04

set_option Elab.async false

/- BEGIN SOURCE: VolumePolynomials/OpenConeModuleExtension.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Linear extension from an open cone with an arbitrary module as target

The target needs no topology. This permits finite multilinear maps to be
constructed one argument at a time, without analytic or infinite-dimensional
extension theorems.
-/

noncomputable section
open Set

namespace VolumePolynomials.OpenConeModuleExtension

open OpenConeExtension

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup W] [Module ℝ W]
  (C : ConvexCone ℝ V) (hopen : IsOpen (C : Set V)) (hne : (C : Set V).Nonempty)

def AdditiveOn (f : V → W) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, f (a + b) = f a + f b

def PositiveHomogeneousOn (f : V → W) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x ∈ C, f (r • x) = r • f x

def extension (f : V → W) (x : V) : W :=
  f (positivePart C hopen hne x) - f (negativePart C hopen hne x)

theorem extension_sub (f : V → W) (hf : AdditiveOn C f)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
    extension C hopen hne f (a - b) = f a - f b := by
  first
  | let p := positivePart C hopen hne (a - b)
    let q := negativePart C hopen hne (a - b)
    have hp : p ∈ C := positivePart_mem C hopen hne _
    have hq : q ∈ C := negativePart_mem C hopen hne _
    have he : p - q = a - b := positivePart_sub_negativePart C hopen hne _
    have hadd : p + b = a + q := sub_eq_sub_iff_add_eq_add.mp he
    have hval := congrArg f hadd
    rw [hf p hp b hb, hf a ha q hq] at hval
    exact sub_eq_sub_iff_add_eq_add.mpr hval

theorem extension_eq (f : V → W) (hf : AdditiveOn C f) {x : V} (hx : x ∈ C) :
    extension C hopen hne f x = f x := by
  first
  | let p : V := Classical.choose hne
    have hp : p ∈ C := Classical.choose_spec hne
    have he := extension_sub C hopen hne f hf (C.add_mem hx hp) hp
    rw [add_sub_cancel_right, hf x hx p hp] at he
    simpa only [add_sub_cancel_right] using he

theorem extension_zero (f : V → W) (hf : AdditiveOn C f) :
    extension C hopen hne f 0 = 0 := by
  first
  | let p : V := Classical.choose hne
    have hp : p ∈ C := Classical.choose_spec hne
    simpa only [sub_self] using extension_sub C hopen hne f hf hp hp

theorem extension_add (f : V → W) (hf : AdditiveOn C f) (x y : V) :
    extension C hopen hne f (x + y) =
      extension C hopen hne f x + extension C hopen hne f y := by
  first
  | obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
    obtain ⟨c, hc, d, hd, rfl⟩ := exists_difference C hopen hne y
    rw [extension_sub C hopen hne f hf ha hb, extension_sub C hopen hne f hf hc hd,
      show (a - b) + (c - d) = (a + c) - (b + d) by abel,
      extension_sub C hopen hne f hf (C.add_mem ha hc) (C.add_mem hb hd),
      hf a ha c hc, hf b hb d hd]
    abel

theorem extension_smul (f : V → W) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) (r : ℝ) (x : V) :
    extension C hopen hne f (r • x) = r • extension C hopen hne f x := by
  first
  | rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hpos : 0 < -r := neg_pos.mpr hr
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
      rw [show r • (a - b) = (-r) • b - (-r) • a by
        rw [neg_smul, neg_smul, neg_sub_neg, smul_sub],
        extension_sub C hopen hne f hf (C.smul_mem hpos hb) (C.smul_mem hpos ha),
        hh (-r) hpos b hb, hh (-r) hpos a ha,
        extension_sub C hopen hne f hf ha hb,
        neg_smul, neg_smul, neg_sub_neg, smul_sub]
    · rw [zero_smul, extension_zero C hopen hne f hf, zero_smul]
    · obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
      rw [smul_sub, extension_sub C hopen hne f hf (C.smul_mem hr ha) (C.smul_mem hr hb),
        hh r hr a ha, hh r hr b hb, extension_sub C hopen hne f hf ha hb, smul_sub]

def linearExtension (f : V → W) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) : V →ₗ[ℝ] W where
  toFun := extension C hopen hne f
  map_add' := extension_add C hopen hne f hf
  map_smul' := extension_smul C hopen hne f hf hh

theorem linearExtension_eq (f : V → W) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) {x : V} (hx : x ∈ C) :
    linearExtension C hopen hne f hf hh x = f x := extension_eq C hopen hne f hf hx

include hopen hne in
theorem linearMap_ext_of_eq_on_cone {F G : V →ₗ[ℝ] W}
    (hFG : ∀ x ∈ C, F x = G x) : F = G := by
  first
  | ext x
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
    rw [map_sub, map_sub, hFG a ha, hFG b hb]

include hopen hne in
/-- Agreement on all genuine cone tuples determines a multilinear map on the
entire vector space. -/
theorem multilinearMap_ext_of_eq_on_cone {n : ℕ}
    {F G : MultilinearMap ℝ (fun _ : Fin n => V) W}
    (hFG : ∀ x : Fin n → V, (∀ i, x i ∈ C) → F x = G x) : F = G := by
  first
  | induction n with
    | zero =>
        ext x
        exact hFG x (fun i => Fin.elim0 i)
    | succ n ih =>
        have he : F.curryLeft = G.curryLeft := by
          apply linearMap_ext_of_eq_on_cone C hopen hne
          intro a ha
          apply ih
          intro x hx
          exact hFG (Fin.cons a x) (fun i => Fin.cases ha hx i)
        ext x
        have he' := congrArg
          (fun T : V →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => V) W =>
            T (x 0) (Fin.tail x)) he
        simpa only [MultilinearMap.curryLeft_apply, Fin.cons_self_tail] using he'

end VolumePolynomials.OpenConeModuleExtension
end -- closes the original EOF section from source line 16
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/OpenConeModuleExtension.lean -/

/- BEGIN SOURCE: VolumePolynomials/OpenConeMultilinear.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The unique finite multilinear extension from a genuine open cone

The construction is a finite induction on the arity. At each step, the
remaining arguments form an ordinary vector space of multilinear maps, and
the first argument is extended by actual differences of cone elements.
-/

noncomputable section
open Set

namespace VolumePolynomials.OpenConeModuleExtension

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup W] [Module ℝ W]
  (C : ConvexCone ℝ V) (hopen : IsOpen (C : Set V)) (hne : (C : Set V).Nonempty)

structure IsMultilinearOnCone {n : ℕ} (f : (Fin n → V) → W) : Prop where
  add : ∀ (x : Fin n → V), (∀ j, x j ∈ C) → ∀ i a, a ∈ C → ∀ b, b ∈ C →
    f (Function.update x i (a + b)) = f (Function.update x i a) + f (Function.update x i b)
  smul : ∀ (x : Fin n → V), (∀ j, x j ∈ C) → ∀ i (r : ℝ), 0 < r → ∀ a, a ∈ C →
    f (Function.update x i (r • a)) = r • f (Function.update x i a)

theorem IsMultilinearOnCone.cons {n : ℕ} {f : (Fin (n + 1) → V) → W}
    (hf : IsMultilinearOnCone C f) {a : V} (ha : a ∈ C) :
    IsMultilinearOnCone C (fun x : Fin n → V => f (Fin.cons a x)) where
  add x hx i b hb c hc := by
    first
    | simpa only [Fin.cons_update] using
        hf.add (Fin.cons a x) (fun j => Fin.cases ha hx j) i.succ b hb c hc
  smul x hx i r hr b hb := by
    first
    | simpa only [Fin.cons_update] using
        hf.smul (Fin.cons a x) (fun j => Fin.cases ha hx j) i.succ r hr b hb

include hopen hne in
theorem exists_multilinearExtension {n : ℕ} (f : (Fin n → V) → W)
    (hf : IsMultilinearOnCone C f) :
    ∃ F : MultilinearMap ℝ (fun _ : Fin n => V) W,
      ∀ x : Fin n → V, (∀ i, x i ∈ C) → F x = f x := by
  first
  | classical
    induction n with
    | zero =>
        refine ⟨MultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => V)
          (f (fun i : Fin 0 => Fin.elim0 i)), ?_⟩
        intro x _
        have he : x = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
        rw [he]
        rfl
    | succ n ih =>
        let G : V → MultilinearMap ℝ (fun _ : Fin n => V) W := fun a =>
          if ha : a ∈ C then
            Classical.choose (ih (fun x => f (Fin.cons a x)) (hf.cons C ha))
          else 0
        have hG (a : V) (ha : a ∈ C) (x : Fin n → V) (hx : ∀ i, x i ∈ C) :
            G a x = f (Fin.cons a x) := by
          dsimp only [G]
          rw [dif_pos ha]
          exact Classical.choose_spec (ih (fun x => f (Fin.cons a x)) (hf.cons C ha)) x hx
        have hadd : AdditiveOn C G := by
          intro a ha b hb
          apply multilinearMap_ext_of_eq_on_cone C hopen hne
          intro x hx
          rw [MultilinearMap.add_apply, hG a ha x hx, hG b hb x hx,
            hG (a + b) (C.add_mem ha hb) x hx]
          simpa only [Fin.update_cons_zero] using
            hf.add (Fin.cons a x) (fun j => Fin.cases ha hx j) 0 a ha b hb
        have hsmul : PositiveHomogeneousOn C G := by
          intro r hr a ha
          apply multilinearMap_ext_of_eq_on_cone C hopen hne
          intro x hx
          rw [MultilinearMap.smul_apply, hG a ha x hx,
            hG (r • a) (C.smul_mem hr ha) x hx]
          simpa only [Fin.update_cons_zero] using
            hf.smul (Fin.cons a x) (fun j => Fin.cases ha hx j) 0 r hr a ha
        refine ⟨(linearExtension C hopen hne G hadd hsmul).uncurryLeft, ?_⟩
        intro x hx
        rw [LinearMap.uncurryLeft_apply, linearExtension_eq C hopen hne G hadd hsmul (hx 0),
          hG (x 0) (hx 0) (Fin.tail x) (fun j => hx j.succ), Fin.cons_self_tail]

def multilinearExtension {n : ℕ} (f : (Fin n → V) → W)
    (hf : IsMultilinearOnCone C f) : MultilinearMap ℝ (fun _ : Fin n => V) W :=
  Classical.choose (exists_multilinearExtension C hopen hne f hf)

theorem multilinearExtension_eq {n : ℕ} (f : (Fin n → V) → W)
    (hf : IsMultilinearOnCone C f) (x : Fin n → V) (hx : ∀ i, x i ∈ C) :
    multilinearExtension C hopen hne f hf x = f x :=
  Classical.choose_spec (exists_multilinearExtension C hopen hne f hf) x hx

theorem multilinearExtension_unique {n : ℕ} (f : (Fin n → V) → W)
    (hf : IsMultilinearOnCone C f)
    (F : MultilinearMap ℝ (fun _ : Fin n => V) W)
    (hF : ∀ x : Fin n → V, (∀ i, x i ∈ C) → F x = f x) :
    F = multilinearExtension C hopen hne f hf :=
  multilinearMap_ext_of_eq_on_cone C hopen hne (fun x hx =>
    (hF x hx).trans (multilinearExtension_eq C hopen hne f hf x hx).symm)

include hopen in
theorem positive_of_nonnegative_on_cone {n : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin n => V) ℝ)
    (hF : ∀ x : Fin n → V, (∀ i, x i ∈ C) → 0 ≤ F x)
    {p : V} (hp : p ∈ C) (hdiag : 0 < F (fun _ => p))
    (H : Fin n → V) (hH : ∀ i, H i ∈ C) : 0 < F H := by
  first
  | obtain ⟨ε, hε, hG⟩ := OpenConeExtension.exists_pos_sub_all C hopen H hH p
    let G : Fin n → V := fun i => H i - ε • p
    have hscale : ε • p ∈ C := C.smul_mem hε hp
    have hdecomp : H = (fun _ : Fin n => ε • p) + G := by
      funext i
      change H i = ε • p + (H i - ε • p)
      abel
    have hterm (s : Finset (Fin n)) : 0 ≤ F (s.piecewise (fun _ => ε • p) G) := by
      apply hF
      intro i
      by_cases hi : i ∈ s
      · simpa only [Finset.piecewise, hi, if_true] using hscale
      · simpa only [Finset.piecewise, hi, if_false, G] using hG i
    have hle : F (fun _ : Fin n => ε • p) ≤ F H := by
      rw [hdecomp, F.map_add_univ]
      have he := Finset.single_le_sum (s := Finset.univ)
        (f := fun s : Finset (Fin n) => F (s.piecewise (fun _ => ε • p) G))
        (fun s _ => hterm s) (Finset.mem_univ (Finset.univ : Finset (Fin n)))
      simpa only [Finset.piecewise_univ] using he
    have hhom : F (fun _ : Fin n => ε • p) = ε ^ n * F (fun _ => p) := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        F.map_smul_univ (fun _ : Fin n => ε) (fun _ => p)
    rw [hhom] at hle
    exact (mul_pos (pow_pos hε n) hdiag).trans_le hle

end VolumePolynomials.OpenConeModuleExtension
end -- closes the original EOF section from source line 15
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/OpenConeMultilinear.lean -/

/- BEGIN SOURCE: VolumePolynomials/SupportMultilinearVolume.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The actual volume polynomial on unrestricted support directions

The full finite multilinear extension is constructed from actual mixed
volumes of the cone bodies. Its diagonal agrees with their genuine Haar
volume in the ambient dimension. Permutation symmetry is inherited from the
proved coefficient definition, and its first two arguments agree with the
previously constructed symmetric support form.
-/

noncomputable section
open Set MeasureTheory Module LinearMap
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem bodyAtHeight_tuple_update
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (H : Fin n → ι → ℝ) (i : Fin n) (a : ι → ℝ) :
    (fun j => bodyAtHeight l h₀ hp hc (Function.update H i a j)) =
      Function.update (fun j => bodyAtHeight l h₀ hp hc (H j)) i
        (bodyAtHeight l h₀ hp hc a) := by
  first
  | funext j
    by_cases hji : j = i <;> simp [hji]

def heightVolumeValue
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (H : Fin n → ι → ℝ) : ℝ :=
  mixedVolume μ (fun j => bodyAtHeight l h₀ hp hc (H j))

theorem heightVolumeValue_isMultilinearOnCone
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀)) (n : ℕ) :
    OpenConeModuleExtension.IsMultilinearOnCone (typeCone l h₀ hp hc)
      (heightVolumeValue μ l h₀ hp hc (n := n)) where
  add H hH i a ha b hb := by
    first
    | simp only [heightVolumeValue, bodyAtHeight_tuple_update]
      rw [bodyAtHeight_add l h₀ hp hc ha hb, mixedVolume_add]
  smul H hH i r hr a ha := by
    first
    | simp only [heightVolumeValue, bodyAtHeight_tuple_update]
      rw [bodyAtHeight_smul l h₀ hp hc ha hr, mixedVolume_smul μ _ _ _ hr.le]
      rfl

def supportMultilinearVolume
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (n : ℕ) : MultilinearMap ℝ (fun _ : Fin n => ι → ℝ) ℝ :=
  OpenConeModuleExtension.multilinearExtension (typeCone l h₀ hp hc)
    (typeCone_isOpen l h₀ hp hc) (typeCone_nonempty l h₀ hg hp hc)
    (heightVolumeValue μ l h₀ hp hc)
    (heightVolumeValue_isMultilinearOnCone μ l h₀ hp hc n)

theorem supportMultilinearVolume_eq
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (H : Fin n → ι → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc) :
    supportMultilinearVolume μ l h₀ hg hp hc n H =
      mixedVolume μ (fun j => bodyAtHeight l h₀ hp hc (H j)) :=
  OpenConeModuleExtension.multilinearExtension_eq _ _ _ _ _ H hH

theorem supportMultilinearVolume_diagonal
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (hdim : finrank ℝ E = n) {h : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) :
    supportMultilinearVolume μ l h₀ hg hp hc n (fun _ => h) = μ.real (body l h) := by
  first
  | rw [supportMultilinearVolume_eq μ l h₀ hg hp hc _ (fun _ => hh),
      mixedVolume_diagonal μ hdim, coe_bodyAtHeight l h₀ hp hc hh]

theorem supportMultilinearVolume_reindex
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (H : Fin n → ι → ℝ) (e : Equiv.Perm (Fin n)) :
    supportMultilinearVolume μ l h₀ hg hp hc n (fun j => H (e j)) =
      supportMultilinearVolume μ l h₀ hg hp hc n H := by
  first
  | let F := supportMultilinearVolume μ l h₀ hg hp hc n
    have he : F.domDomCongr e = F := by
      apply OpenConeModuleExtension.multilinearMap_ext_of_eq_on_cone
        (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
        (typeCone_nonempty l h₀ hg hp hc)
      intro x hx
      change supportMultilinearVolume μ l h₀ hg hp hc n (fun j => x (e j)) = _
      rw [supportMultilinearVolume_eq μ l h₀ hg hp hc _ (fun j => hx (e j)),
        supportMultilinearVolume_eq μ l h₀ hg hp hc _ hx]
      exact mixedVolume_reindex μ (fun j => bodyAtHeight l h₀ hp hc (x j)) e
    exact congrArg (fun G : MultilinearMap ℝ (fun _ : Fin n => ι → ℝ) ℝ => G H) he

/-- Fixing all but the first two arguments of a genuine multilinear map gives
its ordinary bilinear form. -/
def firstTwoForm {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin (n + 2) => V) ℝ) (H : Fin n → V) :
    LinearMap.BilinForm ℝ V where
  toFun x := {
    toFun := fun y => F (Fin.cons x (Fin.cons y H))
    map_add' := fun y z => (F.curryLeft x).cons_add H y z
    map_smul' := fun r y => (F.curryLeft x).cons_smul H r y
  }
  map_add' x y := by
    first
    | ext z
      exact F.cons_add (Fin.cons z H) x y
  map_smul' r x := by
    first
    | ext y
      exact F.cons_smul (Fin.cons y H) r x

theorem firstTwoForm_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin (n + 2) => V) ℝ) (H : Fin n → V)
    (x y : V) : firstTwoForm (n := n) F H x y =
      F (Fin.cons x (Fin.cons y H) : Fin (n + 2) → V) := rfl

theorem bilinear_ext_of_eq_on_cone
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ConvexCone ℝ V) (ho : IsOpen (C : Set V)) (hn : (C : Set V).Nonempty)
    {F G : LinearMap.BilinForm ℝ V}
    (hFG : ∀ x ∈ C, ∀ y ∈ C, F x y = G x y) : F = G := by
  first
  | apply LinearMap.ext
    intro x
    apply OpenConeExtension.linearMap_ext_of_eq_on_cone C ho hn
    intro y hy
    have he : F.flip y = G.flip y :=
      OpenConeExtension.linearMap_ext_of_eq_on_cone C ho hn (fun z hz => hFG z hz y hy)
    exact congrArg (fun f : V →ₗ[ℝ] ℝ => f x) he

set_option maxHeartbeats 1000000 in
theorem supportMultilinearVolume_firstTwoForm
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (H : Fin n → ι → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc) :
    firstTwoForm (n := n) (V := ι → ℝ)
      (supportMultilinearVolume μ l h₀ hg hp hc (n + 2)) H =
      mixedSupportForm μ l h₀ hg hp hc (d := n)
        (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j)) := by
  first
  | refine bilinear_ext_of_eq_on_cone (typeCone l h₀ hp hc)
      (typeCone_isOpen l h₀ hp hc) (typeCone_nonempty l h₀ hg hp hc)
      (F := firstTwoForm (n := n) (supportMultilinearVolume μ l h₀ hg hp hc (n + 2)) H)
      (G := mixedSupportForm μ l h₀ hg hp hc
        (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j))) ?_
    intro x hx y hy
    let T : Fin (n + 2) → ι → ℝ := Fin.cons x (Fin.cons y H)
    have hT : ∀ j : Fin (n + 2), T j ∈ typeCone l h₀ hp hc :=
      fun j => Fin.cases hx (fun k => Fin.cases hy hH k) j
    calc
      firstTwoForm (n := n) (supportMultilinearVolume μ l h₀ hg hp hc (n + 2)) H x y =
          supportMultilinearVolume μ l h₀ hg hp hc (n + 2) T :=
        firstTwoForm_apply (n := n) (supportMultilinearVolume μ l h₀ hg hp hc (n + 2)) H x y
      _ = mixedVolume μ (fun j : Fin (n + 2) => bodyAtHeight l h₀ hp hc (T j)) :=
        supportMultilinearVolume_eq μ l h₀ hg hp hc T hT
      _ = mixedSupportValue μ l h₀ hp hc
          (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j)) x y := by
        change mixedVolume μ (fun j : Fin (n + 2) => bodyAtHeight l h₀ hp hc (T j)) =
          mixedVolume μ (Fin.cons (bodyAtHeight l h₀ hp hc x)
            (Fin.cons (bodyAtHeight l h₀ hp hc y)
              (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j))) :
            Fin (n + 2) → ConvexBody E)
        apply congrArg (fun L : Fin (n + 2) → ConvexBody E => mixedVolume μ L)
        funext j
        exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
      _ = mixedSupportForm μ l h₀ hg hp hc
          (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j)) x y :=
        (mixedSupportForm_eq_value μ l h₀ hg hp hc
          (fun j : Fin n => bodyAtHeight l h₀ hp hc (H j)) (x := x) (y := y) hx hy).symm

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/SupportMultilinearVolume.lean -/

/- BEGIN SOURCE: VolumePolynomials/MultilinearDiagonalDerivatives.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The first two derivatives of a finite symmetric multilinear diagonal

Continuity is proved by an explicit finite coordinate expansion. The
derivative formula then follows from Mathlib's genuine derivative of a
continuous multilinear map. Symmetry identifies every summand, giving the
exact factors `n` and `n (n-1)` without an informal coefficient comparison.
-/

noncomputable section
open Set
open scoped BigOperators

namespace VolumePolynomials.MultilinearDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cons_const {V : Type*} (p : V) (n : ℕ) :
    Fin.cons p (fun _ : Fin n => p) = (fun _ : Fin (n + 1) => p) :=
  Fin.cons_self_tail (fun _ : Fin (n + 1) => p)

theorem coordinate_expansion {n : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin n => ι → ℝ) ℝ)
    (x : Fin n → ι → ℝ) :
    F x = ∑ r : Fin n → ι, (∏ i, x i (r i)) * F (fun i => Pi.single (r i) 1) := by
  first
  | calc
      F x = F (fun i => ∑ j, x i j • Pi.single j 1) := by
        congr 1
        funext i
        exact pi_eq_sum_univ' (x i)
      _ = ∑ r : Fin n → ι, F (fun i => x i (r i) • Pi.single (r i) 1) :=
        F.map_sum (fun i j => x i j • Pi.single j 1)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        exact F.map_smul_univ (fun i => x i (r i)) (fun i => Pi.single (r i) 1)

theorem continuous {n : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin n => ι → ℝ) ℝ) : Continuous F := by
  first
  | have he : (F : (Fin n → ι → ℝ) → ℝ) =
        fun x => ∑ r : Fin n → ι, (∏ i, x i (r i)) * F (fun i => Pi.single (r i) 1) :=
      funext (coordinate_expansion F)
    rw [he]
    apply continuous_finsetSum
    intro r _
    apply Continuous.mul _ continuous_const
    exact continuous_finsetProd _ (fun i _ => (continuous_apply (r i)).comp (continuous_apply i))

def toContinuous {n : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin n => ι → ℝ) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℝ) ℝ :=
  ⟨F, continuous F⟩

def PermutationSymmetric {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin n => V) ℝ) : Prop :=
  ∀ x : Fin n → V, ∀ e : Equiv.Perm (Fin n), F (fun j => x (e j)) = F x

def liftPermutation {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cons 0 (fun i => (e i).succ)
  invFun := Fin.cons 0 (fun i => (e.symm i).succ)
  left_inv i := by
    first
    | exact Fin.cases rfl (fun j => by simp only [Fin.cons_succ, Equiv.symm_apply_apply]) i
  right_inv i := by
    first
    | exact Fin.cases rfl (fun j => by simp only [Fin.cons_succ, Equiv.apply_symm_apply]) i

theorem PermutationSymmetric.curryLeft
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {F : MultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℝ}
    (hF : PermutationSymmetric F) (a : V) : PermutationSymmetric (F.curryLeft a) := by
  first
  | intro x e
    have he : (fun j : Fin (n + 1) =>
        (Fin.cons a x : Fin (n + 1) → V) (liftPermutation e j)) =
        (Fin.cons a (fun j : Fin n => x (e j)) : Fin (n + 1) → V) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have h := hF (Fin.cons a x) (liftPermutation e)
    rw [he] at h
    exact h

theorem PermutationSymmetric.update_const
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {F : MultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℝ}
    (hF : PermutationSymmetric F) (p x : V) (i : Fin (n + 1)) :
    F (Function.update (fun _ => p) i x) = F (Fin.cons x (fun _ => p)) := by
  first
  | have he := hF (Function.update (fun _ => p) i x) (Equiv.swap 0 i)
    change F ((Function.update (fun _ => p) i x) ∘ Equiv.swap 0 i) = _ at he
    rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right] at he
    have ht : Function.update ((fun _ : Fin (n + 1) => p) ∘ Equiv.swap 0 i) 0 x =
        Fin.cons x (fun _ : Fin n => p) := by
      funext j
      exact Fin.cases (by simp) (fun k => by simp [Function.comp_def]) j
    rw [ht] at he
    exact he.symm

theorem PermutationSymmetric.swap_first_two
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {F : MultilinearMap ℝ (fun _ : Fin (n + 2) => V) ℝ}
    (hF : PermutationSymmetric F) (x y : V) (H : Fin n → V) :
    F (Fin.cons x (Fin.cons y H)) = F (Fin.cons y (Fin.cons x H)) := by
  first
  | have he := hF (Fin.cons x (Fin.cons y H)) (Equiv.swap 0 1)
    change F ((Matrix.vecCons x (Matrix.vecCons y H)) ∘ Equiv.swap 0 1) = _ at he
    rw [Matrix.cons_cons_comp_swap_zero_one] at he
    exact he.symm

theorem PermutationSymmetric.rotate_first_three
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {F : MultilinearMap ℝ (fun _ : Fin (n + 3) => V) ℝ}
    (hF : PermutationSymmetric F) (x y h : V) (H : Fin n → V) :
    F (Fin.cons x (Fin.cons y (Fin.cons h H))) =
      F (Fin.cons h (Fin.cons x (Fin.cons y H))) := by
  first
  | calc
      _ = F (Fin.cons x (Fin.cons h (Fin.cons y H))) :=
        (hF.curryLeft x).swap_first_two y h H
      _ = _ := hF.swap_first_two x h (Fin.cons y H)

theorem hasDerivAt_diagonal {n : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin (n + 1) => ι → ℝ) ℝ)
    (hF : PermutationSymmetric F) (p x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (fun _ => p + s • x))
      (((n + 1 : ℕ) : ℝ) * F (Fin.cons x (fun _ => p + t • x))) t := by
  first
  | have hcurve : HasDerivAt (fun s : ℝ => (fun _ : Fin (n + 1) => p + s • x))
        (fun _ => x) t := by
      apply hasDerivAt_pi.mpr
      intro i
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const x).const_add p
    have hd := (toContinuous F).hasFDerivAt (fun _ => p + t • x)
    have he := hd.comp_hasDerivAt t hcurve
    simp only [Function.comp_def, ContinuousMultilinearMap.linearDeriv_apply] at he
    change HasDerivAt (fun s : ℝ => F (fun _ : Fin (n + 1) => p + s • x))
      (∑ i : Fin (n + 1), F (Function.update (fun _ => p + t • x) i x)) t at he
    simpa only [hF.update_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using he

theorem hasDerivAt_first_diagonal_derivative {n : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin (n + 2) => ι → ℝ) ℝ)
    (hF : PermutationSymmetric F) (p x : ι → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => ((n + 2 : ℕ) : ℝ) * F (Fin.cons x (fun _ => p + s • x)))
      (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) *
        F (Fin.cons x (Fin.cons x (fun _ => p + t • x)))) t := by
  first
  | have hd := HasDerivAt.const_mul (((n + 2 : ℕ) : ℝ))
      (hasDerivAt_diagonal (F.curryLeft x) (hF.curryLeft x) p x t)
    convert hd using 1 <;> simp only [MultilinearMap.curryLeft_apply]
    push_cast
    ring

end VolumePolynomials.MultilinearDiagonal
end -- closes the original EOF section from source line 20
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/MultilinearDiagonalDerivatives.lean -/

/- BEGIN SOURCE: VolumePolynomials/HaarBrunnMinkowski.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Brunn--Minkowski for the specified Haar measure in any finite normed space

An actual continuous linear coordinate equivalence transports the theorem to
Euclidean space. The positive Haar normalization factor is carried through
the dimension root explicitly.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem haar_brunn_minkowski (hdim : finrank ℝ E ≠ 0)
    (A B : ConvexBody E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * μ.real (A : Set E) ^ ((finrank ℝ E : ℝ)⁻¹) +
      b * μ.real (B : Set E) ^ ((finrank ℝ E : ℝ)⁻¹) ≤
      μ.real (a • A + b • B : ConvexBody E) ^ ((finrank ℝ E : ℝ)⁻¹) := by
  first
  | letI : MeasureSpace E := ⟨μ⟩
    letI : Measure.IsAddHaarMeasure (volume : Measure E) := inferInstanceAs (Measure.IsAddHaarMeasure μ)
    let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    let C := mapBody T.toContinuousLinearMap A
    let D := mapBody T.toContinuousLinearMap B
    let c : ℝ := LinearFrame.volumeFactor T
    have hc : 0 ≤ c := NNReal.coe_nonneg _
    have hscale (K : ConvexBody E) :
        μ.real (K : Set E) = c * volume.real (mapBody T.toContinuousLinearMap K :
          Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) := by
      first
      | rw [coe_mapBody, ContinuousLinearEquiv.coe_coe]
        exact LinearFrame.realVolume_eq_factor_mul_image T (K : Set E)
    have hfin : volume (a • (C : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) + b • (D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))))) ≠ ⊤ := by
      simpa only [ConvexBody.coe_add, ConvexBody.coe_smul] using
        (a • C + b • D).isCompact.measure_ne_top
    have h := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le
      (E := EuclideanSpace ℝ (Fin (finrank ℝ E))) (by simpa using hdim)
      C.nonempty C.isCompact.measurableSet.nullMeasurableSet
      D.nonempty D.isCompact.measurableSet.nullMeasurableSet ha hb hfin
    have h' : a * volume.real (C : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ^ ((finrank ℝ E : ℝ)⁻¹) +
        b * volume.real (D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ^ ((finrank ℝ E : ℝ)⁻¹) ≤
        volume.real ((a • C + b • D : ConvexBody _) :
          Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) ^ ((finrank ℝ E : ℝ)⁻¹) := by
      simpa only [finrank_euclideanSpace_fin, ConvexBody.coe_add, ConvexBody.coe_smul] using h
    rw [hscale A, hscale B, hscale (a • A + b • B), mapBody_add,
      mapBody_smul, mapBody_smul]
    simp only [Real.mul_rpow hc measureReal_nonneg]
    have hmul := mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hc ((finrank ℝ E : ℝ)⁻¹))
    convert hmul using 1 <;> simp only [C, D] <;> ring

end VolumePolynomials
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/HaarBrunnMinkowski.lean -/

/- BEGIN SOURCE: VolumePolynomials/RootConcavitySecondDerivative.lean -/
section


@[expose] public section
set_option autoImplicit false
noncomputable section

/-!
# The differential consequence of root concavity

This is the scalar calculus step needed to obtain the diagonal mixed-volume
form's reference inequality directly from Brunn--Minkowski. All derivatives
in the hypotheses are actual derivatives of the indicated real functions.
-/

open Set

namespace VolumePolynomials

/-- The logarithmic second-derivative bound implied by positive-power
concavity. The domain is an actual open neighborhood, so no one-sided or
boundary derivative is substituted for the derivative at the reference. -/
theorem root_concave_second_derivative
    {f f' : ℝ → ℝ} {ε q B : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hpos : ∀ x ∈ Ioo (-ε) ε, 0 < f x)
    (hf : ∀ x ∈ Ioo (-ε) ε, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' B 0)
    (hc : ConcaveOn ℝ (Ioo (-ε) ε) (fun x => f x ^ q)) :
    f 0 * B ≤ (1 - q) * (f' 0) ^ 2 := by
  first
  | have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have hf0 : 0 < f 0 := hpos 0 h0
    let g' : ℝ → ℝ := fun x => q * f x ^ (q - 1) * f' x
    have hderiv (x : ℝ) (hx : x ∈ Ioo (-ε) ε) :
        deriv (fun y => f y ^ q) x = g' x := by
      first
      | rw [((hf x hx).rpow_const (p := q) (Or.inl (hpos x hx).ne')).deriv]
        dsimp only [g']
        ring
    have hanti : AntitoneOn g' (Ioo (-ε) ε) := by
      first
      | have ha := hc.antitoneOn_deriv
          (fun x hx => ((hf x hx).rpow_const (p := q) (Or.inl (hpos x hx).ne')).differentiableAt)
        intro x hx y hy hxy
        rw [← hderiv x hx, ← hderiv y hy]
        exact ha hx hy hxy
    have hp : HasDerivAt (fun x => f x ^ (q - 1))
        (f' 0 * (q - 1) * f 0 ^ (q - 2)) 0 := by
      first
      | simpa only [show q - 1 - 1 = q - 2 by ring] using
          (hf 0 h0).rpow_const (p := q - 1) (Or.inl hf0.ne')
    have hgp : HasDerivAt g'
        (q * (q - 1) * f 0 ^ (q - 2) * (f' 0) ^ 2 +
          q * f 0 ^ (q - 1) * B) 0 := by
      first
      | convert (hp.const_mul q).mul hf' using 1
        ring
    have hn := hanti.derivWithin_nonpos (x := 0)
    rw [hgp.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt h0)] at hn
    have hexp : f 0 ^ (q - 1) = f 0 ^ (q - 2) * f 0 := by
      first
      | calc
          f 0 ^ (q - 1) = f 0 ^ ((q - 2) + 1) := by congr 1; ring
          _ = f 0 ^ (q - 2) * f 0 ^ (1 : ℝ) := Real.rpow_add hf0 _ _
          _ = f 0 ^ (q - 2) * f 0 := by rw [Real.rpow_one]
    rw [hexp] at hn
    have hfactor : 0 < q * f 0 ^ (q - 2) := mul_pos hq (Real.rpow_pos_of_pos hf0 _)
    have hform : q * (q - 1) * f 0 ^ (q - 2) * (f' 0) ^ 2 +
          q * (f 0 ^ (q - 2) * f 0) * B =
        (q * f 0 ^ (q - 2)) * ((q - 1) * (f' 0) ^ 2 + f 0 * B) := by ring
    rw [hform] at hn
    have hinner := nonpos_of_mul_nonpos_right hn hfactor
    linarith

/-- The normalization of first and second volume derivatives gives the
reference reverse Cauchy--Schwarz inequality in every dimension at least
two. The geometric application supplies `f` from actual volume. -/
theorem root_concavity_reference_inequality
    {d : ℕ} (hd : 2 ≤ d) {f f' : ℝ → ℝ} {ε a b c : ℝ} (hε : 0 < ε)
    (hpos : ∀ x ∈ Ioo (-ε) ε, 0 < f x)
    (hf : ∀ x ∈ Ioo (-ε) ε, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' ((d : ℝ) * ((d : ℝ) - 1) * b) 0)
    (hc : ConcaveOn ℝ (Ioo (-ε) ε) (fun x => f x ^ ((d : ℝ)⁻¹)))
    (hvalue : f 0 = c) (hfirst : f' 0 = (d : ℝ) * a) : c * b ≤ a ^ 2 := by
  first
  | have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hd1 : 0 < (d : ℝ) - 1 := by
      first
      | have htwo : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
    have h := root_concave_second_derivative hε (inv_pos.mpr hdpos) hpos hf hf' hc
    rw [hvalue, hfirst] at h
    have hleft : c * ((d : ℝ) * ((d : ℝ) - 1) * b) =
        ((d : ℝ) * ((d : ℝ) - 1)) * (c * b) := by ring
    have hright : (1 - (d : ℝ)⁻¹) * ((d : ℝ) * a) ^ 2 =
        ((d : ℝ) * ((d : ℝ) - 1)) * a ^ 2 := by
      first
      | field_simp [ne_of_gt hdpos] <;> ring
    rw [hleft, hright] at h
    exact Iff.mp (mul_le_mul_iff_of_pos_left (mul_pos hdpos hd1)) h

end VolumePolynomials
end -- closes the original EOF section from source line 13
end -- closes the original EOF section from source line 11
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/RootConcavitySecondDerivative.lean -/

/- BEGIN SOURCE: VolumePolynomials/DiagonalSupportHyperbolicity.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Diagonal-background hyperbolicity from actual Brunn--Minkowski

The function along each real support direction is the diagonal of the
constructed multilinear volume extension. On an actual open interval it is
the genuine volume of the corresponding convex body. Brunn--Minkowski gives
root concavity, and the genuine first and second derivatives give the
reference reverse Cauchy--Schwarz inequality. No Alexandrov--Fenchel result
is used in this diagonal-background step.
-/

noncomputable section
open Set MeasureTheory Module Filter LinearMap
open scoped Pointwise Topology BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem rootVolume_concave_typeCone
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hdim : finrank ℝ E ≠ 0) :
    ConcaveOn ℝ (typeCone l h₀ hp hc : Set (ι → ℝ))
      (fun h => μ.real (body l h) ^ ((finrank ℝ E : ℝ)⁻¹)) := by
  first
  | apply concaveOn_iff_forall_pos.mpr
    refine ⟨(typeCone l h₀ hp hc).convex, ?_⟩
    intro h hh k hk a b ha hb hab
    have hah : a • h ∈ typeCone l h₀ hp hc := (typeCone l h₀ hp hc).smul_mem ha hh
    have hbk : b • k ∈ typeCone l h₀ hp hc := (typeCone l h₀ hp hc).smul_mem hb hk
    have hsum : a • h + b • k ∈ typeCone l h₀ hp hc :=
      (typeCone l h₀ hp hc).add_mem hah hbk
    have h := haar_brunn_minkowski μ hdim
      (bodyAtHeight l h₀ hp hc h) (bodyAtHeight l h₀ hp hc k) ha.le hb.le
    rw [← bodyAtHeight_smul l h₀ hp hc hh ha,
      ← bodyAtHeight_smul l h₀ hp hc hk hb,
      ← bodyAtHeight_add l h₀ hp hc hah hbk] at h
    simpa only [coe_bodyAtHeight l h₀ hp hc hh,
      coe_bodyAtHeight l h₀ hp hc hk, coe_bodyAtHeight l h₀ hp hc hsum,
      smul_eq_mul] using h

theorem realVolume_body_pos
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h : ι → ℝ} (hh : h ∈ typeCone l h₀ hp hc) : 0 < μ.real (body l h) := by
  first
  | have hpos := Measure.measure_pos_of_nonempty_interior μ
      ⟨0, zero_mem_interior_body l h hh.1⟩
    have hfin := (isCompact_body_of_positive_reference l h₀ hp hc h).measure_ne_top (μ := μ)
    exact ENNReal.toReal_pos hpos.ne' hfin

/-- The diagonal mixed-support form obeys the reference inequality on every
real direction, including directions which are not support functions. -/
theorem diagonal_mixedSupportForm_reference_inequality
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (hdim : finrank ℝ E = n + 2) (x : ι → ℝ) :
    let B := mixedSupportForm μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
    B x x * B h₀ h₀ ≤ B x h₀ ^ 2 := by
  first
  | let C := typeCone l h₀ hp hc
    let F := supportMultilinearVolume μ l h₀ hg hp hc (n + 2)
    let B := mixedSupportForm μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
    have href : h₀ ∈ C := mem_typeRegion_self l h₀ hg hp
    have hsym : MultilinearDiagonal.PermutationSymmetric F :=
      fun H e => supportMultilinearVolume_reindex μ l h₀ hg hp hc H e
    have hform : firstTwoForm F (fun _ : Fin n => h₀) = B :=
      supportMultilinearVolume_firstTwoForm μ l h₀ hg hp hc _ (fun _ => href)
    have hpair (a b : ι → ℝ) :
        F (Fin.cons a (Fin.cons b (fun _ : Fin n => h₀))) = B a b :=
      congrArg (fun T : LinearMap.BilinForm ℝ (ι → ℝ) => T a b) hform
    let f : ℝ → ℝ := fun t => F (fun _ => h₀ + t • x)
    let f' : ℝ → ℝ := fun t => ((n + 2 : ℕ) : ℝ) * F (Fin.cons x (fun _ => h₀ + t • x))
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, h₀ + t • x ∈ C := by
      have ht : Tendsto (fun t : ℝ => h₀ + t • x) (𝓝 0) (𝓝 h₀) := by
        have hcurve : Continuous (fun t : ℝ => h₀ + t • x) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa only [zero_smul, add_zero] using
          hcurve.tendsto (0 : ℝ)
      exact ht.eventually ((typeCone_isOpen l h₀ hp hc).mem_nhds href)
    obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff.mp hnear
    have hmem (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : h₀ + t • x ∈ C := by
      apply hs
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr ht
    have hvol (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : f t = μ.real (body l (h₀ + t • x)) :=
      supportMultilinearVolume_diagonal μ l h₀ hg hp hc hdim (hmem t ht)
    have hpos (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : 0 < f t := by
      rw [hvol t ht]
      exact realVolume_body_pos μ l h₀ hp hc (hmem t ht)
    have hd (t : ℝ) (_ht : t ∈ Ioo (-ε) ε) : HasDerivAt f (f' t) t :=
      MultilinearDiagonal.hasDerivAt_diagonal F hsym h₀ x t
    have hd' : HasDerivAt f'
        (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * B x x) 0 := by
      simpa only [zero_smul, add_zero, hpair] using
        MultilinearDiagonal.hasDerivAt_first_diagonal_derivative F hsym h₀ x 0
    have hcroot : ConcaveOn ℝ (Ioo (-ε) ε)
        (fun t => f t ^ (((n + 2 : ℕ) : ℝ)⁻¹)) := by
      have hroot := rootVolume_concave_typeCone μ l h₀ hp hc (by rw [hdim]; omega)
      refine ⟨convex_Ioo _ _, ?_⟩
      intro s hs t ht a b ha hb hab
      have hst : a * s + b * t ∈ Ioo (-ε) ε :=
        (convex_Ioo (-ε) ε) hs ht ha hb hab
      have he : a • (h₀ + s • x) + b • (h₀ + t • x) = h₀ + (a * s + b * t) • x := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          a * (h₀ i + s * x i) + b * (h₀ i + t * x i) =
              (a + b) * h₀ i + (a * s + b * t) * x i := by ring
          _ = _ := by rw [hab, one_mul]
      have hineq := hroot.2 (hmem s hs) (hmem t ht) ha hb hab
      rw [he, hdim] at hineq
      simpa only [smul_eq_mul, hvol s hs, hvol t ht, hvol _ hst] using hineq
    have hvalue : f 0 = B h₀ h₀ := by
      dsimp only [f]
      simp only [zero_smul, add_zero]
      simpa only [MultilinearDiagonal.cons_const] using hpair h₀ h₀
    have hfirst : f' 0 = ((n + 2 : ℕ) : ℝ) * B x h₀ := by
      dsimp only [f']
      simp only [zero_smul, add_zero]
      congr 1
      simpa only [MultilinearDiagonal.cons_const] using hpair x h₀
    have h := root_concavity_reference_inequality (d := n + 2) (by omega)
      hε hpos hd hd' hcroot hvalue hfirst
    simpa only [mul_comm] using h

theorem diagonal_mixedSupportForm_positive_reference
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (hdim : finrank ℝ E = n + 2) :
    0 < mixedSupportForm μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀) h₀ h₀ := by
  first
  | have href : h₀ ∈ typeCone l h₀ hp hc := mem_typeRegion_self l h₀ hg hp
    rw [mixedSupportForm_eq_value μ l h₀ hg hp hc _ href href]
    unfold mixedSupportValue
    rw [MultilinearDiagonal.cons_const, MultilinearDiagonal.cons_const,
      mixedVolume_diagonal μ hdim, coe_bodyAtHeight l h₀ hp hc href]
    exact realVolume_body_pos μ l h₀ hp hc href

theorem diagonal_mixedSupportForm_reverse_cauchy_schwarz
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (hdim : finrank ℝ E = n + 2) (x y : ι → ℝ)
    (hy : 0 ≤ mixedSupportForm μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀) y y) :
    let B := mixedSupportForm μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
    B x x * B y y ≤ B x y ^ 2 := by
  first
  | let B := mixedSupportForm μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
    have hs := mixedSupportForm_symmetric μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
    have hpB : 0 < B h₀ h₀ := diagonal_mixedSupportForm_positive_reference μ l h₀ hg hp hc hdim
    have hperp : ∀ z, B z h₀ = 0 → B z z ≤ 0 :=
      (bilinear_hyperplane_iff_reference_inequality B hs h₀ hpB).mpr
        (diagonal_mixedSupportForm_reference_inequality μ l h₀ hg hp hc hdim)
    exact bilinear_reverse_cauchy_schwarz B hs h₀ hperp x y hy

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 21
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/DiagonalSupportHyperbolicity.lean -/

/- BEGIN SOURCE: VolumePolynomials/MatrixMaximumPrinciple.lean -/
section

@[expose] public section
noncomputable section

/-!
# The maximum principle for the finite Alexandrov operator

For a matrix with nonnegative off-diagonal entries and row sum one, every real
eigenvalue is at most one. Connectivity of its positive off-diagonal entries
makes the one-eigenspace consist precisely of constant vectors. This is the
part of Perron–Frobenius used by the finite Bochner argument; it is proved here
directly, including matrices with negative diagonal entries.
-/

namespace VolumePolynomials
open Finset Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_row_difference (A : Matrix ι ι ℝ) (hrow : ∀ i, ∑ j, A i j = 1)
    (x : ι → ℝ) (i : ι) :
    (A *ᵥ x) i - x i = ∑ j, A i j * (x j - x i) := by
  first
  | simp only [Matrix.mulVec, dotProduct, mul_sub, sum_sub_distrib,
      ← sum_mul, hrow, one_mul]

/-- No irreducibility hypothesis is required for the upper spectral bound. -/
theorem matrix_eigenvalue_le_one (A : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (r : ℝ) (x : ι → ℝ) (hx : x ≠ 0) (heig : A *ᵥ x = r • x) : r ≤ 1 := by
  first
  | classical
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      apply hx
      funext i
      exact not_not.mp (fun hi => h ⟨i, hi⟩)
    letI : Nonempty ι := ⟨j⟩
    obtain ⟨k, hk⟩ := Finite.exists_max (fun i => |x i|)
    have hkpos : 0 < |x k| := (abs_pos.mpr hj).trans_le (hk j)
    have hkne : x k ≠ 0 := abs_pos.mp hkpos
    have hnonpos : ∑ i, A k i * ((x i - x k) * x k) ≤ 0 := by
      apply sum_nonpos
      intro i _
      by_cases hik : k = i
      · subst i
        simp
      · have hprod : x i * x k ≤ (x k) ^ 2 := by
          calc
            x i * x k ≤ |x i * x k| := le_abs_self _
            _ = |x i| * |x k| := abs_mul _ _
            _ ≤ |x k| * |x k| := mul_le_mul_of_nonneg_right (hk i) (abs_nonneg _)
            _ = (x k) ^ 2 := by rw [← pow_two, sq_abs]
        apply mul_nonpos_of_nonneg_of_nonpos (hoff k i hik)
        nlinarith
    have heq : ∑ i, A k i * ((x i - x k) * x k) = (r - 1) * (x k) ^ 2 := by
      calc
        _ = (∑ i, A k i * (x i - x k)) * x k := by
          rw [sum_mul]
          exact sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)
        _ = ((A *ᵥ x) k - x k) * x k := by rw [matrix_row_difference A hrow]
        _ = (r - 1) * (x k) ^ 2 := by
          rw [heig]
          change (r * x k - x k) * x k = _
          ring
    rw [heq] at hnonpos
    by_contra h
    exact (not_lt_of_ge hnonpos)
      (mul_pos (sub_pos.mpr (lt_of_not_ge h)) (sq_pos_of_ne_zero hkne))

def MatrixPositiveEdge (A : Matrix ι ι ℝ) (i j : ι) : Prop := i ≠ j ∧ 0 < A i j

/-- At a maximal coordinate of a fixed vector, every positive edge leads to
another maximal coordinate. -/
theorem matrix_fixed_maximum_propagates (A : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (x : ι → ℝ) (hfix : A *ᵥ x = x) {i j : ι}
    (hmax : ∀ k, x k ≤ x i) (hij : MatrixPositiveEdge A i j) : x j = x i := by
  first
  | have hzero : ∑ k, A i k * (x k - x i) = 0 := by
      rw [← matrix_row_difference A hrow, hfix, sub_self]
    have hnonpos : ∀ k ∈ (univ : Finset ι), A i k * (x k - x i) ≤ 0 := by
      intro k _
      by_cases hik : i = k
      · subst k
        simp
      · exact mul_nonpos_of_nonneg_of_nonpos (hoff i k hik) (sub_nonpos.mpr (hmax k))
    have hjzero := (sum_eq_zero_iff_of_nonpos hnonpos).mp hzero j (mem_univ j)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hjzero).resolve_left hij.2.ne')

/-- Connectivity supplies the simplicity of the maximal eigenvalue. The
reachability predicate is an ordinary finite path in the positive-entry graph. -/
theorem matrix_fixed_eq_constant [Nonempty ι] (A : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge A) i j)
    (x : ι → ℝ) (hfix : A *ᵥ x = x) : ∃ c : ℝ, x = fun _ => c := by
  first
  | obtain ⟨k, hk⟩ := Finite.exists_max x
    refine ⟨x k, funext fun j => ?_⟩
    have hpath := hconn k j
    induction hpath with
    | refl => rfl
    | @tail a b hab hab' ih =>
        exact (matrix_fixed_maximum_propagates A hoff hrow x hfix
          (fun i => (hk i).trans_eq ih.symm) hab').trans ih

end VolumePolynomials
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/MatrixMaximumPrinciple.lean -/

/- BEGIN SOURCE: VolumePolynomials/MatrixGraphFromHyperbolicity.lean -/
section


@[expose] public section
set_option autoImplicit false

/-!
# Connectivity from one positive direction

A symmetric matrix with nonnegative off-diagonal entries, a positive vector
whose image is positive, and the reverse Cauchy--Schwarz inequality has a
connected positive-entry graph. A disconnected component would give two
orthogonal vectors with strictly positive quadratic values. This permits the
diagonal Brunn--Minkowski case to supply connectivity without a separate
polytope face-graph theorem.
-/

noncomputable section
open Finset Matrix
open scoped BigOperators

namespace VolumePolynomials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_positive_graph_connected_of_reverse_cauchy_schwarz
    (B : Matrix ι ι ℝ) (hsym : ∀ i j, B i j = B j i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ B i j)
    (h : ι → ℝ) (hpos : ∀ i, 0 < h i) (himage : ∀ i, 0 < (B *ᵥ h) i)
    (hrev : ∀ x y : ι → ℝ, 0 ≤ dotProduct y (B *ᵥ y) →
      dotProduct x (B *ᵥ x) * dotProduct y (B *ᵥ y) ≤ dotProduct x (B *ᵥ y) ^ 2) :
    ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge B) i j := by
  first
  | classical
    intro a b
    by_contra hab
    let S : Set ι := {i | Relation.ReflTransGen (MatrixPositiveEdge B) a i}
    have ha : a ∈ S := Relation.ReflTransGen.refl
    have hb : b ∉ S := hab
    have hcross : ∀ i ∈ S, ∀ j ∉ S, B i j = 0 := by
      intro i hi j hj
      have hij : i ≠ j := by rintro rfl; exact hj hi
      apply le_antisymm _ (hoff i j hij)
      by_contra hnot
      have hposij : 0 < B i j := lt_of_not_ge hnot
      exact hj (Relation.ReflTransGen.tail hi ⟨hij, hposij⟩)
    have hcross' : ∀ i ∉ S, ∀ j ∈ S, B i j = 0 := by
      intro i hi j hj
      rw [hsym i j]
      exact hcross j hj i hi
    let x : ι → ℝ := fun i => if i ∈ S then h i else 0
    let y : ι → ℝ := fun i => if i ∈ S then 0 else h i
    have hx : ∀ i, (B *ᵥ x) i = if i ∈ S then (B *ᵥ h) i else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, if_pos, if_true]
        apply sum_congr rfl
        intro j _
        by_cases hj : j ∈ S
        · simp only [x, hj, if_pos, if_true]
        · simp only [x, hj, if_neg, if_false, mul_zero, hcross i hi j hj, zero_mul]
      · simp only [hi, if_neg, if_false]
        apply sum_eq_zero
        intro j _
        by_cases hj : j ∈ S
        · simp only [x, hj, if_pos, if_true, hcross' i hi j hj, zero_mul]
        · simp only [x, hj, if_neg, if_false, mul_zero]
    have hy : ∀ i, (B *ᵥ y) i = if i ∈ S then 0 else (B *ᵥ h) i := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, if_pos, if_true]
        apply sum_eq_zero
        intro j _
        by_cases hj : j ∈ S
        · simp only [y, hj, if_pos, if_true, mul_zero]
        · simp only [y, hj, if_neg, if_false, hcross i hi j hj, zero_mul]
      · simp only [hi, if_neg, if_false]
        apply sum_congr rfl
        intro j _
        by_cases hj : j ∈ S
        · simp only [y, hj, if_pos, if_true, mul_zero, hcross' i hi j hj, zero_mul]
        · simp only [y, hj, if_neg, if_false]
    have hxx : 0 < dotProduct x (B *ᵥ x) := by
      have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ x i * (B *ᵥ x) i := by
        intro i _
        rw [hx]
        by_cases hi : i ∈ S
        · simpa only [x, hi, if_pos, if_true] using (mul_pos (hpos i) (himage i)).le
        · simp only [x, hi, if_neg, if_false, mul_zero, le_refl]
      exact (sum_pos_iff_of_nonneg hn).mpr ⟨a, mem_univ a, by
        simpa only [x, ha, if_pos, if_true, hx] using mul_pos (hpos a) (himage a)⟩
    have hyy : 0 < dotProduct y (B *ᵥ y) := by
      have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ y i * (B *ᵥ y) i := by
        intro i _
        rw [hy]
        by_cases hi : i ∈ S
        · simp only [y, hi, if_pos, if_true, mul_zero, le_refl]
        · simpa only [y, hi, if_neg, if_false] using (mul_pos (hpos i) (himage i)).le
      exact (sum_pos_iff_of_nonneg hn).mpr ⟨b, mem_univ b, by
        simpa only [y, hb, if_neg, if_false, hy] using mul_pos (hpos b) (himage b)⟩
    have hxy : dotProduct x (B *ᵥ y) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [hy]
      by_cases hi : i ∈ S <;> simp only [x, hi, if_pos, if_true, if_neg, if_false, zero_mul, mul_zero]
    have he := hrev x y hyy.le
    rw [hxy, zero_pow (by decide : 2 ≠ 0)] at he
    exact (not_le_of_gt (mul_pos hxx hyy)) he

/-- A positive lower comparison on off-diagonal entries transfers every
positive path. Only this direction of comparison is required. -/
theorem matrix_positive_graph_connected_of_dominates
    (A B : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c)
    (hdom : ∀ i j, i ≠ j → c * B i j ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge B) i j) :
    ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge A) i j := by
  first
  | intro i j
    exact Relation.ReflTransGen.mono
      (fun a b hab => ⟨hab.1, (mul_pos hc hab.2).trans_le (hdom a b hab.1)⟩) i j (hconn i j)

end VolumePolynomials
end -- closes the original EOF section from source line 21
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/MatrixGraphFromHyperbolicity.lean -/

/- BEGIN SOURCE: VolumePolynomials/MixedSupportConnectivity.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Connectivity of the genuine mixed-support operator

Every cone background contains a positive scalar multiple of the reference
in the Minkowski sense. Expanding the actual multilinear extension gives a
positive lower comparison with the diagonal-background matrix. The latter
has positive image on the reference heights, and Brunn--Minkowski supplies
its one-positive-direction inequality. Thus the positive-entry graph is
connected without a separately assumed facet-adjacency theorem.
-/

noncomputable section
open Set MeasureTheory Module Matrix LinearMap
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {m n : ℕ}

theorem facetFrameFactor_pos (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    0 < facetFrameFactor l v hv := by
  first
  | letI : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
    letI : Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
      kernelMeasure_isAddHaarMeasure l
    change 0 < (LinearFrame.volumeFactor (LinearFrame.continuousEquiv l v hv) : ℝ)
    exact_mod_cast LinearFrame.volumeFactor_pos (LinearFrame.continuousEquiv l v hv)

theorem diagonal_mixedSupportMatrix_image_pos
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 2)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) (i : Fin m) :
    0 < (mixedSupportMatrix volume l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀) *ᵥ h₀) i := by
  first
  | have href : h₀ ∈ typeCone l h₀ hp hc := mem_typeRegion_self l h₀ hg hp
    have hkdim : finrank ℝ (LinearMap.ker (l i).toLinearMap) = n + 1 := by
      have he := LinearFrame.finrank_kernel_add_one (l i) (v i) (hv i)
      rw [hdim] at he
      omega
    let Q := kernelBody (bodyAtHeight l h₀ hp hc h₀) (l i) (v i) (hv i)
    have hQint : (interior (Q : Set (LinearMap.ker (l i).toLinearMap))).Nonempty :=
      kernelBody_bodyAtHeight_interior_nonempty l h₀ hg hp hc hf href i (v i) (hv i)
    have hQpos : 0 < (kernelMeasure (l i)).real (Q : Set _) := by
      exact ENNReal.toReal_pos
        (Measure.measure_pos_of_nonempty_interior (kernelMeasure (l i)) hQint).ne'
        (Q.isCompact.measure_ne_top (μ := kernelMeasure (l i)))
    have hlow : 0 < facetMixedValue l h₀ hp hc (fun _ : Fin n => h₀) h₀ i (v i) (hv i) := by
      unfold facetMixedValue
      rw [MultilinearDiagonal.cons_const, mixedVolume_diagonal (kernelMeasure (l i)) hkdim]
      exact hQpos
    have he := mixedSupportForm_coordinate_facet l h₀ hg hp hc hf hn hray
      (fun _ : Fin n => h₀) (fun _ => href) v hv i href
    have hprod : 0 < facetFrameFactor (l i) (v i) (hv i) *
        facetMixedValue l h₀ hp hc (fun _ : Fin n => h₀) h₀ i (v i) (hv i) :=
      mul_pos (facetFrameFactor_pos (l i) (v i) (hv i)) hlow
    rw [← he, mixedSupportForm_eq_dotProduct, single_one_dotProduct] at hprod
    exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))).mp hprod

theorem exists_positive_mixedSupportMatrix_domination
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 2)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, i ≠ j →
      c * mixedSupportMatrix volume l h₀ hg hp hc
        (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀) i j ≤
      mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc H) i j := by
  first
  | let C := typeCone l h₀ hp hc
    have href : h₀ ∈ C := mem_typeRegion_self l h₀ hg hp
    obtain ⟨ε, hε, hG⟩ := OpenConeExtension.exists_pos_sub_all C
      (typeCone_isOpen l h₀ hp hc) H hH h₀
    let G : Fin n → Fin m → ℝ := fun k => H k - ε • h₀
    have hscale : ε • h₀ ∈ C := C.smul_mem hε href
    refine ⟨ε ^ n, pow_pos hε n, ?_⟩
    intro i j hij
    let F := ((supportMultilinearVolume volume l h₀ hg hp hc (n + 2)).curryLeft
      (Pi.single i 1)).curryLeft (Pi.single j 1)
    have hF (L : Fin n → Fin m → ℝ) (hL : ∀ k, L k ∈ C) :
        F L = mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc L) i j := by
      exact congrArg (fun B : LinearMap.BilinForm ℝ (Fin m → ℝ) => B (Pi.single i 1) (Pi.single j 1))
        (supportMultilinearVolume_firstTwoForm volume l h₀ hg hp hc L hL)
    have hFnonneg (L : Fin n → Fin m → ℝ) (hL : ∀ k, L k ∈ C) : 0 ≤ F L := by
      rw [hF L hL]
      exact mixedSupportMatrix_offdiag_nonnegative l h₀ hg hp hc hf hn hray
        L hL hdim v hv i j hij
    have hdecomp : H = (fun _ : Fin n => ε • h₀) + G := by
      funext k
      change H k = ε • h₀ + (H k - ε • h₀)
      abel
    have hterm (s : Finset (Fin n)) :
        0 ≤ F (s.piecewise (fun _ => ε • h₀) G) := by
      apply hFnonneg
      intro k
      by_cases hk : k ∈ s
      · simpa only [Finset.piecewise, hk, if_true] using hscale
      · simpa only [Finset.piecewise, hk, if_false, G] using hG k
    have hsingle : F (fun _ : Fin n => ε • h₀) ≤ F H := by
      rw [hdecomp, F.map_add_univ]
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun s : Finset (Fin n) => F (s.piecewise (fun _ => ε • h₀) G))
        (fun s _ => hterm s) (Finset.mem_univ (Finset.univ : Finset (Fin n)))
      simpa only [Finset.piecewise_univ] using h
    have hhom : F (fun _ : Fin n => ε • h₀) = ε ^ n * F (fun _ => h₀) := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        F.map_smul_univ (fun _ : Fin n => ε) (fun _ => h₀)
    rw [hhom, hF H hH, hF (fun _ => h₀) (fun _ => href)] at hsingle
    exact hsingle

/-- Positive-entry connectivity for the actual mixed-support matrix, with
every geometric and Brunn--Minkowski input discharged. -/
theorem mixedSupportMatrix_positive_graph_connected
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 2)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) :
    ∀ i j, Relation.ReflTransGen
      (MatrixPositiveEdge (mixedSupportMatrix volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc H))) i j := by
  first
  | let B := mixedSupportMatrix volume l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
    have href : h₀ ∈ typeCone l h₀ hp hc := mem_typeRegion_self l h₀ hg hp
    have hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge B) i j := by
      apply matrix_positive_graph_connected_of_reverse_cauchy_schwarz B
        (mixedSupportMatrix_symmetric volume l h₀ hg hp hc _)
        (mixedSupportMatrix_offdiag_nonnegative l h₀ hg hp hc hf hn hray
          (fun _ : Fin n => h₀) (fun _ => href) hdim v hv) h₀ hp
        (diagonal_mixedSupportMatrix_image_pos l h₀ hg hp hc hf hn hray hdim v hv)
      intro x y hy
      have hy' : 0 ≤ mixedSupportForm volume l h₀ hg hp hc
          (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀) y y := by
        simpa only [mixedSupportForm_eq_dotProduct] using hy
      have he := diagonal_mixedSupportForm_reverse_cauchy_schwarz
        volume l h₀ hg hp hc hdim x y hy'
      simpa only [mixedSupportForm_eq_dotProduct] using he
    obtain ⟨c, hcpos, hdom⟩ := exists_positive_mixedSupportMatrix_domination
      l h₀ hg hp hc hf hn hray hdim H hH v hv
    exact matrix_positive_graph_connected_of_dominates _ B hcpos hdom hconn

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 20
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/MixedSupportConnectivity.lean -/

/- BEGIN SOURCE: VolumePolynomials/FacetMixedForms.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Actual lower-dimensional mixed forms in fixed facet coordinates

Each kernel facet map is Minkowski additive on the genuine upper support
cone. Its actual mixed volumes therefore have finite multilinear extensions
on the same real height space. Their positivity and symmetry are proved
from the genuine kernel bodies; no lower-dimensional inequality is assumed
in these constructions.
-/

noncomputable section
open Set MeasureTheory Module LinearMap
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {m : ℕ}

def facetHeightValue
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) : ℝ :=
  mixedVolume (kernelMeasure (l i))
    (fun j => kernelBody (bodyAtHeight l h₀ hp hc (H j)) (l i) v hv)

theorem facetBody_tuple_update
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (j : Fin n) (a : Fin m → ℝ) :
    (fun k => kernelBody (bodyAtHeight l h₀ hp hc (Function.update H j a k)) (l i) v hv) =
      Function.update (fun k => kernelBody (bodyAtHeight l h₀ hp hc (H k)) (l i) v hv) j
        (kernelBody (bodyAtHeight l h₀ hp hc a) (l i) v hv) := by
  first
  | funext k
    by_cases hkj : k = j <;> simp [hkj]

theorem facetHeightValue_isMultilinearOnCone
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) (n : ℕ) :
    OpenConeModuleExtension.IsMultilinearOnCone (typeCone l h₀ hp hc)
      (facetHeightValue l h₀ hp hc i v hv (n := n)) where
  add H hH j a ha b hb := by
    first
    | simp only [facetHeightValue, facetBody_tuple_update]
      rw [bodyAtHeight_add l h₀ hp hc ha hb, kernelBody_add, mixedVolume_add]
  smul H hH j r hr a ha := by
    first
    | simp only [facetHeightValue, facetBody_tuple_update]
      rw [bodyAtHeight_smul l h₀ hp hc ha hr, kernelBody_smul _ _ _ _ hr,
        mixedVolume_smul (kernelMeasure (l i)) _ _ _ hr.le]
      rfl

def facetMultilinearVolume
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) (n : ℕ) :
    MultilinearMap ℝ (fun _ : Fin n => Fin m → ℝ) ℝ :=
  OpenConeModuleExtension.multilinearExtension (typeCone l h₀ hp hc)
    (typeCone_isOpen l h₀ hp hc) (typeCone_nonempty l h₀ hg hp hc)
    (facetHeightValue l h₀ hp hc i v hv)
    (facetHeightValue_isMultilinearOnCone l h₀ hp hc i v hv n)

theorem facetMultilinearVolume_eq
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc) :
    facetMultilinearVolume l h₀ hg hp hc i v hv n H =
      mixedVolume (kernelMeasure (l i))
        (fun j => kernelBody (bodyAtHeight l h₀ hp hc (H j)) (l i) v hv) :=
  OpenConeModuleExtension.multilinearExtension_eq _ _ _ _ _ H hH

theorem facetMultilinearVolume_nonnegative
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc) :
    0 ≤ facetMultilinearVolume l h₀ hg hp hc i v hv n H := by
  first
  | rw [facetMultilinearVolume_eq l h₀ hg hp hc i v hv H hH]
    exact mixedVolume_nonnegative _ _

theorem facetMultilinearVolume_positive
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀)
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (hdim : finrank ℝ E = n + 1)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc) :
    0 < facetMultilinearVolume l h₀ hg hp hc i v hv n H := by
  first
  | have href : h₀ ∈ typeCone l h₀ hp hc := mem_typeRegion_self l h₀ hg hp
    have hkdim : finrank ℝ (LinearMap.ker (l i).toLinearMap) = n := by
      first
      | have he := LinearFrame.finrank_kernel_add_one (l i) v hv
        rw [hdim] at he
        omega
    apply OpenConeModuleExtension.positive_of_nonnegative_on_cone
      (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
      (facetMultilinearVolume l h₀ hg hp hc i v hv n)
      (facetMultilinearVolume_nonnegative l h₀ hg hp hc i v hv) href _ H hH
    rw [facetMultilinearVolume_eq l h₀ hg hp hc i v hv _ (fun _ => href),
      mixedVolume_diagonal (kernelMeasure (l i)) hkdim]
    let Q := kernelBody (bodyAtHeight l h₀ hp hc h₀) (l i) v hv
    have hQint : (interior (Q : Set (LinearMap.ker (l i).toLinearMap))).Nonempty :=
      kernelBody_bodyAtHeight_interior_nonempty l h₀ hg hp hc hf href i v hv
    exact ENNReal.toReal_pos
      (Measure.measure_pos_of_nonempty_interior (kernelMeasure (l i)) hQint).ne'
      (Q.isCompact.measure_ne_top (μ := kernelMeasure (l i)))

theorem facetMultilinearVolume_reindex
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (e : Equiv.Perm (Fin n)) :
    facetMultilinearVolume l h₀ hg hp hc i v hv n (fun j => H (e j)) =
      facetMultilinearVolume l h₀ hg hp hc i v hv n H := by
  first
  | let F := facetMultilinearVolume l h₀ hg hp hc i v hv n
    have he : F.domDomCongr e = F := by
      first
      | apply OpenConeModuleExtension.multilinearMap_ext_of_eq_on_cone
          (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
          (typeCone_nonempty l h₀ hg hp hc)
        intro x hx
        change facetMultilinearVolume l h₀ hg hp hc i v hv n (fun j => x (e j)) = _
        rw [facetMultilinearVolume_eq l h₀ hg hp hc i v hv _ (fun j => hx (e j)),
          facetMultilinearVolume_eq l h₀ hg hp hc i v hv _ hx]
        exact mixedVolume_reindex (kernelMeasure (l i))
          (fun j : Fin n => kernelBody (bodyAtHeight l h₀ hp hc (x j)) (l i) v hv) e
    exact congrArg (fun G : MultilinearMap ℝ (fun _ : Fin n => Fin m → ℝ) ℝ => G H) he

def facetMixedForm
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) : LinearMap.BilinForm ℝ (Fin m → ℝ) :=
  firstTwoForm (facetMultilinearVolume l h₀ hg hp hc i v hv (n + 2)) H

theorem facetMixedForm_eq
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {x y : Fin m → ℝ} (hx : x ∈ typeCone l h₀ hp hc) (hy : y ∈ typeCone l h₀ hp hc) :
    facetMixedForm l h₀ hg hp hc i v hv H x y =
      mixedVolume (kernelMeasure (l i))
        (Fin.cons (kernelBody (bodyAtHeight l h₀ hp hc x) (l i) v hv)
          (Fin.cons (kernelBody (bodyAtHeight l h₀ hp hc y) (l i) v hv)
            (fun j => kernelBody (bodyAtHeight l h₀ hp hc (H j)) (l i) v hv))) := by
  first
  | change facetMultilinearVolume l h₀ hg hp hc i v hv _ (Fin.cons x (Fin.cons y H)) = _
    rw [facetMultilinearVolume_eq l h₀ hg hp hc i v hv _
      (fun j => Fin.cases hx (fun k => Fin.cases hy hH k) j)]
    apply congrArg (mixedVolume (kernelMeasure (l i)))
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j

theorem facetMixedForm_symmetric
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (x y : Fin m → ℝ) :
    facetMixedForm l h₀ hg hp hc i v hv H x y =
      facetMixedForm l h₀ hg hp hc i v hv H y x := by
  first
  | have he := facetMultilinearVolume_reindex l h₀ hg hp hc i v hv
      (Fin.cons x (Fin.cons y H)) (Equiv.swap (0 : Fin (n + 2)) 1)
    change facetMultilinearVolume l h₀ hg hp hc i v hv _
      ((Matrix.vecCons x (Matrix.vecCons y H)) ∘ Equiv.swap 0 1) = _ at he
    rw [Matrix.cons_cons_comp_swap_zero_one] at he
    exact he.symm

theorem facetMixedForm_positive
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀)
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (hdim : finrank ℝ E = n + 3)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {x y : Fin m → ℝ} (hx : x ∈ typeCone l h₀ hp hc) (hy : y ∈ typeCone l h₀ hp hc) :
    0 < facetMixedForm l h₀ hg hp hc i v hv H x y :=
  facetMultilinearVolume_positive l h₀ hg hp hc hf i v hv hdim
    (Fin.cons x (Fin.cons y H)) (fun j => Fin.cases hx (fun k => Fin.cases hy hH k) j)

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FacetMixedForms.lean -/

/- BEGIN SOURCE: VolumePolynomials/FacetBochnerIdentity.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The exact facet identities for the mixed-support Bochner argument

The fixed background begins with one genuine support vector `h`. Symmetry
of actual mixed volume moves that argument into the support slot of the
first-variation formula. Extending the resulting identity from the open
support cone gives a bilinear identity on every real height direction.
The coordinate form of the same formula identifies each actual matrix row.
-/

noncomputable section
open Set MeasureTheory Module Matrix LinearMap
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {m n : ℕ}

theorem facetMixedValue_cons_eq
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (i : Fin m) (v : E) (hv : l i v = 1)
    {x h : Fin m → ℝ} (hx : x ∈ typeCone l h₀ hp hc) (hh : h ∈ typeCone l h₀ hp hc) :
    facetMixedValue l h₀ hp hc (Fin.cons h H) x i v hv =
      facetMixedForm l h₀ hg hp hc i v hv H x h := by
  first
  | rw [facetMixedForm_eq l h₀ hg hp hc i v hv H hH hx hh]
    unfold facetMixedValue
    congr 1
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j

theorem mixedSupportForm_row_facetMixedForm
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) (i : Fin m) (x : Fin m → ℝ) :
    ((n + 3 : ℕ) : ℝ) * mixedSupportForm volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc (Fin.cons h H)) (Pi.single i 1) x =
      facetFrameFactor (l i) (v i) (hv i) * facetMixedForm l h₀ hg hp hc i (v i) (hv i) H x h := by
  first
  | have hon (y : Fin m → ℝ) (hy : y ∈ typeCone l h₀ hp hc) :
        ((n + 3 : ℕ) : ℝ) * mixedSupportForm volume l h₀ hg hp hc
          (coneTuple l h₀ hp hc (Fin.cons h H)) (Pi.single i 1) y =
        facetFrameFactor (l i) (v i) (hv i) * facetMixedForm l h₀ hg hp hc i (v i) (hv i) H y h := by
      first
      | have he := mixedSupportForm_coordinate_facet l h₀ hg hp hc hf hn hray
          (Fin.cons h H) (fun j => Fin.cases hh hH j) v hv i hy
        rw [facetMixedValue_cons_eq l h₀ hg hp hc H hH i (v i) (hv i) hy hh] at he
        exact he
    obtain ⟨a, ha, b, hb, rfl⟩ := OpenConeExtension.exists_difference
      (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
      (typeCone_nonempty l h₀ hg hp hc) x
    rw [LinearMap.BilinForm.sub_right, LinearMap.BilinForm.sub_left, mul_sub, mul_sub, hon a ha, hon b hb]

theorem mixedSupportMatrix_row_facetMixedForm
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) (i : Fin m) (x : Fin m → ℝ) :
    ((n + 3 : ℕ) : ℝ) *
        (mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H)) *ᵥ x) i =
      facetFrameFactor (l i) (v i) (hv i) * facetMixedForm l h₀ hg hp hc i (v i) (hv i) H x h := by
  first
  | simpa only [mixedSupportForm_eq_dotProduct, single_one_dotProduct] using
      mixedSupportForm_row_facetMixedForm l h₀ hg hp hc hf hn hray H hH hh v hv i x

theorem mixedSupportForm_facet_bilinear_identity
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) (x y : Fin m → ℝ) :
    ((n + 3 : ℕ) : ℝ) * mixedSupportForm volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc (Fin.cons h H)) x y =
      ∑ i, facetFrameFactor (l i) (v i) (hv i) * h i *
        facetMixedForm l h₀ hg hp hc i (v i) (hv i) H x y := by
  first
  | let B := mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H))
    let L : Fin m → LinearMap.BilinForm ℝ (Fin m → ℝ) :=
      fun i => facetMixedForm l h₀ hg hp hc i (v i) (hv i) H
    let α : Fin m → ℝ := fun i => facetFrameFactor (l i) (v i) (hv i)
    have heq : (((n + 3 : ℕ) : ℝ) • B) = ∑ i, (α i * h i) • L i := by
      first
      | apply bilinear_ext_of_eq_on_cone (typeCone l h₀ hp hc)
          (typeCone_isOpen l h₀ hp hc) (typeCone_nonempty l h₀ hg hp hc)
        intro a ha b hb
        change ((n + 3 : ℕ) : ℝ) * B a b = _
        have hF : MultilinearDiagonal.PermutationSymmetric
            (supportMultilinearVolume volume l h₀ hg hp hc (n + 3)) :=
          supportMultilinearVolume_reindex volume l h₀ hg hp hc
        have hrotate := hF.rotate_first_three a b h H
        have hfirst := supportMultilinearVolume_firstTwoForm volume l h₀ hg hp hc
          (Fin.cons h H) (fun j => Fin.cases hh hH j)
        have hsecond := supportMultilinearVolume_firstTwoForm volume l h₀ hg hp hc
          (Fin.cons b H) (fun j => Fin.cases hb hH j)
        have hswap : B a b = mixedSupportForm volume l h₀ hg hp hc
            (coneTuple l h₀ hp hc (Fin.cons b H)) h a := by
          dsimp only [B]
          unfold coneTuple
          rw [← hfirst, ← hsecond]
          exact hrotate
        rw [hswap, mixedSupportForm_facet_on_cone l h₀ hg hp hc hf hn hray
          (Fin.cons b H) (fun j => Fin.cases hb hH j) v hv hh ha]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [facetMixedValue_cons_eq l h₀ hg hp hc H hH i (v i) (hv i) ha hb]
    have he := congrArg (fun G : LinearMap.BilinForm ℝ (Fin m → ℝ) => G x y) heq
    simpa only [B, L, α, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using he

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 17
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FacetBochnerIdentity.lean -/

/- BEGIN SOURCE: VolumePolynomials/FiniteBochner.lean -/
section

@[expose] public section
set_option autoImplicit false
noncomputable section

/-!
# The finite-dimensional Bochner reduction

This is the spectral step in the polytope proof of Alexandrov–Fenchel. All
operator hypotheses are explicit; a geometric application must prove them for
its actual mixed-volume operator. No geometric theorem is asserted here.
-/

namespace VolumePolynomials

open LinearMap Module
open scoped BigOperators RealInnerProductSpace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The Bochner inequality and a simple maximal eigenvalue one imply that the
quadratic form is nonpositive on the ordinary orthogonal complement of its
one-eigenvector. This uses Mathlib's full finite-dimensional spectral theorem. -/
theorem finite_bochner_nonpos_orthogonal (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    (e : E)
    (hmax : ∀ (r : ℝ) (v : E), v ≠ 0 → T v = r • v → r ≤ 1)
    (hsimple : ∀ v : E, T v = v → ∃ c : ℝ, v = c • e)
    (hbochner : ∀ v : E, ⟪T v, v⟫_ℝ ≤ ⟪T v, T v⟫_ℝ)
    (x : E) (hxe : ⟪x, e⟫_ℝ = 0) : ⟪T x, x⟫_ℝ ≤ 0 := by
  first
  | classical
    let b := hT.eigenvectorBasis (n := finrank ℝ E) rfl
    let ev := hT.eigenvalues (n := finrank ℝ E) rfl
    have heig : ∀ i, T (b i) = ev i • b i := hT.apply_eigenvectorBasis rfl
    have hle : ∀ i, ev i ≤ 1 := fun i =>
      hmax (ev i) (b i) (b.toBasis.ne_zero i) (heig i)
    have hsq : ∀ i, ev i ≤ (ev i) ^ 2 := by
      first
      | intro i
        have h := hbochner (b i)
        simp only [heig, real_inner_smul_left, real_inner_smul_right] at h
        simpa only [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one,
          pow_two] using h
    have hterm : ∀ i, ev i * (b.repr x i) ^ 2 ≤ 0 := by
      first
      | intro i
        by_cases hi : ev i ≤ 0
        · exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
        · have hpos : 0 < ev i := lt_of_not_ge hi
          have hge : 1 ≤ ev i := by
            by_contra h
            have hp := mul_pos hpos (sub_pos.mpr (lt_of_not_ge h))
            nlinarith [hsq i]
          have heq : ev i = 1 := le_antisymm (hle i) hge
          obtain ⟨c, hc⟩ := hsimple (b i) (by rw [heig, heq, one_smul])
          have hcoord : b.repr x i = 0 := by
            rw [b.repr_apply_apply, hc, real_inner_smul_left,
              real_inner_comm x e, hxe, mul_zero]
          simp only [hcoord, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
    have hquad : ⟪T x, x⟫_ℝ = ∑ i, ev i * (b.repr x i) ^ 2 := by
      first
      | rw [← b.sum_inner_mul_inner (T x) x]
        apply Finset.sum_congr rfl
        intro i _
        rw [hT x (b i), heig, real_inner_smul_right,
          real_inner_comm (b i) x, b.repr_apply_apply]
        ring
    rw [hquad]
    exact Finset.sum_nonpos (fun i _ => hterm i)

/-- The finite Bochner hypotheses imply the full reverse Cauchy–Schwarz
inequality for the associated bilinear form, including its null boundary. -/
theorem finite_bochner_reverse_cauchy_schwarz (T : E →ₗ[ℝ] E)
    (hT : T.IsSymmetric) (e : E) (he : T e = e)
    (hmax : ∀ (r : ℝ) (v : E), v ≠ 0 → T v = r • v → r ≤ 1)
    (hsimple : ∀ v : E, T v = v → ∃ c : ℝ, v = c • e)
    (hbochner : ∀ v : E, ⟪T v, v⟫_ℝ ≤ ⟪T v, T v⟫_ℝ)
    (x y : E) (hy : 0 ≤ ⟪T y, y⟫_ℝ) :
    ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ ≤ ⟪T x, y⟫_ℝ ^ 2 := by
  first
  | let B : LinearMap.BilinForm ℝ E := LinearMap.comp (innerₗ E) T
    have hB : ∀ v w, B v w = B w v := by
      first
      | intro v w
        change ⟪T v, w⟫_ℝ = ⟪T w, v⟫_ℝ
        rw [hT v w, real_inner_comm (T w) v]
    have hperp : ∀ v, B v e = 0 → B v v ≤ 0 := by
      first
      | intro v hv
        change ⟪T v, e⟫_ℝ = 0 at hv
        rw [hT v e, he] at hv
        exact finite_bochner_nonpos_orthogonal T hT e hmax hsimple hbochner v hv
    exact bilinear_reverse_cauchy_schwarz B hB e hperp x y hy

end VolumePolynomials
end -- closes the original EOF section from source line 7
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FiniteBochner.lean -/

/- BEGIN SOURCE: VolumePolynomials/MatrixPositiveEigenvector.lean -/
section

@[expose] public section
noncomputable section

/-!
# Normalizing a positive eigenvector

Diagonal conjugation reduces the maximum principle for an operator with a
strictly positive fixed vector to the row-sum-one case. Diagonal entries may
have either sign, as they do for mixed-volume operators.
-/

namespace VolumePolynomials
open Finset Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def positiveConjugate (A : Matrix ι ι ℝ) (h : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => A i j * h j / h i

theorem positiveConjugate_row_sum (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) (hfix : A *ᵥ h = h) :
    ∀ i, ∑ j, positiveConjugate A h i j = 1 := by
  first
  | intro i
    simp only [positiveConjugate, ← sum_div]
    change (A *ᵥ h) i / h i = 1
    rw [hfix, div_self (hpos i).ne']

theorem positiveConjugate_offdiag (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) :
    ∀ i j, i ≠ j → 0 ≤ positiveConjugate A h i j := by
  first
  | intro i j hij
    exact div_nonneg (mul_nonneg (hoff i j hij) (hpos j).le) (hpos i).le

theorem positiveConjugate_positiveEdge_iff (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) (i j : ι) :
    MatrixPositiveEdge (positiveConjugate A h) i j ↔ MatrixPositiveEdge A i j := by
  first
  | simp only [MatrixPositiveEdge, positiveConjugate,
      div_pos_iff_of_pos_right (hpos i), mul_pos_iff_of_pos_right (hpos j)]

theorem positiveConjugate_mulVec (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hne : ∀ i, h i ≠ 0) (x : ι → ℝ) (i : ι) :
    (positiveConjugate A h *ᵥ (fun j => x j / h j)) i = (A *ᵥ x) i / h i := by
  first
  | change (∑ j, (A i j * h j / h i) * (x j / h j)) =
      (∑ j, A i j * x j) / h i
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    field_simp [hne i, hne j]

/-- A positive fixed vector bounds every real eigenvalue by one. -/
theorem matrix_eigenvalue_le_one_of_positive_fixed (A : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) (hfix : A *ᵥ h = h)
    (r : ℝ) (x : ι → ℝ) (hx : x ≠ 0) (heig : A *ᵥ x = r • x) : r ≤ 1 := by
  first
  | let y : ι → ℝ := fun i => x i / h i
    have hy : y ≠ 0 := by
      intro hyzero
      apply hx
      funext i
      have hi : x i / h i = 0 := congrFun hyzero i
      exact (div_eq_zero_iff).mp hi |>.resolve_right (hpos i).ne'
    have hyeig : positiveConjugate A h *ᵥ y = r • y := by
      funext i
      rw [positiveConjugate_mulVec A h (fun j => (hpos j).ne'), heig]
      change (r * x i) / h i = r * (x i / h i)
      exact mul_div_assoc _ _ _
    exact matrix_eigenvalue_le_one (positiveConjugate A h)
      (positiveConjugate_offdiag A h hpos hoff)
      (positiveConjugate_row_sum A h hpos hfix) r y hy hyeig

/-- Positive-entry connectivity makes the fixed space exactly the span of the
positive fixed vector. -/
theorem matrix_fixed_eq_smul_positive [Nonempty ι] (A : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge A) i j)
    (h : ι → ℝ) (hpos : ∀ i, 0 < h i) (hfix : A *ᵥ h = h)
    (x : ι → ℝ) (hx : A *ᵥ x = x) : ∃ c : ℝ, x = c • h := by
  first
  | let y : ι → ℝ := fun i => x i / h i
    have hyfix : positiveConjugate A h *ᵥ y = y := by
      funext i
      rw [positiveConjugate_mulVec A h (fun j => (hpos j).ne'), hx]
    have hc : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge (positiveConjugate A h)) i j := by
      intro i j
      exact Relation.ReflTransGen.mono
        (fun a b hab => (positiveConjugate_positiveEdge_iff A h hpos a b).mpr hab)
        i j (hconn i j)
    obtain ⟨c, hc⟩ := matrix_fixed_eq_constant (positiveConjugate A h)
      (positiveConjugate_offdiag A h hpos hoff)
      (positiveConjugate_row_sum A h hpos hfix) hc y hyfix
    refine ⟨c, funext fun i => ?_⟩
    have hi : x i / h i = c := congrFun hc i
    exact (div_eq_iff (hpos i).ne').mp hi

end VolumePolynomials
end -- closes the original EOF section from source line 6
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/MatrixPositiveEigenvector.lean -/

/- BEGIN SOURCE: VolumePolynomials/WeightedMatrixBochner.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# The weighted matrix form of the finite Bochner argument

For a symmetric matrix `M`, a positive vector `h` with positive `M h`
determines positive weights `mᵢ = (M h)ᵢ / hᵢ`. Conjugation by their square
roots turns the weighted operator into an ordinary symmetric Euclidean
operator. The maximum principle and the finite-dimensional spectral
theorem then give the full reverse Cauchy--Schwarz inequality.
-/

open Matrix Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace

namespace VolumePolynomials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def matrixForm (M : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, (M *ᵥ x) i * y i

theorem euclidean_matrix_inner (M : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = matrixForm M x.ofLp y.ofLp := by
  first
  | simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, dotProduct, Pi.star_apply, star_trivial, matrixForm]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- A matrix version of the already proved Euclidean Bochner reduction.
The positive-entry graph may have arbitrary diagonal entries. -/
theorem matrix_bochner_reverse_cauchy_schwarz
    (M : Matrix ι ι ℝ) (hsym : ∀ i j, M i j = M j i)
    (h : ι → ℝ) (hpos : ∀ i, 0 < h i) (hfix : M *ᵥ h = h)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge M) i j)
    (hbochner : ∀ x : ι → ℝ,
      matrixForm M x x ≤ ∑ i, (M *ᵥ x) i ^ 2)
    (x y : ι → ℝ) (hy : 0 ≤ matrixForm M y y) :
    matrixForm M x x * matrixForm M y y ≤ matrixForm M x y ^ 2 := by
  first
  | cases isEmpty_or_nonempty ι with
    | inl hi =>
        letI := hi
        simp [matrixForm]
    | inr hi =>
        letI := hi
        let T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := M.toEuclideanLin
        let e : EuclideanSpace ℝ ι := WithLp.toLp 2 h
        have hT : T.IsSymmetric := by
          apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
          ext i j
          simpa only [Matrix.conjTranspose_apply, star_trivial] using hsym j i
        have he : T e = e := by
          change WithLp.toLp 2 (M *ᵥ h) = WithLp.toLp 2 h
          rw [hfix]
        have hmax : ∀ (r : ℝ) (v : EuclideanSpace ℝ ι),
            v ≠ 0 → T v = r • v → r ≤ 1 := by
          intro r v hv heig
          have hv' : v.ofLp ≠ 0 := by
            intro hz
            apply hv
            apply WithLp.ofLp_injective
            exact hz
          have heig' : M *ᵥ v.ofLp = r • v.ofLp :=
            congrArg WithLp.ofLp heig
          exact matrix_eigenvalue_le_one_of_positive_fixed M hoff h hpos hfix r v.ofLp hv' heig'
        have hsimple : ∀ v : EuclideanSpace ℝ ι,
            T v = v → ∃ c : ℝ, v = c • e := by
          intro v hv
          have hv' : M *ᵥ v.ofLp = v.ofLp := congrArg WithLp.ofLp hv
          obtain ⟨c, hc⟩ := matrix_fixed_eq_smul_positive M hoff hconn h hpos hfix v.ofLp hv'
          exact ⟨c, WithLp.ofLp_injective 2 hc⟩
        have hbochner' : ∀ v : EuclideanSpace ℝ ι,
            ⟪T v, v⟫_ℝ ≤ ⟪T v, T v⟫_ℝ := by
          intro v
          rw [euclidean_matrix_inner]
          have hnorm : ⟪T v, T v⟫_ℝ = ∑ i, (M *ᵥ v.ofLp) i ^ 2 := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, T,
              Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct,
              Pi.star_apply, star_trivial, pow_two]
          rw [hnorm]
          exact hbochner v.ofLp
        have hresult := finite_bochner_reverse_cauchy_schwarz T hT e he hmax hsimple hbochner'
          (WithLp.toLp 2 x) (WithLp.toLp 2 y)
          (by simpa only [T, euclidean_matrix_inner, WithLp.ofLp_toLp] using hy)
        simpa only [T, euclidean_matrix_inner, WithLp.ofLp_toLp] using hresult

def sqrtConjugate (M : Matrix ι ι ℝ) (m : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => M i j / (Real.sqrt (m i) * Real.sqrt (m j))

def sqrtWeighted (m x : ι → ℝ) : ι → ℝ := fun i => Real.sqrt (m i) * x i

theorem sqrtConjugate_mulVec (M : Matrix ι ι ℝ) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (x : ι → ℝ) (i : ι) :
    (sqrtConjugate M m *ᵥ sqrtWeighted m x) i = (M *ᵥ x) i / Real.sqrt (m i) := by
  first
  | change (∑ j, M i j / (Real.sqrt (m i) * Real.sqrt (m j)) *
        (Real.sqrt (m j) * x j)) = (∑ j, M i j * x j) / Real.sqrt (m i)
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(Real.sqrt_pos.mpr (hm i)).ne', (Real.sqrt_pos.mpr (hm j)).ne']

theorem sqrtConjugate_form (M : Matrix ι ι ℝ) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (x y : ι → ℝ) :
    matrixForm (sqrtConjugate M m) (sqrtWeighted m x) (sqrtWeighted m y) =
      matrixForm M x y := by
  first
  | unfold matrixForm
    apply Finset.sum_congr rfl
    intro i _
    rw [sqrtConjugate_mulVec M m hm x i]
    dsimp only [sqrtWeighted]
    field_simp [(Real.sqrt_pos.mpr (hm i)).ne']

theorem sqrtConjugate_norm (M : Matrix ι ι ℝ) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (x : ι → ℝ) :
    (∑ i, (sqrtConjugate M m *ᵥ sqrtWeighted m x) i ^ 2) =
      ∑ i, (M *ᵥ x) i ^ 2 / m i := by
  first
  | apply Finset.sum_congr rfl
    intro i _
    rw [sqrtConjugate_mulVec M m hm x i, div_pow, Real.sq_sqrt (hm i).le]

/-- The weighted spectral criterion, with independently specified positive
weights and their actual eigenvector equation. -/
theorem weighted_matrix_reverse_cauchy_schwarz
    (M : Matrix ι ι ℝ) (hsym : ∀ i j, M i j = M j i)
    (m h : ι → ℝ) (hm : ∀ i, 0 < m i) (hh : ∀ i, 0 < h i)
    (hweighted : ∀ i, (M *ᵥ h) i = m i * h i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge M) i j)
    (hbochner : ∀ x : ι → ℝ,
      matrixForm M x x ≤ ∑ i, (M *ᵥ x) i ^ 2 / m i)
    (x y : ι → ℝ) (hy : 0 ≤ matrixForm M y y) :
    matrixForm M x x * matrixForm M y y ≤ matrixForm M x y ^ 2 := by
  first
  | let A := sqrtConjugate M m
    let e := sqrtWeighted m h
    have hA : ∀ i j, A i j = A j i := by
      intro i j
      dsimp only [A, sqrtConjugate]
      rw [hsym i j, mul_comm (Real.sqrt (m i))]
    have he : ∀ i, 0 < e i := fun i => mul_pos (Real.sqrt_pos.mpr (hm i)) (hh i)
    have hfix : A *ᵥ e = e := by
      funext i
      rw [sqrtConjugate_mulVec M m hm h i, hweighted i]
      change m i * h i / Real.sqrt (m i) = Real.sqrt (m i) * h i
      calc
        _ = Real.sqrt (m i) ^ 2 * h i / Real.sqrt (m i) :=
          congrArg (fun a : ℝ => a * h i / Real.sqrt (m i)) (Real.sq_sqrt (hm i).le).symm
        _ = _ := by
          field_simp [(Real.sqrt_pos.mpr (hm i)).ne']
    have hoffA : ∀ i j, i ≠ j → 0 ≤ A i j := by
      intro i j hij
      exact div_nonneg (hoff i j hij)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hedges : ∀ i j, MatrixPositiveEdge M i j → MatrixPositiveEdge A i j := by
      rintro i j ⟨hne, hpos⟩
      exact ⟨hne, div_pos hpos (mul_pos (Real.sqrt_pos.mpr (hm i)) (Real.sqrt_pos.mpr (hm j)))⟩
    have hconnA : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge A) i j :=
      fun i j => Relation.ReflTransGen.mono hedges i j (hconn i j)
    have hbochnerA : ∀ v : ι → ℝ, matrixForm A v v ≤ ∑ i, (A *ᵥ v) i ^ 2 := by
      intro v
      let u : ι → ℝ := fun i => v i / Real.sqrt (m i)
      have hu : sqrtWeighted m u = v := by
        funext i
        exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hm i)).ne'
      rw [← hu, sqrtConjugate_form M m hm, sqrtConjugate_norm M m hm]
      exact hbochner u
    have hresult := matrix_bochner_reverse_cauchy_schwarz A hA e he hfix hoffA hconnA hbochnerA
      (sqrtWeighted m x) (sqrtWeighted m y)
      (by rwa [sqrtConjugate_form M m hm])
    simpa only [A, sqrtConjugate_form M m hm] using hresult

/-- The form used by the geometric Alexandrov operator. The weights are
computed from `M` and `h`; there is no independent operator premise. -/
theorem matrix_reverse_cauchy_schwarz_of_weighted_bochner
    (M : Matrix ι ι ℝ) (hsym : ∀ i j, M i j = M j i)
    (h : ι → ℝ) (hh : ∀ i, 0 < h i) (hMh : ∀ i, 0 < (M *ᵥ h) i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge M) i j)
    (hbochner : ∀ x : ι → ℝ,
      matrixForm M x x ≤ ∑ i, (M *ᵥ x) i ^ 2 / ((M *ᵥ h) i / h i))
    (x y : ι → ℝ) (hy : 0 ≤ matrixForm M y y) :
    matrixForm M x x * matrixForm M y y ≤ matrixForm M x y ^ 2 := by
  first
  | apply weighted_matrix_reverse_cauchy_schwarz M hsym
      (fun i => (M *ᵥ h) i / h i) h
      (fun i => div_pos (hMh i) (hh i)) hh
      (fun i => (div_mul_cancel₀ _ (hh i).ne').symm) hoff hconn hbochner x y hy

end VolumePolynomials
end -- closes the original EOF section from source line 12
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/WeightedMatrixBochner.lean -/

/- BEGIN SOURCE: VolumePolynomials/FacetBochnerStep.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # The dimension step of Alexandrov--Fenchel on a common simple type

The only inductive input is the literal mixed-volume inequality on the
actual lower-dimensional facet spaces. All operator identities, positivity,
off-diagonal signs, and connectivity are derived from the genuine bodies.
The endpoint of this module is an induction step; the dimension induction
and approximation to arbitrary bodies are supplied separately.
-/

noncomputable section
open Set MeasureTheory Module Matrix LinearMap
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {m n : ℕ}

theorem facet_bochner_summand
    {N α h u v w r s : ℝ} (hN : 0 < N) (hα : 0 < α) (hh : 0 < h)
    (hw : 0 < w) (hr : N * r = α * v) (hs : N * s = α * w)
    (hi : u * w ≤ v ^ 2) : (α * h / N) * u ≤ r ^ 2 / (s / h) := by
  first
  | have hr' : r = α * v / N := by
      first
      | apply (eq_div_iff hN.ne').mpr
        nlinarith [hr]
    have hs' : s = α * w / N := by
      first
      | apply (eq_div_iff hN.ne').mpr
        nlinarith [hs]
    have he : r ^ 2 / (s / h) = (α * h / N) * (v ^ 2 / w) := by
      first
      | rw [hr', hs']
        field_simp [hN.ne', hα.ne', hh.ne', hw.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).mpr hi)
      (div_nonneg (mul_nonneg hα.le hh.le) hN.le)

theorem facetMixedForm_reference_inequality_of_lower_dimension
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (i : Fin m) (v : E) (hv : l i v = 1)
    (hIH : ∀ (K : Fin n → ConvexBody (LinearMap.ker (l i).toLinearMap))
      (A B : ConvexBody (LinearMap.ker (l i).toLinearMap)),
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons A K)) *
        mixedVolume (kernelMeasure (l i)) (Fin.cons B (Fin.cons B K)) ≤
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons B K)) ^ 2)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc) (x : Fin m → ℝ) :
    facetMixedForm l h₀ hg hp hc i v hv H x x *
        facetMixedForm l h₀ hg hp hc i v hv H h h ≤
      facetMixedForm l h₀ hg hp hc i v hv H x h ^ 2 := by
  first
  | apply OpenConeExtension.bilinear_reference_inequality_of_cone
      (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
      (facetMixedForm l h₀ hg hp hc i v hv H)
      (facetMixedForm_symmetric l h₀ hg hp hc i v hv H) hh
    intro y hy
    rw [facetMixedForm_eq l h₀ hg hp hc i v hv H hH hy hy,
      facetMixedForm_eq l h₀ hg hp hc i v hv H hH hh hh,
      facetMixedForm_eq l h₀ hg hp hc i v hv H hH hy hh]
    exact hIH _ _ _

theorem matrixForm_mixedSupportMatrix
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x y : Fin m → ℝ) :
    matrixForm (mixedSupportMatrix volume l h₀ hg hp hc K) x y =
      mixedSupportForm volume l h₀ hg hp hc K x y := by
  first
  | rw [mixedSupportForm_symmetric volume l h₀ hg hp hc K x y,
      mixedSupportForm_eq_dotProduct]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem mixedSupportMatrix_image_pos
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 3)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) (i : Fin m) :
    0 < (mixedSupportMatrix volume l h₀ hg hp hc
      (coneTuple l h₀ hp hc (Fin.cons h H)) *ᵥ h) i := by
  first
  | have he := mixedSupportMatrix_row_facetMixedForm l h₀ hg hp hc hf hn hray
      H hH hh v hv i h
    have hpos := mul_pos (facetFrameFactor_pos (l i) (v i) (hv i))
      (facetMixedForm_positive l h₀ hg hp hc hf i (v i) (hv i) hdim H hH hh hh)
    rw [← he] at hpos
    exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < ((n + 3 : ℕ) : ℝ))).mp hpos

theorem mixedSupportMatrix_bochner_of_lower_dimension
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 3)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    (hIH : ∀ i (K : Fin n → ConvexBody (LinearMap.ker (l i).toLinearMap))
      (A B : ConvexBody (LinearMap.ker (l i).toLinearMap)),
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons A K)) *
        mixedVolume (kernelMeasure (l i)) (Fin.cons B (Fin.cons B K)) ≤
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons B K)) ^ 2)
    (x : Fin m → ℝ) :
    matrixForm (mixedSupportMatrix volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc (Fin.cons h H))) x x ≤
      ∑ i, ((mixedSupportMatrix volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc (Fin.cons h H)) *ᵥ x) i) ^ 2 /
        ((mixedSupportMatrix volume l h₀ hg hp hc
          (coneTuple l h₀ hp hc (Fin.cons h H)) *ᵥ h) i / h i) := by
  first
  | let N : ℝ := ((n + 3 : ℕ) : ℝ)
    have hN : 0 < N := by dsimp [N]; positivity
    let α : Fin m → ℝ := fun i => facetFrameFactor (l i) (v i) (hv i)
    let L : Fin m → LinearMap.BilinForm ℝ (Fin m → ℝ) :=
      fun i => facetMixedForm l h₀ hg hp hc i (v i) (hv i) H
    let A := mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H))
    have hsum : matrixForm A x x = ∑ i, (α i * h i / N) * L i x x := by
      first
      | rw [matrixForm_mixedSupportMatrix]
        have he := mixedSupportForm_facet_bilinear_identity l h₀ hg hp hc hf hn hray
          H hH hh v hv x x
        calc
          _ = (∑ i, α i * h i * L i x x) / N := by
            apply (eq_div_iff hN.ne').mpr
            nlinarith [he]
          _ = _ := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro i _
            ring
    rw [hsum]
    apply Finset.sum_le_sum
    intro i _
    exact facet_bochner_summand hN (facetFrameFactor_pos (l i) (v i) (hv i)) (hh.1 i)
      (facetMixedForm_positive l h₀ hg hp hc hf i (v i) (hv i) hdim H hH hh hh)
      (mixedSupportMatrix_row_facetMixedForm l h₀ hg hp hc hf hn hray H hH hh v hv i x)
      (mixedSupportMatrix_row_facetMixedForm l h₀ hg hp hc hf hn hray H hH hh v hv i h)
      (facetMixedForm_reference_inequality_of_lower_dimension l h₀ hg hp hc
        H hH i (v i) (hv i) (hIH i) hh x)

theorem mixedSupportForm_reverse_cauchy_schwarz_of_lower_dimension
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 3)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    (hIH : ∀ i (K : Fin n → ConvexBody (LinearMap.ker (l i).toLinearMap))
      (A B : ConvexBody (LinearMap.ker (l i).toLinearMap)),
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons A K)) *
        mixedVolume (kernelMeasure (l i)) (Fin.cons B (Fin.cons B K)) ≤
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons B K)) ^ 2)
    (x y : Fin m → ℝ)
    (hy : 0 ≤ mixedSupportForm volume l h₀ hg hp hc
      (coneTuple l h₀ hp hc (Fin.cons h H)) y y) :
    mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H)) x x *
        mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H)) y y ≤
      mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H)) x y ^ 2 := by
  first
  | let G : Fin (n + 1) → Fin m → ℝ := Fin.cons h H
    have hG : ∀ j, G j ∈ typeCone l h₀ hp hc := fun j => Fin.cases hh hH j
    let A := mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc G)
    have he := matrix_reverse_cauchy_schwarz_of_weighted_bochner A
      (mixedSupportMatrix_symmetric volume l h₀ hg hp hc _) h hh.1
      (mixedSupportMatrix_image_pos l h₀ hg hp hc hf hn hray hdim H hH hh v hv)
      (mixedSupportMatrix_offdiag_nonnegative l h₀ hg hp hc hf hn hray G hG hdim v hv)
      (mixedSupportMatrix_positive_graph_connected l h₀ hg hp hc hf hn hray hdim G hG v hv)
      (mixedSupportMatrix_bochner_of_lower_dimension l h₀ hg hp hc hf hn hray
        hdim H hH hh v hv hIH) x y
      (by simpa only [A, matrixForm_mixedSupportMatrix] using hy)
    simpa only [A, G, matrixForm_mixedSupportMatrix] using he

end VolumePolynomials.PolyhedralSupport
end -- closes the original EOF section from source line 18
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FacetBochnerStep.lean -/

/- BEGIN SOURCE: VolumePolynomials/FiniteHullInvariantTransfer.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Closed translation-invariant properties of tuples of convex bodies

Actual finite convex hulls are dense in the Hausdorff metric. A finite
simplex thickening makes their centered total sum full dimensional. These
two limit arguments remove the auxiliary centering and interior conditions
from any closed property invariant under independent translations.
-/

noncomputable section
open Set Filter Module
open scoped Pointwise Topology BigOperators

namespace VolumePolynomials

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}

theorem all_bodyTuples_of_centered_finiteHull
    (hN : 0 < N) (S : Set (Fin N → ConvexBody E)) (hclosed : IsClosed S)
    (htranslate : ∀ K ∈ S, ∀ v : Fin N → E,
      (fun i => translateBody (v i) (K i)) ∈ S)
    (hcenter : ∀ K : Fin N → ConvexBody E,
      (∀ i, IsFiniteHull (K i : Set E)) → (∀ i, (0 : E) ∈ K i) →
      (0 : E) ∈ interior (↑(∑ i, K i) : Set E) → K ∈ S)
    (K : Fin N → ConvexBody E) : K ∈ S := by
  first
  | have hfinite : {L : Fin N → ConvexBody E | ∀ i, IsFiniteHull (L i : Set E)} ⊆ S := by
      intro L hL
      choose p hp using fun i => (L i).nonempty
      let Q : Fin N → ConvexBody E := fun i => translateBody (-p i) (L i)
      have hQ0 : ∀ i, (0 : E) ∈ Q i := fun i => zero_mem_translateBody_neg (hp i)
      have hQfinite : ∀ i, IsFiniteHull (Q i : Set E) :=
        fun i => isFiniteHull_translateBody (hL i) (-p i)
      obtain ⟨P, hPfinite, hPint⟩ := exists_finiteHull_with_zero_interior (E := E)
      have hP0 : (0 : E) ∈ P := interior_subset hPint
      let R : ℝ → Fin N → ConvexBody E := fun r i => Q i + r • P
      have hR0 (r : ℝ) (i : Fin N) : (0 : E) ∈ R r i :=
        ⟨0, hQ0 i, 0, ⟨0, hP0, by simp⟩, zero_add 0⟩
      have hRfinite (r : ℝ) (i : Fin N) : IsFiniteHull (R r i : Set E) :=
        (hQfinite i).add (hPfinite.smul r)
      have hRint {r : ℝ} (hr : 0 < r) :
          (0 : E) ∈ interior (↑(∑ i, R r i) : Set E) := by
        have hpint : (0 : E) ∈ interior (r • (P : Set E)) := by
          rw [interior_smul₀ hr.ne']
          exact ⟨0, hPint, by simp⟩
        have hsub : r • (P : Set E) ⊆ (↑(∑ i, R r i) : Set E) := by
          intro x hx
          apply body_le_sum_of_zero_mem (R r) (hR0 r) (⟨0, hN⟩ : Fin N)
          exact ⟨0, hQ0 _, x, hx, zero_add x⟩
        exact interior_mono hsub hpint
      have hcont : Continuous R := by
        dsimp [R]
        fun_prop
      have ht : Tendsto R (𝓝[>] 0) (𝓝 Q) := by
        simpa only [R, body_zero_smul, add_zero] using
          (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hRmem : ∀ᶠ r : ℝ in 𝓝[>] 0, R r ∈ S := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact hcenter (R r) (hRfinite r) (hR0 r) (hRint hr)
      have hQ : Q ∈ S := hclosed.mem_of_tendsto ht hRmem
      have hback := htranslate Q hQ p
      simpa only [Q, translateBody_translate, add_neg_cancel, translateBody_zero] using hback
    exact closure_minimal hfinite hclosed (dense_finiteHullBodyTuples (E := E) N K)

end VolumePolynomials
end -- closes the original EOF section from source line 16
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/FiniteHullInvariantTransfer.lean -/

/- BEGIN SOURCE: VolumePolynomials/AlexandrovFenchel.lean -/
section


@[expose] public section
set_option autoImplicit false

/-! # Alexandrov--Fenchel for actual compact convex bodies

The induction begins with the actual planar Brunn--Minkowski inequality.
The next dimension is proved on a constructed common simple support type
by the actual facet identities and the finite Bochner argument. Genuine
common-refinement approximants, independent translations, simplex
thickening, and finite-hull density remove every geometric restriction.

Mixed volume throughout is the normalized coefficient of the proved
Minkowski volume polynomial, with the specified actual Haar measure.
-/

noncomputable section
open Set Filter MeasureTheory Module Matrix LinearMap
open scoped Pointwise Topology BigOperators

namespace VolumePolynomials

open PolytopeGeometry PolyhedralSupport

universe u

def firstRepeatIndex (n : ℕ) : Fin (n + 2) → Fin (n + 2) :=
  Fin.cons 0 (Fin.cons 0 (fun i : Fin n => i.succ.succ))

def secondRepeatIndex (n : ℕ) : Fin (n + 2) → Fin (n + 2) :=
  Fin.cons 1 (Fin.cons 1 (fun i : Fin n => i.succ.succ))

section Tuple

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ] {n : ℕ}

def AFBodyTuple (K : Fin (n + 2) → ConvexBody E) : Prop :=
  mixedVolume μ (fun i => K (firstRepeatIndex n i)) *
      mixedVolume μ (fun i => K (secondRepeatIndex n i)) ≤ mixedVolume μ K ^ 2

theorem AFBodyTuple_cons (A B : ConvexBody E) (K : Fin n → ConvexBody E) :
    AFBodyTuple μ (Fin.cons A (Fin.cons B K)) ↔
      mixedVolume μ (Fin.cons A (Fin.cons A K)) *
        mixedVolume μ (Fin.cons B (Fin.cons B K)) ≤
      mixedVolume μ (Fin.cons A (Fin.cons B K)) ^ 2 := by
  first
  | have hfirst : (fun i : Fin (n + 2) =>
        (Fin.cons A (Fin.cons B K) : Fin (n + 2) → ConvexBody E) (firstRepeatIndex n i)) =
        (Fin.cons A (Fin.cons A K) : Fin (n + 2) → ConvexBody E) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    have hsecond : (fun i : Fin (n + 2) =>
        (Fin.cons A (Fin.cons B K) : Fin (n + 2) → ConvexBody E) (secondRepeatIndex n i)) =
        (Fin.cons B (Fin.cons B K) : Fin (n + 2) → ConvexBody E) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    simp only [AFBodyTuple, hfirst, hsecond]

theorem isClosed_afBodyTuples : IsClosed {K : Fin (n + 2) → ConvexBody E | AFBodyTuple μ K} := by
  first
  | apply isClosed_le
    · exact ((continuous_mixedVolume μ (n + 2)).comp
        (continuous_pi (fun i => continuous_apply (firstRepeatIndex n i)))).mul
        ((continuous_mixedVolume μ (n + 2)).comp
          (continuous_pi (fun i => continuous_apply (secondRepeatIndex n i))))
    · exact (continuous_mixedVolume μ (n + 2)).pow 2

theorem AFBodyTuple.translate {K : Fin (n + 2) → ConvexBody E}
    (hK : AFBodyTuple μ K) (v : Fin (n + 2) → E) :
    AFBodyTuple μ (fun i => translateBody (v i) (K i)) := by
  first
  | change mixedVolume μ (fun i => translateBody (v (firstRepeatIndex n i))
        (K (firstRepeatIndex n i))) *
      mixedVolume μ (fun i => translateBody (v (secondRepeatIndex n i))
        (K (secondRepeatIndex n i))) ≤
      mixedVolume μ (fun i => translateBody (v i) (K i)) ^ 2
    simpa only [AFBodyTuple, mixedVolume_translate] using hK

end Tuple

/-- The induction predicate has no restriction on the norm, Haar
normalization, or dimension of the individual convex bodies. -/
def AlexandrovFenchelDimension (n : ℕ) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ],
    finrank ℝ E = n + 2 → ∀ K : Fin (n + 2) → ConvexBody E, AFBodyTuple μ K

theorem alexandrovFenchelDimension_zero : AlexandrovFenchelDimension.{u} 0 := by
  first
  | intro E _ _ _ _ _ μ _ hdim K
    have hK : K = ![K 0, K 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hK]
    apply (AFBodyTuple_cons μ (K 0) (K 1) (fun i : Fin 0 => Fin.elim0 i)).mpr
    have hdiag (A : ConvexBody E) :
        mixedVolume μ (Fin.cons A (Fin.cons A (fun i : Fin 0 => Fin.elim0 i))) =
          μ.real (A : Set E) := by
      have he : Fin.cons A (Fin.cons A (fun i : Fin 0 => Fin.elim0 i)) =
          (fun _ : Fin 2 => A) := by
        funext i
        fin_cases i <;> rfl
      rw [he, mixedVolume_diagonal μ hdim]
    rw [hdiag, hdiag]
    exact PlanarMixedForm.minkowski_squared μ hdim (K 0) (K 1)

section DimensionStep

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {n : ℕ}

theorem AFBodyTuple_commonRefinement
    (hIH : AlexandrovFenchelDimension.{u} n) (hdim : finrank ℝ E = n + 3)
    (K : Fin (n + 3) → ConvexBody E) (D : CommonRefinement K)
    (h0 : ∀ i, (0 : E) ∈ K i) {r : ℝ} (hr : 0 < r) :
    AFBodyTuple volume (D.approximant r) := by
  first
  | let l := D.facets.normal
    let h₀ := D.height
    have hc : IsCompact (body l h₀) := D.reference_eq ▸ D.reference.isCompact
    let G := D.approximantHeight r
    have hG : ∀ j, G j ∈ typeCone l h₀ D.height_pos hc :=
      D.approximantHeight_mem_supportCone h0 hr
    have hbody (j : Fin (n + 3)) :
        bodyAtHeight l h₀ D.height_pos hc (G j) = D.approximant r j := by
      apply ConvexBody.ext
      rw [coe_bodyAtHeight l h₀ D.height_pos hc (hG j), D.approximant_eq_halfspaces hr j]
    have hw : ∀ i, ∃ v : E, l i v = 1 := by
      intro i
      have hnot : ¬ ∀ x : E, l i x = 0 := by
        intro hz
        apply D.facets.normal_ne_zero i
        ext x
        exact hz x
      obtain ⟨x, hx⟩ := not_forall.mp hnot
      refine ⟨(l i x)⁻¹ • x, ?_⟩
      simp only [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
    choose v hv using hw
    let x := G 0
    let y := G 1
    let h := G 2
    let H : Fin n → Fin D.facets.count → ℝ := fun j => G j.succ.succ.succ
    have hx : x ∈ typeCone l h₀ D.height_pos hc := hG 0
    have hy : y ∈ typeCone l h₀ D.height_pos hc := hG 1
    have hh : h ∈ typeCone l h₀ D.height_pos hc := hG 2
    have hH : ∀ j, H j ∈ typeCone l h₀ D.height_pos hc := fun j => hG _
    have hlow : ∀ i (J : Fin n → ConvexBody (LinearMap.ker (l i).toLinearMap))
        (A B : ConvexBody (LinearMap.ker (l i).toLinearMap)),
        mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons A J)) *
          mixedVolume (kernelMeasure (l i)) (Fin.cons B (Fin.cons B J)) ≤
        mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons B J)) ^ 2 := by
      intro i J A B
      have hkdim : finrank ℝ (LinearMap.ker (l i).toLinearMap) = n + 2 := by
        have he := LinearFrame.finrank_kernel_add_one (l i) (v i) (hv i)
        rw [hdim] at he
        omega
      exact (AFBodyTuple_cons (kernelMeasure (l i)) A B J).mp
        (hIH _ (kernelMeasure (l i)) hkdim (Fin.cons A (Fin.cons B J)))
    let B := mixedSupportForm volume l h₀ D.generic D.height_pos hc
      (coneTuple l h₀ D.height_pos hc (Fin.cons h H))
    have hBnonneg : 0 ≤ B y y := by
      rw [mixedSupportForm_eq_value volume l h₀ D.generic D.height_pos hc _ hy hy]
      exact mixedVolume_nonnegative volume _
    have hi := mixedSupportForm_reverse_cauchy_schwarz_of_lower_dimension
      l h₀ D.generic D.height_pos hc D.strict_facets D.facets.normal_ne_zero
      D.facets.positive_ray_injective hdim H hH hh v hv hlow x y hBnonneg
    rw [mixedSupportForm_eq_value volume l h₀ D.generic D.height_pos hc _ hx hx,
      mixedSupportForm_eq_value volume l h₀ D.generic D.height_pos hc _ hy hy,
      mixedSupportForm_eq_value volume l h₀ D.generic D.height_pos hc _ hx hy] at hi
    have htuple : D.approximant r =
        Fin.cons (bodyAtHeight l h₀ D.height_pos hc x)
          (Fin.cons (bodyAtHeight l h₀ D.height_pos hc y)
            (coneTuple l h₀ D.height_pos hc (Fin.cons h H))) := by
      funext j
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun q => Fin.cases ?_ (fun s => ?_) q) k) j
      · exact (hbody 0).symm
      · exact (hbody 1).symm
      · exact (hbody 2).symm
      · exact (hbody s.succ.succ.succ).symm
    rw [htuple, AFBodyTuple_cons]
    exact hi

theorem AFBodyTuple_centered_finiteHull
    (hIH : AlexandrovFenchelDimension.{u} n) (hdim : finrank ℝ E = n + 3)
    (K : Fin (n + 3) → ConvexBody E)
    (hK : ∀ i, IsFiniteHull (K i : Set E)) (h0 : ∀ i, (0 : E) ∈ K i)
    (hint : (0 : E) ∈ interior (↑(∑ i, K i) : Set E)) : AFBodyTuple volume K := by
  first
  | obtain ⟨D⟩ := exists_commonRefinement K hK h0 hint
    have hlim : Tendsto D.approximant (𝓝[>] (0 : ℝ)) (𝓝 K) :=
      D.tendsto_approximant_zero.mono_left nhdsWithin_le_nhds
    apply (isClosed_afBodyTuples volume).mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact AFBodyTuple_commonRefinement hIH hdim K D h0 hr

end DimensionStep

theorem alexandrovFenchelDimension_succ {n : ℕ}
    (hIH : AlexandrovFenchelDimension.{u} n) : AlexandrovFenchelDimension.{u} (n + 1) := by
  first
  | intro E _ _ _ _ _ μ _ hdim K
    letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim
    letI : MeasureSpace E := ⟨μ⟩
    letI : Measure.IsAddHaarMeasure (volume : Measure E) :=
      inferInstanceAs (Measure.IsAddHaarMeasure μ)
    exact all_bodyTuples_of_centered_finiteHull (by omega)
      {L : Fin (n + 3) → ConvexBody E | AFBodyTuple μ L}
      (isClosed_afBodyTuples μ)
      (fun L hL v => AFBodyTuple.translate μ hL v)
      (fun L hL h0 hint => AFBodyTuple_centered_finiteHull hIH hdim L hL h0 hint) K

theorem alexandrovFenchelDimension (n : ℕ) : AlexandrovFenchelDimension.{u} n := by
  first
  | induction n with
    | zero => exact alexandrovFenchelDimension_zero
    | succ n ih => exact alexandrovFenchelDimension_succ ih

/-- The full Alexandrov--Fenchel inequality for actual compact convex bodies,
in every ambient dimension at least two and for every actual Haar measure. -/
theorem mixedVolume_alexandrovFenchel
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {n : ℕ}
    (hdim : finrank ℝ E = n + 2) (K : Fin n → ConvexBody E) (A B : ConvexBody E) :
    mixedVolume μ (Fin.cons A (Fin.cons A K)) *
        mixedVolume μ (Fin.cons B (Fin.cons B K)) ≤
      mixedVolume μ (Fin.cons A (Fin.cons B K)) ^ 2 :=
  (AFBodyTuple_cons μ A B K).mp
    (alexandrovFenchelDimension n E μ hdim (Fin.cons A (Fin.cons B K)))

end VolumePolynomials
end -- closes the original EOF section from source line 22
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/AlexandrovFenchel.lean -/

/- BEGIN SOURCE: VolumePolynomials/BinaryMixedInequalities.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Necessity of all binary coefficient inequalities

Alexandrov--Fenchel gives the adjacent inequalities for the exact repeated
mixed-volume coefficients. Adding a positive multiple of the unit cube
makes every coefficient positive, with positivity proved by inclusion and
actual diagonal volume. The separated-index inequalities pass to the
Hausdorff limit, so no internal-zero assumption is imposed on a realizing
tuple.
-/

open Set MeasureTheory Module Filter
open scoped Pointwise BigOperators Topology

namespace VolumePolynomials.BinaryMixed

open BinarySequences

section Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem coefficient_adjacent {n i : ℕ} (hdim : finrank ℝ E = n + 2)
    (A B : ConvexBody E) (hi : i ≤ n) :
    coefficient μ (n + 2) A B i * coefficient μ (n + 2) A B (i + 2) ≤
      coefficient μ (n + 2) A B (i + 1) ^ 2 := by
  first
  | let p := firstPattern n i
    let K := patternBody A B p
    have hAA : Fin.cons A (Fin.cons A K) = patternBody A B (Fin.cons false (Fin.cons false p)) := by
      first
      | funext j
        cases j using Fin.cases with
        | zero => simp [patternBody]
        | succ j =>
            cases j using Fin.cases with
            | zero => simp [patternBody]
            | succ j => rfl
    have hBB : Fin.cons B (Fin.cons B K) = patternBody A B (Fin.cons true (Fin.cons true p)) := by
      first
      | funext j
        cases j using Fin.cases with
        | zero => simp [patternBody]
        | succ j =>
            cases j using Fin.cases with
            | zero => simp [patternBody]
            | succ j => rfl
    have hAB : Fin.cons A (Fin.cons B K) = patternBody A B (Fin.cons false (Fin.cons true p)) := by
      first
      | funext j
        cases j using Fin.cases with
        | zero => simp [patternBody]
        | succ j =>
            cases j using Fin.cases with
            | zero => simp [patternBody]
            | succ j => rfl
    have h := mixedVolume_alexandrovFenchel μ hdim K A B
    rw [hAA, hBB, hAB, mixedVolume_pattern, mixedVolume_pattern, mixedVolume_pattern] at h
    simpa only [patternCount_cons, Bool.false_eq_true, if_false, if_true, zero_add,
      p, patternCount_first hi, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem coefficient_logconcave {d : ℕ} (hdim : finrank ℝ E = d)
    (A B : ConvexBody E) {i : ℕ} (hi : 1 ≤ i) (hid : i < d) :
    coefficient μ d A B (i - 1) * coefficient μ d A B (i + 1) ≤
      coefficient μ d A B i ^ 2 := by
  first
  | cases d with
    | zero => omega
    | succ d =>
        cases d with
        | zero => omega
        | succ n =>
            have h := coefficient_adjacent μ hdim A B (i := i - 1) (by omega)
            have h1 : i - 1 + 1 = i := by omega
            have h2 : i - 1 + 2 = i + 1 := by omega
            simpa only [h1, h2] using h

end Measure

def thickened {d : ℕ} (eps : ℝ) (A : Body d) : Body d := A + eps • unitCube d

theorem coefficient_pos_thickened {d : ℕ} (hd : 0 < d)
    (A B : Body d) {eps : ℝ} (heps : 0 < eps) (i : ℕ) :
    0 < coefficient volume d (thickened eps A) (thickened eps B) i := by
  first
  | cases d with
    | zero => omega
    | succ n =>
        obtain ⟨a, ha⟩ := A.nonempty
        obtain ⟨b, hb⟩ := B.nonempty
        let S : Body (n + 1) := eps • unitCube (n + 1)
        have hS : 0 < volume.real (S : Set (Space (n + 1))) := by
          first
          | change 0 < bodyVolume (eps • unitCube (n + 1))
            rw [bodyVolume_smul _ heps.le, bodyVolume_unitCube, mul_one]
            exact pow_pos heps _
        let p : Fin (n + 1) → Space (n + 1) :=
          fun j => if firstPattern (n + 1) i j = true then b else a
        apply mixedVolume_pos_of_common_body volume (by simp [Space])
          (patternBody (thickened eps A) (thickened eps B) (firstPattern (n + 1) i)) S hS p
        intro j
        by_cases hj : firstPattern (n + 1) i j = true
        · change translateBody (if firstPattern (n + 1) i j = true then b else a) S ≤ _
          rw [if_pos hj]
          simp only [patternBody, if_pos hj, thickened]
          rintro x ⟨u, hu, v, hv, rfl⟩
          have hub : u = b := hu
          subst u
          exact ⟨b, hb, v, hv, rfl⟩
        · change translateBody (if firstPattern (n + 1) i j = true then b else a) S ≤ _
          rw [if_neg hj]
          simp only [patternBody, if_neg hj, thickened]
          rintro x ⟨u, hu, v, hv, rfl⟩
          have hua : u = a := hu
          subst u
          exact ⟨a, ha, v, hv, rfl⟩

theorem thickened_criterion {d : ℕ} (hd : 0 < d) (A B : Body d)
    {eps : ℝ} (heps : 0 < eps) :
    Criterion d (coefficient volume d (thickened eps A) (thickened eps B)) := by
  first
  | apply criterion_iff.mpr
    refine ⟨fun i _ => coefficient_nonnegative volume d _ _ i, ?_, ?_⟩
    · intro i hi hid
      exact coefficient_logconcave volume (by simp [Space]) _ _ hi hid
    · intro i j k hij hjk hkd hi hk
      exact coefficient_pos_thickened hd A B heps j

theorem coefficient_thickened_tendsto (d i : ℕ) (A B : Body d) :
    Tendsto (fun eps : ℝ => coefficient volume d (thickened eps A) (thickened eps B) i)
      (𝓝[>] (0 : ℝ)) (𝓝 (coefficient volume d A B i)) := by
  first
  | have hc : Continuous (fun eps : ℝ => (thickened eps A, thickened eps B)) := by
      first
      | unfold thickened
        fun_prop
    have h := (((continuous_coefficient (volume : Measure (Space d)) d i).comp' hc).continuousAt (x := (0 : ℝ))).tendsto
    simpa only [Function.comp_def, thickened, body_zero_smul, add_zero] using h.mono_left nhdsWithin_le_nhds

/-- Every actual binary mixed-volume sequence satisfies all of (A.1),
including the separated-index inequalities at degenerate limits. -/
theorem coefficient_criterion {d : ℕ} (hd : 0 < d) (A B : Body d) :
    Criterion d (coefficient volume d A B) := by
  first
  | refine ⟨fun i _ => coefficient_nonnegative volume d A B i, ?_⟩
    intro i j hi hij hjd
    have hleft := (coefficient_thickened_tendsto d (i - 1) A B).mul
      (coefficient_thickened_tendsto d (j + 1) A B)
    have hright := (coefficient_thickened_tendsto d i A B).mul
      (coefficient_thickened_tendsto d j A B)
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact (thickened_criterion hd A B heps).2 i j hi hij hjd

theorem criterion_of_realizes {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ} {A B : Body d}
    (h : BinarySimplex.Realizes d a A B) : Criterion d a := by
  first
  | have heq := realizing_sequence_eq h
    have hc := coefficient_criterion hd A B
    constructor
    · intro i hid
      rw [heq i hid]
      exact hc.1 i hid
    · intro i j hi hij hjd
      rw [heq (i - 1) (by omega), heq (j + 1) (by omega),
        heq i (by omega), heq j (by omega)]
      exact hc.2 i j hi hij hjd

end VolumePolynomials.BinaryMixed
end -- closes the original EOF section from source line 13
end -- closes the original EOF section from source line 10
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BinaryMixedInequalities.lean -/

/- BEGIN SOURCE: VolumePolynomials/AxisSimplex.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Axis simplices and their literal coordinate sections

The defining body is a linear image of the coordinate simplex, hence the
convex hull of the origin and the listed axis vertices. Positive axis
lengths give an exact linear-inequality description, including a zero
dilation parameter. This is the geometric input to Appendix A.
-/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.AxisSimplex

open SimplexCoordinates

def diagonalMap {n : ℕ} (lam : Fin n → ℝ) : Space n →L[ℝ] Space n where
  toFun x i := lam i * x i
  map_add' x y := by ext i; simp only [Pi.add_apply, mul_add]
  map_smul' r x := by
    ext i
    change lam i * (r * x i) = r * (lam i * x i)
    ring
  cont := continuous_pi (fun i => continuous_const.mul (continuous_apply i))

@[simp] theorem diagonalMap_apply {n : ℕ} (lam : Fin n → ℝ) (x : Space n) (i : Fin n) :
    diagonalMap lam x i = lam i * x i := rfl

def axisBody {n : ℕ} (lam : Fin n → ℝ) : Body n :=
  mapBody (diagonalMap lam) (body n)

theorem zero_mem_axisBody {n : ℕ} (lam : Fin n → ℝ) :
    (0 : Space n) ∈ axisBody lam :=
  ⟨0, zero_mem_simplex n, map_zero _⟩

theorem axisBody_finiteHull {n : ℕ} (lam : Fin n → ℝ) :
    PolytopeGeometry.IsFiniteHull (axisBody lam : Set (Space n)) :=
  (simplex_finiteHull n).linear_image (diagonalMap lam).toLinearMap

theorem axisBody_one (n : ℕ) : axisBody (fun _ : Fin n => 1) = body n := by
  first
  | apply ConvexBody.ext
    change diagonalMap (fun _ : Fin n => (1 : ℝ)) '' simplex n = simplex n
    have heq : (diagonalMap (fun _ : Fin n => (1 : ℝ)) : Space n → Space n) = id := by
      first
      | funext x i
        simp [diagonalMap]
    rw [heq, Set.image_id]

theorem axisBody_scalar {n : ℕ} (lam : Fin n → ℝ) (r : ℝ) :
    axisBody (fun i => r * lam i) = r • axisBody lam := by
  first
  | apply ConvexBody.ext
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨diagonalMap lam y, ⟨y, hy, rfl⟩, ?_⟩
      ext i
      simp [diagonalMap, mul_assoc]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      ext i
      simp [diagonalMap, mul_assoc]

theorem mem_axisBody_iff {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (x : Space n) :
    x ∈ axisBody lam ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i / lam i ≤ 1 := by
  first
  | constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i => mul_nonneg (hlam i).le (hy.1 i), ?_⟩
      have heq (i : Fin n) : diagonalMap lam y i / lam i = y i := by
        first
        | dsimp only [diagonalMap]
          exact mul_div_cancel_left₀ _ (hlam i).ne'
      simpa only [heq] using hy.2
    · rintro ⟨hx, hs⟩
      refine ⟨fun i => x i / lam i,
        ⟨fun i => div_nonneg (hx i) (hlam i).le, hs⟩, ?_⟩
      ext i
      exact mul_div_cancel₀ _ (hlam i).ne'

theorem mem_smul_axisBody_iff {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : 0 ≤ t) (x : Space n) :
    x ∈ t • axisBody lam ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i / lam i ≤ t := by
  first
  | constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' := (mem_axisBody_iff hlam y).mp hy
      refine ⟨fun i => mul_nonneg ht (hy'.1 i), ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hy'.2 ht).trans_eq (mul_one t)
    · rintro ⟨hx, hs⟩
      by_cases ht0 : t = 0
      · have hx0 : x = 0 := by
          first
          | ext i
            change x i = 0
            have hsum : x i / lam i ≤ ∑ j, x j / lam j :=
              Finset.single_le_sum (fun j _ => div_nonneg (hx j) (hlam j).le)
                (Finset.mem_univ i)
            have hdiv : x i / lam i ≤ 0 := hsum.trans (ht0 ▸ hs)
            exact le_antisymm (by simpa only [zero_mul] using (div_le_iff₀ (hlam i)).mp hdiv) (hx i)
        rw [ht0, hx0, body_zero_smul]
        rfl
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        refine ⟨t⁻¹ • x, (mem_axisBody_iff hlam _).mpr ⟨?_, ?_⟩, ?_⟩
        · intro i
          exact mul_nonneg (inv_nonneg.mpr ht) (hx i)
        · simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum]
          rw [← div_eq_inv_mul]
          exact (div_le_one htpos).mpr hs
        · change t • (t⁻¹ • x) = x
          rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]

theorem coordinate_nonnegative {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : 0 ≤ t) {x : Space n}
    (hx : x ∈ t • axisBody lam) (i : Fin n) : 0 ≤ x i :=
  ((mem_smul_axisBody_iff hlam ht x).mp hx).1 i

theorem coordinate_upper_bound {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : 0 ≤ t) {x : Space n}
    (hx : x ∈ t • axisBody lam) (i : Fin n) : x i ≤ t * lam i := by
  first
  | have hx' := (mem_smul_axisBody_iff hlam ht x).mp hx
    have h : x i / lam i ≤ t :=
      (Finset.single_le_sum (fun j _ => div_nonneg (hx'.1 j) (hlam j).le)
        (Finset.mem_univ i)).trans hx'.2
    exact (div_le_iff₀ (hlam i)).mp h

/-- A section at the first coordinate, before any Minkowski summation. -/
theorem section_smul_axisBody {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) {t z : ℝ} (ht : 0 ≤ t)
    (hz0 : 0 ≤ z) (hzt : z ≤ t * lam 0) :
    {x : Space n | Fin.cons z x ∈ t • axisBody lam} =
      (t - z / lam 0) • (axisBody (Fin.tail lam) : Set (Space n)) := by
  first
  | have hr : 0 ≤ t - z / lam 0 :=
      sub_nonneg.mpr ((div_le_iff₀ (hlam 0)).mpr hzt)
    ext x
    rw [Set.mem_setOf_eq, mem_smul_axisBody_iff hlam ht,
      show x ∈ (t - z / lam 0) • (axisBody (Fin.tail lam) : Set (Space n)) ↔
        x ∈ (t - z / lam 0) • axisBody (Fin.tail lam) from Iff.rfl,
      mem_smul_axisBody_iff (lam := Fin.tail lam) (fun i => hlam i.succ) hr x]
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ,
      Fin.tail_def]
    constructor
    · rintro ⟨⟨_, hx⟩, hs⟩
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, hs⟩
      exact ⟨⟨hz0, hx⟩, by linarith⟩

theorem scaled_simplex_subset_axisBody {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) {r : ℝ} (hr : 0 ≤ r) (hle : ∀ i, r ≤ lam i) :
    r • body n ≤ axisBody lam := by
  first
  | rintro _ ⟨x, hx, rfl⟩
    apply (mem_axisBody_iff hlam _).mpr
    refine ⟨fun i => mul_nonneg hr (hx.1 i), ?_⟩
    apply (Finset.sum_le_sum (fun i _ => ?_)).trans hx.2
    change r * x i / lam i ≤ x i
    apply (div_le_iff₀ (hlam i)).mpr
    nlinarith [mul_le_mul_of_nonneg_right (hle i) (hx.1 i)]

theorem diagonal_dist_le {n : ℕ} (lam mu : Fin n → ℝ)
    {x : Space n} (hx : x ∈ simplex n) :
    dist (diagonalMap lam x) (diagonalMap mu x) ≤ dist lam mu := by
  first
  | apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    have hxi := (simplex_subset_unit_box n hx).2 i
    have habs : |x i| ≤ 1 := by rwa [abs_of_nonneg (hx.1 i)]
    calc
      dist (diagonalMap lam x i) (diagonalMap mu x i) =
          |lam i - mu i| * |x i| := by
        first
        | rw [Real.dist_eq]
          change |lam i * x i - mu i * x i| = |lam i - mu i| * |x i|
          rw [← sub_mul, abs_mul]
      _ ≤ |lam i - mu i| := by
        first
        | simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ ≤ dist lam mu := by simpa only [Real.dist_eq] using dist_le_pi_dist lam mu i

theorem axisBody_dist_le {n : ℕ} (lam mu : Fin n → ℝ) :
    dist (axisBody lam) (axisBody mu) ≤ dist lam mu := by
  first
  | rw [← ConvexBody.hausdorffDist_coe]
    apply Metric.hausdorffDist_le_of_mem_dist dist_nonneg
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨diagonalMap mu x, ⟨x, hx, rfl⟩, diagonal_dist_le lam mu hx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨diagonalMap lam x, ⟨x, hx, rfl⟩, by
        simpa only [dist_comm mu lam] using diagonal_dist_le mu lam hx⟩

theorem continuous_axisBody (n : ℕ) : Continuous (axisBody (n := n)) := by
  first
  | have h : LipschitzWith 1 (axisBody (n := n)) :=
      LipschitzWith.of_dist_le_mul (fun lam mu => by
        simpa only [NNReal.coe_one, one_mul] using axisBody_dist_le lam mu)
    exact h.continuous

end VolumePolynomials.AxisSimplex
end -- closes the original EOF section from source line 12
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/AxisSimplex.lean -/

/- BEGIN SOURCE: VolumePolynomials/AxisSimplexSections.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Sections of a sum of two ordered axis simplices

When the first axis of the second simplex is its shortest, a section of
`t Δ + s Λ` allocates as much first-coordinate height as possible to Δ.
The proof is a literal set equality. Moving height from Λ to Δ enlarges
the remaining section because the shortest-axis multiple of Δ is
contained in the tail simplex.
-/

open Set
open scoped Pointwise BigOperators

namespace VolumePolynomials.AxisSimplex

open SimplexCoordinates

theorem add_body_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D : ConvexBody E} (hAB : A ≤ B) (hCD : C ≤ D) : A + C ≤ B + D := by
  first
  | rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hAB hx, y, hCD hy, rfl⟩

theorem smul_body_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ConvexBody E} (hAB : A ≤ B) (r : ℝ) : r • A ≤ r • B := by
  first
  | rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hAB hx, rfl⟩

theorem transfer_summand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : ConvexBody E) {c : ℝ} (hc : 0 < c) (hPQ : c • P ≤ Q)
    {a b δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδb : δ / c ≤ b) :
    (a + δ) • P + (b - δ / c) • Q ≤ a • P + b • Q := by
  first
  | have hd : 0 ≤ δ / c := div_nonneg hδ hc.le
    have hrest : 0 ≤ b - δ / c := sub_nonneg.mpr hδb
    have hdelta : δ • P ≤ (δ / c) • Q := by
      first
      | have heq : δ • P = (δ / c) • (c • P) := by
          rw [smul_smul, div_mul_cancel₀ δ hc.ne']
        rw [heq]
        exact smul_body_mono hPQ _
    calc
      (a + δ) • P + (b - δ / c) • Q =
          (a • P + δ • P) + (b - δ / c) • Q := by rw [body_add_smul P ha hδ]
      _ ≤ (a • P + (δ / c) • Q) + (b - δ / c) • Q :=
        add_body_mono (add_body_mono le_rfl hdelta) le_rfl
      _ = a • P + b • Q := by
        first
        | rw [add_assoc, ← body_add_smul Q hd hrest]
          congr 2
          ring

def firstSection {n : ℕ} (K : Body (n + 1)) (z : ℝ) : Set (Space n) :=
  {x | Fin.cons z x ∈ K}

theorem firstSection_sum_support {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) {t s z : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hne : (firstSection (t • body (n + 1) + s • axisBody lam) z).Nonempty) :
    0 ≤ z ∧ z ≤ t + s * lam 0 := by
  first
  | obtain ⟨x, u, hu, v, hv, heq⟩ := hne
    have hu' : u ∈ t • axisBody (fun _ : Fin (n + 1) => 1) := by
      first
      | rwa [axisBody_one]
    have h0 : u 0 + v 0 = z := congrArg (fun w : Space (n + 1) => w 0) heq
    have hu0 := coordinate_nonnegative (fun _ => zero_lt_one) ht hu' 0
    have hv0 := coordinate_nonnegative hlam hs hv 0
    have hut := coordinate_upper_bound (fun _ => zero_lt_one) ht hu' 0
    have hvs := coordinate_upper_bound hlam hs hv 0
    constructor <;> nlinarith

theorem firstSection_sum_empty {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) {t s z : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hz : z ∉ Icc (0 : ℝ) (t + s * lam 0)) :
    firstSection (t • body (n + 1) + s • axisBody lam) z = ∅ := by
  first
  | apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    exact hz (firstSection_sum_support hlam ht hs hne)

theorem firstSection_sum_lower {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmin : ∀ i : Fin n, lam 0 ≤ lam i.succ)
    {t s z : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hz0 : 0 ≤ z) (hzt : z ≤ t) :
    firstSection (t • body (n + 1) + s • axisBody lam) z =
      ((t - z) • body n + s • axisBody (Fin.tail lam) : Body n) := by
  first
  | have hcontain : lam 0 • body n ≤ axisBody (Fin.tail lam) :=
      scaled_simplex_subset_axisBody (fun i => hlam i.succ) (hlam 0).le hmin
    ext x
    constructor
    · rintro ⟨u, hu, v, hv, heq⟩
      have hu' : u ∈ t • axisBody (fun _ : Fin (n + 1) => 1) := by
        first
        | rwa [axisBody_one]
      have hu0 := coordinate_nonnegative (fun _ => zero_lt_one) ht hu' 0
      have hv0 := coordinate_nonnegative hlam hs hv 0
      have hut : u 0 ≤ t := by
        first
        | simpa only [mul_one] using coordinate_upper_bound (fun _ => zero_lt_one) ht hu' 0
      have hvs := coordinate_upper_bound hlam hs hv 0
      have h0 : u 0 + v 0 = z := congrArg (fun w : Space (n + 1) => w 0) heq
      have htail : Fin.tail u + Fin.tail v = x := by
        first
        | funext i
          exact congrArg (fun w : Space (n + 1) => w i.succ) heq
      have husection : Fin.tail u ∈ (t - u 0) • body n := by
        first
        | have h := Set.ext_iff.mp (section_smul_axisBody (fun _ => zero_lt_one) ht hu0
            (by simpa only [mul_one] using hut)) (Fin.tail u)
          have hone : Fin.tail (fun _ : Fin (n + 1) => (1 : ℝ)) =
              (fun _ : Fin n => (1 : ℝ)) := rfl
          simp only [hone, axisBody_one, div_one, Set.mem_setOf_eq,
            ← ConvexBody.coe_smul] at h
          apply Iff.mp h
          simpa only [axisBody_one, Fin.cons_self_tail] using hu'
      have hvsection : Fin.tail v ∈ (s - v 0 / lam 0) • axisBody (Fin.tail lam) := by
        first
        | apply (Set.ext_iff.mp (section_smul_axisBody hlam hs hv0 hvs) (Fin.tail v)).mp
          change Fin.cons (v 0) (Fin.tail v) ∈
            ((s • axisBody lam : Body (n + 1)) : Set (Space (n + 1)))
          rw [Fin.cons_self_tail]
          exact hv
      have htransfer := transfer_summand (body n) (axisBody (Fin.tail lam))
        (hlam 0) hcontain (sub_nonneg.mpr hzt) hv0
        ((div_le_iff₀ (hlam 0)).mpr hvs)
      have harith : (t - z) + v 0 = t - u 0 := by linarith
      rw [harith] at htransfer
      exact htransfer ⟨Fin.tail u, husection, Fin.tail v, hvsection, htail⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      have hu' : Fin.cons z u ∈ t • body (n + 1) := by
        first
        | have h := Set.ext_iff.mp (section_smul_axisBody (fun _ : Fin (n + 1) => zero_lt_one)
            ht hz0 (by simpa only [mul_one] using hzt)) u
          have hone : Fin.tail (fun _ : Fin (n + 1) => (1 : ℝ)) =
              (fun _ : Fin n => (1 : ℝ)) := rfl
          simp only [hone, axisBody_one, div_one, Set.mem_setOf_eq,
            ← ConvexBody.coe_smul] at h
          apply Iff.mpr h
          change u ∈ (t - z) • body n
          exact hu
      have hv' : Fin.cons 0 v ∈ s • axisBody lam := by
        first
        | apply (Set.ext_iff.mp (section_smul_axisBody hlam hs le_rfl
            (mul_nonneg hs (hlam 0).le)) v).mpr
          simp only [zero_div, sub_zero]
          change v ∈ s • axisBody (Fin.tail lam)
          exact hv
      refine ⟨Fin.cons z u, hu', Fin.cons 0 v, hv', ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => exact congrFun huv i

theorem firstSection_sum_upper {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmin : ∀ i : Fin n, lam 0 ≤ lam i.succ)
    {t s z : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (htz : t ≤ z)
    (hzs : z ≤ t + s * lam 0) :
    firstSection (t • body (n + 1) + s • axisBody lam) z =
      (s - (z - t) / lam 0) • (axisBody (Fin.tail lam) : Set (Space n)) := by
  first
  | have hcontain : lam 0 • body n ≤ axisBody (Fin.tail lam) :=
      scaled_simplex_subset_axisBody (fun i => hlam i.succ) (hlam 0).le hmin
    have hr : 0 ≤ s - (z - t) / lam 0 :=
      sub_nonneg.mpr ((div_le_iff₀ (hlam 0)).mpr (by linarith))
    ext x
    constructor
    · rintro ⟨u, hu, v, hv, heq⟩
      have hu' : u ∈ t • axisBody (fun _ : Fin (n + 1) => 1) := by
        first
        | rwa [axisBody_one]
      have hu0 := coordinate_nonnegative (fun _ => zero_lt_one) ht hu' 0
      have hv0 := coordinate_nonnegative hlam hs hv 0
      have hut : u 0 ≤ t := by
        first
        | simpa only [mul_one] using coordinate_upper_bound (fun _ => zero_lt_one) ht hu' 0
      have hvs := coordinate_upper_bound hlam hs hv 0
      have h0 : u 0 + v 0 = z := congrArg (fun w : Space (n + 1) => w 0) heq
      have htail : Fin.tail u + Fin.tail v = x := by
        first
        | funext i
          exact congrArg (fun w : Space (n + 1) => w i.succ) heq
      have husection : Fin.tail u ∈ (t - u 0) • body n := by
        first
        | have h := Set.ext_iff.mp (section_smul_axisBody (fun _ => zero_lt_one) ht hu0
            (by simpa only [mul_one] using hut)) (Fin.tail u)
          have hone : Fin.tail (fun _ : Fin (n + 1) => (1 : ℝ)) =
              (fun _ : Fin n => (1 : ℝ)) := rfl
          simp only [hone, axisBody_one, div_one, Set.mem_setOf_eq,
            ← ConvexBody.coe_smul] at h
          apply Iff.mp h
          simpa only [axisBody_one, Fin.cons_self_tail] using hu'
      have hvsection : Fin.tail v ∈ (s - v 0 / lam 0) • axisBody (Fin.tail lam) := by
        first
        | apply (Set.ext_iff.mp (section_smul_axisBody hlam hs hv0 hvs) (Fin.tail v)).mp
          change Fin.cons (v 0) (Fin.tail v) ∈
            ((s • axisBody lam : Body (n + 1)) : Set (Space (n + 1)))
          rw [Fin.cons_self_tail]
          exact hv
      have hδb : (t - u 0) / lam 0 ≤ s - (z - t) / lam 0 := by
        first
        | have hvs' := (div_le_iff₀ (hlam 0)).mpr hvs
          have hid : (t - u 0) / lam 0 + (z - t) / lam 0 = v 0 / lam 0 := by
            rw [← add_div]
            congr 1
            linarith
          linarith
      have htransfer := transfer_summand (body n) (axisBody (Fin.tail lam))
        (hlam 0) hcontain (a := 0) le_rfl (sub_nonneg.mpr hut) hδb
      have harith : s - (z - t) / lam 0 - (t - u 0) / lam 0 = s - v 0 / lam 0 := by
        first
        | rw [sub_sub, ← add_div]
          congr 2
          linarith
      simp only [zero_add, body_zero_smul, harith] at htransfer
      exact htransfer ⟨Fin.tail u, husection, Fin.tail v, hvsection, htail⟩
    · intro hx
      have hu : Fin.cons t (0 : Space n) ∈ t • body (n + 1) := by
        first
        | refine ⟨Pi.single (0 : Fin (n + 1)) 1, coordinate_mem_simplex 0, ?_⟩
          funext i
          cases i using Fin.cases <;> simp [Pi.single_apply]
      have hv : Fin.cons (z - t) x ∈ s • axisBody lam := by
        first
        | apply (Set.ext_iff.mp (section_smul_axisBody hlam hs (sub_nonneg.mpr htz)
            (by linarith)) x).mpr
          exact hx
      refine ⟨Fin.cons t 0, hu, Fin.cons (z - t) x, hv, ?_⟩
      funext i
      cases i using Fin.cases <;> simp

end VolumePolynomials.AxisSimplex
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/AxisSimplexSections.lean -/

/- BEGIN SOURCE: VolumePolynomials/AxisSimplexVolume.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Actual volume recurrence for ordered axis simplices

The coordinate splitting is the measure-preserving equivalence already
proved for product Lebesgue measure. Fubini and the exact section identities
give the recurrence in Appendix A, including zero Minkowski coefficients.
The axis lengths are strictly positive here; the final polynomial identity
extends to nonnegative lengths by Hausdorff continuity.
-/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.AxisSimplex

open SimplexCoordinates

theorem firstSection_measurable {n : ℕ} (K : Body (n + 1)) (z : ℝ) :
    MeasurableSet (firstSection K z) := by
  first
  | have hc : Continuous (fun x : Space n => (Fin.cons z x : Space (n + 1))) := by
      first
      | apply continuous_pi
        intro i
        cases i using Fin.cases with
        | zero => exact continuous_const
        | succ i => exact continuous_apply i
    exact K.isCompact.measurableSet.preimage hc.measurable

/-- Both the integrability assertion and the equality concern the actual
Lebesgue volumes of the coordinate sections. -/
theorem firstSection_fubini {n : ℕ} (K : Body (n + 1)) :
    Integrable (fun z : ℝ => volume.real (firstSection K z)) ∧
      bodyVolume K = ∫ z : ℝ, volume.real (firstSection K z) := by
  first
  | let e : ℝ × Space n ≃ᵐ Space (n + 1) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have he : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
    have he_apply (z : ℝ) (x : Space n) : e (z, x) = (Fin.cons z x : Space (n + 1)) := by
      first
      | change Fin.insertNth 0 z x = (Fin.cons z x : Space (n + 1))
        exact Fin.insertNth_zero' z x
    let f : Space (n + 1) → ℝ := (K : Set (Space (n + 1))).indicator (fun _ => 1)
    have hf : Integrable f :=
      (integrableOn_const K.isCompact.measure_ne_top).integrable_indicator
        K.isCompact.measurableSet
    have hfe : Integrable (f ∘ e) ((volume : Measure ℝ).prod (volume : Measure (Space n))) := by
      first
      | simpa only [← Measure.volume_eq_prod] using he.integrable_comp_of_integrable hf
    have hinner (z : ℝ) : (∫ x : Space n, f (e (z, x))) =
        volume.real (firstSection K z) := by
      first
      | simp only [he_apply]
        change (∫ x : Space n, (firstSection K z).indicator (fun _ => (1 : ℝ)) x) = _
        rw [integral_indicator (firstSection_measurable K z), setIntegral_const]
        simp only [smul_eq_mul, mul_one]
    have htotal : (∫ x : Space (n + 1), f x) = bodyVolume K := by
      first
      | rw [integral_indicator K.isCompact.measurableSet, setIntegral_const]
        simp only [smul_eq_mul, mul_one, bodyVolume]
    constructor
    · simpa only [Function.comp_apply, hinner] using hfe.integral_prod_left
    · have hp := integral_prod (f ∘ e) hfe
      rw [← Measure.volume_eq_prod] at hp
      simpa only [Function.comp_apply, he.integral_comp' f, htotal, hinner] using hp

theorem integral_upper_section_power (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (t s : ℝ) :
    (∫ z in t..t + s * lam, (s - (z - t) / lam) ^ n) =
      lam * s ^ (n + 1) / (n + 1) := by
  first
  | have hshift := intervalIntegral.integral_comp_sub_right
      (fun w : ℝ => (s - w / lam) ^ n) t (a := t) (b := t + s * lam)
    simp only [sub_self, add_sub_cancel_left] at hshift
    rw [hshift, intervalIntegral.integral_comp_sub_div (fun w : ℝ => w ^ n) hlam.ne' s]
    have hcancel : s * lam / lam = s := mul_div_cancel_right₀ s hlam.ne'
    rw [hcancel, zero_div, sub_zero, sub_self, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, smul_eq_mul]
    ring

/-- The recurrence obtained from the actual sections, with the shortest
axis listed first. -/
theorem volume_sum_recurrence {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmin : ∀ i : Fin n, lam 0 ≤ lam i.succ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    bodyVolume (t • body (n + 1) + s • axisBody lam) =
      (∫ u in 0..t, bodyVolume (u • body n + s • axisBody (Fin.tail lam))) +
        lam 0 * s ^ (n + 1) / (n + 1) * bodyVolume (axisBody (Fin.tail lam)) := by
  first
  | let K : Body (n + 1) := t • body (n + 1) + s • axisBody lam
    let f : ℝ → ℝ := fun z => volume.real (firstSection K z)
    have hf : Integrable f := (firstSection_fubini K).1
    have htop : t ≤ t + s * lam 0 := le_add_of_nonneg_right (mul_nonneg hs (hlam 0).le)
    have hsupport : ∀ z, z ∉ Icc (0 : ℝ) (t + s * lam 0) → f z = 0 := by
      first
      | intro z hz
        dsimp only [f, K]
        rw [firstSection_sum_empty hlam ht hs hz, measureReal_empty]
    have hwhole : bodyVolume K = ∫ z in 0..t + s * lam 0, f z := by
      first
      | rw [(firstSection_fubini K).2]
        change (∫ z, f z) = _
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport,
          integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (ht.trans htop)]
    have hlower : (∫ z in 0..t, f z) =
        ∫ u in 0..t, bodyVolume (u • body n + s • axisBody (Fin.tail lam)) := by
      first
      | calc
          (∫ z in 0..t, f z) = ∫ z in 0..t,
              bodyVolume ((t - z) • body n + s • axisBody (Fin.tail lam)) := by
            apply intervalIntegral.integral_congr_Ioo_of_le ht
            intro z hz
            dsimp only [f, K]
            rw [firstSection_sum_lower hlam hmin ht hs hz.1.le hz.2.le]
            rfl
          _ = _ := by
            simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
              (fun u : ℝ => bodyVolume (u • body n + s • axisBody (Fin.tail lam)))
              t (a := 0) (b := t)
    have hupper : (∫ z in t..t + s * lam 0, f z) =
        lam 0 * s ^ (n + 1) / (n + 1) * bodyVolume (axisBody (Fin.tail lam)) := by
      first
      | calc
          (∫ z in t..t + s * lam 0, f z) =
              ∫ z in t..t + s * lam 0,
                (s - (z - t) / lam 0) ^ n * bodyVolume (axisBody (Fin.tail lam)) := by
            apply intervalIntegral.integral_congr_Ioo_of_le htop
            intro z hz
            dsimp only [f, K]
            rw [firstSection_sum_upper hlam hmin ht hs hz.1.le hz.2.le]
            change bodyVolume ((s - (z - t) / lam 0) • axisBody (Fin.tail lam)) = _
            apply bodyVolume_smul
            apply sub_nonneg.mpr
            apply (div_le_iff₀ (hlam 0)).mpr
            linarith [hz.2]
          _ = _ := by rw [intervalIntegral.integral_mul_const, integral_upper_section_power n (hlam 0)]
    change bodyVolume K = _
    rw [hwhole, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (a := 0) (b := t))
      (hf.intervalIntegrable (a := t) (b := t + s * lam 0)), hlower, hupper]

theorem simplex_volume_zero : bodyVolume (body 0) = 1 := by
  first
  | have heq : simplex 0 = Icc (0 : Space 0) (fun _ => 1) := by
      first
      | ext x
        simp [simplex, Pi.le_def]
    change volume.real (simplex 0) = 1
    rw [heq]
    simp [measureReal_def, Real.volume_Icc_pi]

theorem simplex_volume (n : ℕ) : bodyVolume (body n) = 1 / (n.factorial : ℝ) := by
  first
  | induction n with
    | zero => simpa only [Nat.factorial_zero, Nat.cast_one, div_one] using simplex_volume_zero
    | succ n ih =>
        have hrec := volume_sum_recurrence (fun _ : Fin (n + 1) => zero_lt_one)
          (fun _ => le_rfl) (t := 1) (s := 0) zero_le_one le_rfl
        simp only [one_smul, body_zero_smul, add_zero,
          zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, zero_mul] at hrec
        rw [hrec]
        have hfn : (∫ u in (0 : ℝ)..1, bodyVolume (u • body n)) =
            ∫ u in (0 : ℝ)..1, u ^ n * bodyVolume (body n) := by
          first
          | apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
            intro u hu
            exact bodyVolume_smul _ hu.1.le
        rw [hfn, intervalIntegral.integral_mul_const, integral_pow, ih,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div, ← mul_inv]

theorem det_diagonalMap {n : ℕ} (lam : Fin n → ℝ) :
    LinearMap.det (diagonalMap lam).toLinearMap = ∏ i, lam i := by
  first
  | rw [← LinearMap.det_toMatrix']
    have hm : LinearMap.toMatrix' (diagonalMap lam).toLinearMap = Matrix.diagonal lam := by
      first
      | ext i j
        simp [LinearMap.toMatrix'_apply, diagonalMap, Matrix.diagonal_apply, Pi.single_apply]
    rw [hm, Matrix.det_diagonal]

theorem axisBody_volume {n : ℕ} (lam : Fin n → ℝ) :
    bodyVolume (axisBody lam) = |∏ i, lam i| / (n.factorial : ℝ) := by
  first
  | rw [axisBody, bodyVolume_map, det_diagonalMap, simplex_volume]
    ring

end VolumePolynomials.AxisSimplex
end -- closes the original EOF section from source line 12
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/AxisSimplexVolume.lean -/

/- BEGIN SOURCE: VolumePolynomials/AxisSimplexPolynomial.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# The complete two-simplex volume formula

Axes are ordered increasingly, so the product in the coefficient of
`t^(n-i) s^i` is the product of the final `i` axes. This is exactly (A.2)
after reversing the coordinate order. All nonnegative axes are included.
-/

open Set MeasureTheory Filter
open scoped Pointwise BigOperators Topology

namespace VolumePolynomials.AxisSimplex

open SimplexCoordinates

def upperProduct {n : ℕ} (lam : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n => n - i ≤ j.val), lam j

def orderedCoefficient {n : ℕ} (lam : Fin n → ℝ) (i : ℕ) : ℝ :=
  upperProduct lam i / ((n - i).factorial * i.factorial : ℕ)

def orderedValue {n : ℕ} (lam : Fin n → ℝ) (t s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), orderedCoefficient lam i * t ^ (n - i) * s ^ i

theorem upperProduct_top {n : ℕ} (lam : Fin n → ℝ) :
    upperProduct lam n = ∏ j, lam j := by
  first
  | simp [upperProduct]

theorem upperProduct_zero {n : ℕ} (lam : Fin n → ℝ) : upperProduct lam 0 = 1 := by
  first
  | have hempty : Finset.univ.filter (fun j : Fin n => n - 0 ≤ j.val) = ∅ := by
      first
      | apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have h := (Finset.mem_filter.mp hj).2
        omega
    simp only [upperProduct, hempty, Finset.prod_empty]

theorem upperProduct_tail {n i : ℕ} (lam : Fin (n + 1) → ℝ) (hi : i ≤ n) :
    upperProduct lam i = upperProduct (Fin.tail lam) i := by
  first
  | simp only [upperProduct, Finset.prod_filter, Fin.prod_univ_succ]
    have hzero : ¬n + 1 - i ≤ (0 : Fin (n + 1)).val := by simp only [Fin.val_zero]; omega
    rw [if_neg hzero, one_mul]
    apply Finset.prod_congr rfl
    intro j _
    have htest : n + 1 - i ≤ j.succ.val ↔ n - i ≤ j.val := by
      first
      | simp only [Fin.val_succ]
        omega
    simp only [htest, Fin.tail_def]

theorem orderedCoefficient_succ {n i : ℕ} (lam : Fin (n + 1) → ℝ) (hi : i ≤ n) :
    orderedCoefficient lam i = orderedCoefficient (Fin.tail lam) i / (n - i + 1) := by
  first
  | have hsub : n + 1 - i = (n - i) + 1 := by omega
    simp only [orderedCoefficient, upperProduct_tail lam hi, hsub,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub hi, div_eq_mul_inv, mul_inv_rev]
    ring

theorem orderedCoefficient_top {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    orderedCoefficient lam (n + 1) =
      lam 0 / (n + 1) * bodyVolume (axisBody (Fin.tail lam)) := by
  first
  | rw [orderedCoefficient, upperProduct_top, Fin.prod_univ_succ, axisBody_volume]
    rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => hlam i.succ))]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.one_mul, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Fin.tail_def, div_eq_mul_inv, mul_inv_rev]
    ring

theorem orderedValue_zero (lam : Fin 0 → ℝ) (t s : ℝ) : orderedValue lam t s = 1 := by
  first
  | simp [orderedValue, orderedCoefficient, upperProduct_zero]

theorem integral_orderedValue_tail {n : ℕ} (lam : Fin (n + 1) → ℝ) (t s : ℝ) :
    (∫ u in 0..t, orderedValue (Fin.tail lam) u s) =
      ∑ i ∈ Finset.range (n + 1), orderedCoefficient lam i * t ^ (n + 1 - i) * s ^ i := by
  first
  | unfold orderedValue
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        integral_pow]
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, orderedCoefficient_succ lam hin]
      simp only [zero_pow (Nat.succ_ne_zero (n - i)), sub_zero, Nat.cast_sub hin]
      ring
    · intro i _
      exact ((continuous_const.mul (continuous_id.pow (n - i))).mul continuous_const).intervalIntegrable _ _

theorem orderedValue_recurrence {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (t s : ℝ) :
    orderedValue lam t s =
      (∫ u in 0..t, orderedValue (Fin.tail lam) u s) +
        lam 0 * s ^ (n + 1) / (n + 1) * bodyVolume (axisBody (Fin.tail lam)) := by
  first
  | rw [integral_orderedValue_tail]
    unfold orderedValue
    rw [Finset.sum_range_succ]
    congr 1
    rw [orderedCoefficient_top hlam]
    simp only [Nat.sub_self, pow_zero, mul_one]
    ring

theorem volume_sum_positive {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmono : Monotone lam)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    bodyVolume (t • body n + s • axisBody lam) = orderedValue lam t s := by
  first
  | induction n generalizing t s with
    | zero =>
        have hbody : t • body 0 + s • axisBody lam = body 0 := by
          first
          | apply ConvexBody.ext
            ext x
            constructor
            · intro _
              simp [SimplexCoordinates.body, simplex]
            · intro _
              obtain ⟨y, hy⟩ := (t • body 0 + s • axisBody lam).nonempty
              simpa only [Subsingleton.elim y x] using hy
        rw [hbody, simplex_volume_zero, orderedValue_zero]
    | succ n ih =>
        have hmin : ∀ i : Fin n, lam 0 ≤ lam i.succ := fun i => hmono (Fin.zero_le _)
        rw [volume_sum_recurrence hlam hmin ht hs, orderedValue_recurrence (fun i => (hlam i).le)]
        congr 1
        apply intervalIntegral.integral_congr_Ioo_of_le ht
        intro u hu
        exact ih (fun i => hlam i.succ) (fun i j hij => hmono (Fin.succ_le_succ_iff.mpr hij))
          hu.1.le hs

theorem continuous_upperProduct (n i : ℕ) : Continuous (fun lam : Fin n → ℝ => upperProduct lam i) := by
  first
  | unfold upperProduct
    fun_prop

theorem continuous_orderedValue (n : ℕ) (t s : ℝ) :
    Continuous (fun lam : Fin n → ℝ => orderedValue lam t s) := by
  first
  | unfold orderedValue orderedCoefficient
    apply continuous_finsetSum
    intro i _
    exact (((continuous_upperProduct n i).div_const _).mul continuous_const).mul continuous_const

set_option maxHeartbeats 1000000 in
/-- Formula (A.2), including zero axis lengths. -/
theorem volume_sum {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    bodyVolume (t • body n + s • axisBody lam) = orderedValue lam t s := by
  first
  | let axes : ℝ → Fin n → ℝ := fun eps i => lam i + eps
    have hcaxes : Continuous axes := continuous_pi (fun i => continuous_const.add continuous_id)
    have hleft : Tendsto (fun eps : ℝ => bodyVolume (t • body n + s • axisBody (axes eps)))
        (𝓝[>] (0 : ℝ)) (𝓝 (bodyVolume (t • body n + s • axisBody lam))) := by
      first
      | have hK : Continuous (fun eps : ℝ => axisBody (axes eps)) :=
          (continuous_axisBody n).comp hcaxes
        have hsum : Continuous (fun eps : ℝ => t • body n + s • axisBody (axes eps)) :=
          continuous_const.fun_add (hK.fun_const_smul s)
        have hc : Continuous (fun eps : ℝ => bodyVolume (t • body n + s • axisBody (axes eps))) :=
          (continuous_bodyVolume n).comp hsum
        simpa only [axes, add_zero] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hright : Tendsto (fun eps : ℝ => orderedValue (axes eps) t s)
        (𝓝[>] (0 : ℝ)) (𝓝 (orderedValue lam t s)) := by
      first
      | simpa only [Function.comp_def, axes, add_zero] using
          (((continuous_orderedValue n t s).comp' hcaxes).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have heq : (fun eps : ℝ => bodyVolume (t • body n + s • axisBody (axes eps)))
        =ᶠ[𝓝[>] (0 : ℝ)] fun eps => orderedValue (axes eps) t s := by
      first
      | filter_upwards [self_mem_nhdsWithin] with eps heps
        exact volume_sum_positive (fun i => add_pos_of_nonneg_of_pos (hlam i) heps)
          (fun i j hij => by
            change lam i + eps ≤ lam j + eps
            linarith [hmono hij]) ht hs
    exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

theorem orderedCoefficient_eq_choose {n i : ℕ} (lam : Fin n → ℝ) (hi : i ≤ n) :
    orderedCoefficient lam i =
      1 / (n.factorial : ℝ) * (n.choose i : ℝ) * upperProduct lam i := by
  first
  | have hchoose : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
        (n.factorial : ℝ) := by
      first
      | exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    have h0 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have h1 : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have h2 : ((n - i).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
    unfold orderedCoefficient
    push_cast
    field_simp
    nlinarith [congrArg (fun q : ℝ => q * upperProduct lam i) hchoose]

theorem volume_sum_choose {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    bodyVolume (t • body n + s • axisBody lam) =
      1 / (n.factorial : ℝ) * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * upperProduct lam i * t ^ (n - i) * s ^ i := by
  first
  | rw [volume_sum hlam hmono ht hs, orderedValue, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [orderedCoefficient_eq_choose lam (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    ring

end VolumePolynomials.AxisSimplex
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/AxisSimplexPolynomial.lean -/

/- BEGIN SOURCE: VolumePolynomials/BinarySimplexRealization.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Realization from ordered positive ratios

The volume identity retains the binomial normalization used in Appendix A.
Both realizing bodies are literal diagonal images of the coordinate simplex.
The diagonal factors may differ by coordinate; this form also supports the
degenerate limiting construction without fractional powers of its parameter.
-/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.BinarySimplex

open AxisSimplex SimplexCoordinates BinarySequences

def DecreasingRatios (d : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j < d → a (j + 1) / a j ≤ a (i + 1) / a i

def ratioAxes (d : ℕ) (a : ℕ → ℝ) (j : Fin d) : ℝ :=
  a (d - j.val) / a (d - j.val - 1)

theorem decreasingRatios_of_criterion {d : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i ≤ d, 0 < a i) (hc : Criterion d a) : DecreasingRatios d a := by
  first
  | intro i j hij hjd
    exact ratios_antitone_on_interval (l := 0) (r := d)
      (fun k _ hkd => ha k hkd)
      (fun k hk hkd => by simpa only [pow_two] using hc.adjacent hk hkd)
      i j (Nat.zero_le _) hij hjd

theorem ratioAxes_pos {d : ℕ} {a : ℕ → ℝ} (ha : ∀ i ≤ d, 0 < a i) :
    ∀ j : Fin d, 0 < ratioAxes d a j := by
  first
  | intro j
    exact div_pos (ha _ (Nat.sub_le _ _)) (ha _ (by omega))

theorem ratioAxes_monotone {d : ℕ} {a : ℕ → ℝ} (hr : DecreasingRatios d a) :
    Monotone (ratioAxes d a) := by
  first
  | intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hval : i.val ≤ j.val := hij
    have h := hr (d - j.val - 1) (d - i.val - 1) (by omega) (by omega)
    have hei : d - i.val - 1 + 1 = d - i.val := by omega
    have hej : d - j.val - 1 + 1 = d - j.val := by omega
    simpa only [hei, hej, ratioAxes] using h

theorem upperProduct_succ {d i : ℕ} (lam : Fin d → ℝ) (hi : i < d) :
    upperProduct lam (i + 1) = lam ⟨d - i - 1, by omega⟩ * upperProduct lam i := by
  first
  | let j : Fin d := ⟨d - i - 1, by omega⟩
    have hset : Finset.univ.filter (fun k : Fin d => d - (i + 1) ≤ k.val) =
        insert j (Finset.univ.filter (fun k : Fin d => d - i ≤ k.val)) := by
      first
      | ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        have heq : k = j ↔ k.val = d - i - 1 := Fin.ext_iff
        rw [heq]
        omega
    have hj : j ∉ Finset.univ.filter (fun k : Fin d => d - i ≤ k.val) := by
      first
      | simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [j]
        omega
    simp only [upperProduct, hset, Finset.prod_insert hj, j]

theorem upperProduct_ratioAxes {d : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i ≤ d, 0 < a i) :
    ∀ i : ℕ, i ≤ d → upperProduct (ratioAxes d a) i = a i / a 0 := by
  first
  | intro i
    induction i with
    | zero =>
        intro _
        rw [upperProduct_zero, div_self (ha 0 (Nat.zero_le _)).ne']
    | succ i ih =>
        intro hid
        rw [upperProduct_succ _ (by omega), ih (by omega)]
        have hnum : d - (d - i - 1) = i + 1 := by omega
        have hden : d - (d - i - 1) - 1 = i := by omega
        simp only [ratioAxes, hnum, hden, Nat.add_sub_cancel]
        field_simp [(ha i (by omega)).ne', (ha 0 (Nat.zero_le _)).ne']

theorem map_axisBody {d : ℕ} (k lam : Fin d → ℝ) :
    mapBody (diagonalMap k) (axisBody lam) = axisBody (fun i => k i * lam i) := by
  first
  | apply ConvexBody.ext
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      ext i
      simp only [diagonalMap_apply]
      ring
    · rintro ⟨y, hy, rfl⟩
      refine ⟨diagonalMap lam y, ⟨y, hy, rfl⟩, ?_⟩
      ext i
      simp only [diagonalMap_apply]
      ring

theorem volume_sum_diagonal {d : ℕ} (k lam : Fin d → ℝ) (t s : ℝ) :
    bodyVolume (t • axisBody k + s • axisBody (fun i => k i * lam i)) =
      |∏ i, k i| * bodyVolume (t • body d + s • axisBody lam) := by
  first
  | have hmap : t • axisBody k + s • axisBody (fun i => k i * lam i) =
        mapBody (diagonalMap k) (t • body d + s • axisBody lam) := by
      first
      | rw [mapBody_add, mapBody_smul, mapBody_smul, map_axisBody]
        rfl
    rw [hmap, bodyVolume_map, det_diagonalMap]

theorem realizes_ratio_axes {d : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i ≤ d, 0 < a i) (hr : DecreasingRatios d a)
    (k : Fin d → ℝ) (hk : ∀ i, 0 < k i)
    (hprod : ∏ i, k i = (d.factorial : ℝ) * a 0) :
    Realizes d a (axisBody k) (axisBody (fun i => k i * ratioAxes d a i)) := by
  first
  | intro t s ht hs
    rw [volume_sum_diagonal, abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hk i).le)),
      hprod, volume_sum_choose (fun i => (ratioAxes_pos ha i).le) (ratioAxes_monotone hr) ht hs]
    unfold value
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [upperProduct_ratioAxes ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    have hfac : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    field_simp [hfac, (ha 0 (Nat.zero_le _)).ne']

def commonScale (d : ℕ) (b : ℝ) : ℝ := ((d.factorial : ℝ) * b) ^ ((d : ℝ)⁻¹)

theorem commonScale_pos {d : ℕ} {b : ℝ} (hb : 0 < b) : 0 < commonScale d b := by
  first
  | apply Real.rpow_pos_of_pos
    exact mul_pos (by exact_mod_cast Nat.factorial_pos d) hb

theorem commonScale_pow {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) :
    commonScale d b ^ d = (d.factorial : ℝ) * b :=
  Real.rpow_inv_natCast_pow (mul_nonneg (Nat.cast_nonneg _) hb) hd.ne'

/-- The positive part of Appendix A, as an actual realization by two
coordinate simplices. -/
theorem exists_positive_axis_realization {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ}
    (ha : ∀ i ≤ d, 0 < a i) (hc : Criterion d a) :
    ∃ k lam : Fin d → ℝ, (∀ i, 0 < k i) ∧ (∀ i, 0 < lam i) ∧
      Realizes d a (axisBody k) (axisBody lam) := by
  first
  | let C := commonScale d (a 0)
    have hC : 0 < C := commonScale_pos (ha 0 (Nat.zero_le _))
    refine ⟨fun _ => C, fun i => C * ratioAxes d a i,
      fun _ => hC, fun i => mul_pos hC (ratioAxes_pos ha i), ?_⟩
    apply realizes_ratio_axes ha (decreasingRatios_of_criterion ha hc) _ (fun _ => hC)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      commonScale_pow hd (ha 0 (Nat.zero_le _)).le

theorem value_eq_zero {d : ℕ} {a : ℕ → ℝ} (ha : ∀ i ≤ d, a i = 0) (t s : ℝ) :
    value d a t s = 0 := by
  first
  | apply Finset.sum_eq_zero
    intro i hi
    rw [ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    ring

theorem zero_axis_realization {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ}
    (ha : ∀ i ≤ d, a i = 0) :
    Realizes d a (axisBody (fun _ => 0)) (axisBody (fun _ => 0)) := by
  first
  | have hz : axisBody (fun _ : Fin d => (0 : ℝ)) = (0 : Body d) := by
      first
      | have h := axisBody_scalar (fun _ : Fin d => (1 : ℝ)) 0
        simpa only [zero_mul, body_zero_smul] using h
    have hs0 (r : ℝ) : r • (0 : Body d) = 0 := by
      calc
        r • (0 : Body d) = (r * 0) • body d := by rw [← smul_smul, body_zero_smul]
        _ = 0 := by rw [mul_zero, body_zero_smul]
    intro t s ht hs
    simp only [hz, hs0, add_zero, value_eq_zero ha]
    have h := bodyVolume_smul (body d) (r := 0) le_rfl
    simpa only [body_zero_smul, zero_pow hd.ne', zero_mul] using h

end VolumePolynomials.BinarySimplex
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BinarySimplexRealization.lean -/

/- BEGIN SOURCE: VolumePolynomials/BinaryBoundarySequences.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Positive approximation of every allowed binary zero pattern

The support interval is derived from the separated-index inequalities. The
padding is the one in Appendix A. Its ratios are proved to be ordered for
all sufficiently small positive parameters, including a support consisting
of a single coefficient.
-/

open Set Filter
open scoped BigOperators Topology

namespace VolumePolynomials.BinarySimplex

open BinarySequences

structure IntervalSupport (d : ℕ) (a : ℕ → ℝ) where
  left : ℕ
  right : ℕ
  left_le_right : left ≤ right
  right_le_degree : right ≤ d
  positive : ∀ i, left ≤ i → i ≤ right → 0 < a i
  vanishes : ∀ i ≤ d, (i < left ∨ right < i) → a i = 0

theorem intervalSupport_of_criterion {d : ℕ} {a : ℕ → ℝ}
    (hc : Criterion d a) (hne : ∃ i ≤ d, a i ≠ 0) : Nonempty (IntervalSupport d a) := by
  first
  | classical
    let S := (Finset.range (d + 1)).filter (fun i => 0 < a i)
    have hS : S.Nonempty := by
      first
      | obtain ⟨i, hid, hi⟩ := hne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          lt_of_le_of_ne (hc.1 i hid) (Ne.symm hi)⟩⟩
    let l := S.min' hS
    let r := S.max' hS
    have hlS : l ∈ S := Finset.min'_mem S hS
    have hrS : r ∈ S := Finset.max'_mem S hS
    have hlr : l ≤ r := Finset.min'_le_max' S hS
    have hrd : r ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hrS).1)
    have hlpos : 0 < a l := (Finset.mem_filter.mp hlS).2
    have hrpos : 0 < a r := (Finset.mem_filter.mp hrS).2
    refine ⟨⟨l, r, hlr, hrd, ?_, ?_⟩⟩
    · intro i hli hir
      exact hc.noInternalZeros l i r hli hir hrd hlpos hrpos
    · intro i hid hout
      apply le_antisymm _ (hc.1 i hid)
      apply le_of_not_gt
      intro hipos
      have hiS : i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hipos⟩
      have hli : l ≤ i := Finset.min'_le S i hiS
      have hir : i ≤ r := Finset.le_max' S i hiS
      rcases hout with h | h <;> omega

def padded (a : ℕ → ℝ) (l r : ℕ) (eps : ℝ) (i : ℕ) : ℝ :=
  if i < l then a l * eps ^ (l - i)
  else if r < i then a r * eps ^ (i - r)
  else a i

theorem padded_eq_left (a : ℕ → ℝ) {l r i : ℕ} (hlr : l ≤ r) (hi : i ≤ l) (eps : ℝ) :
    padded a l r eps i = a l * eps ^ (l - i) := by
  first
  | by_cases hil : i < l
    · simp only [padded, if_pos hil]
    · have heq : i = l := by omega
      subst i
      simp [padded, not_lt_of_ge hlr]

theorem padded_eq_right (a : ℕ → ℝ) {l r i : ℕ} (hlr : l ≤ r) (hi : r ≤ i) (eps : ℝ) :
    padded a l r eps i = a r * eps ^ (i - r) := by
  first
  | by_cases hri : r < i
    · simp only [padded, if_neg (by omega : ¬i < l), if_pos hri]
    · have heq : i = r := by omega
      subst i
      simp [padded, not_lt_of_ge hlr]

theorem padded_eq_middle (a : ℕ → ℝ) {l r i : ℕ}
    (hli : l ≤ i) (hir : i ≤ r) (eps : ℝ) : padded a l r eps i = a i := by
  first
  | simp only [padded, if_neg (not_lt_of_ge hli), if_neg (not_lt_of_ge hir)]

theorem IntervalSupport.padded_pos {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a)
    {eps : ℝ} (heps : 0 < eps) : ∀ i ≤ d, 0 < padded a h.left h.right eps i := by
  first
  | intro i hid
    by_cases hil : i < h.left
    · rw [padded_eq_left a h.left_le_right hil.le]
      exact mul_pos (h.positive _ le_rfl h.left_le_right) (pow_pos heps _)
    by_cases hri : h.right < i
    · rw [padded_eq_right a h.left_le_right hri.le]
      exact mul_pos (h.positive _ h.left_le_right le_rfl) (pow_pos heps _)
    rw [padded_eq_middle a (by omega) (by omega)]
    exact h.positive i (by omega) (by omega)

theorem padded_ratio_left {a : ℕ → ℝ} {l r i : ℕ} (hlr : l ≤ r)
    (ha : 0 < a l) (hi : i < l) {eps : ℝ} (heps : 0 < eps) :
    padded a l r eps (i + 1) / padded a l r eps i = 1 / eps := by
  first
  | rw [padded_eq_left a hlr (by omega), padded_eq_left a hlr hi.le]
    have hpow : l - i = (l - (i + 1)) + 1 := by omega
    rw [hpow, pow_succ]
    field_simp [ha.ne', heps.ne', pow_ne_zero _ heps.ne']

theorem padded_ratio_middle (a : ℕ → ℝ) {l r i : ℕ}
    (hli : l ≤ i) (hir : i < r) (eps : ℝ) :
    padded a l r eps (i + 1) / padded a l r eps i = a (i + 1) / a i := by
  first
  | rw [padded_eq_middle a (by omega) (by omega), padded_eq_middle a hli hir.le]

theorem padded_ratio_right {a : ℕ → ℝ} {l r i : ℕ} (hlr : l ≤ r)
    (ha : 0 < a r) (hi : r ≤ i) {eps : ℝ} (heps : 0 < eps) :
    padded a l r eps (i + 1) / padded a l r eps i = eps := by
  first
  | rw [padded_eq_right a hlr (by omega), padded_eq_right a hlr hi]
    have hpow : i + 1 - r = (i - r) + 1 := by omega
    rw [hpow, pow_succ]
    field_simp [ha.ne', heps.ne', pow_ne_zero _ heps.ne']

theorem padded_decreasingRatios {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a)
    (hc : Criterion d a) {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hsmall : ∀ i : ℕ, h.left ≤ i → i < h.right →
      eps ≤ a (i + 1) / a i ∧ a (i + 1) / a i ≤ 1 / eps) :
    DecreasingRatios d (padded a h.left h.right eps) := by
  first
  | intro i j hij hjd
    have hrd := h.right_le_degree
    have hlpos := h.positive h.left le_rfl h.left_le_right
    have hrpos := h.positive h.right h.left_le_right le_rfl
    by_cases hjl : j < h.left
    · rw [padded_ratio_left h.left_le_right hlpos hjl heps,
        padded_ratio_left h.left_le_right hlpos (by omega) heps]
    by_cases hri : h.right ≤ i
    · rw [padded_ratio_right h.left_le_right hrpos hri heps,
        padded_ratio_right h.left_le_right hrpos (by omega) heps]
    by_cases hil : i < h.left
    · rw [padded_ratio_left h.left_le_right hlpos hil heps]
      by_cases hjr : j < h.right
      · rw [padded_ratio_middle a (by omega) hjr]
        exact (hsmall j (by omega) hjr).2
      · rw [padded_ratio_right h.left_le_right hrpos (by omega) heps]
        apply (le_div_iff₀ heps).mpr
        nlinarith
    have hli : h.left ≤ i := by omega
    have hir : i < h.right := by omega
    rw [padded_ratio_middle a hli hir]
    by_cases hjr : j < h.right
    · rw [padded_ratio_middle a (by omega) hjr]
      exact ratios_antitone_on_interval h.positive
        (fun k hlk hkr => hc.adjacent (by omega) (by omega)) i j hli hij hjr
    · rw [padded_ratio_right h.left_le_right hrpos (by omega) heps]
      exact (hsmall i hli hir).1

theorem eventually_padding_bounds {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a) :
    ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), 0 < eps ∧ eps ≤ 1 ∧
      ∀ i : ℕ, h.left ≤ i → i < h.right →
        eps ≤ a (i + 1) / a i ∧ a (i + 1) / a i ≤ 1 / eps := by
  first
  | have hfinite : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
        ∀ i : Fin d, h.left ≤ i.val → i.val < h.right →
          eps ≤ a (i.val + 1) / a i.val ∧ a (i.val + 1) / a i.val ≤ 1 / eps := by
      first
      | apply Filter.eventually_all.mpr
        intro i
        by_cases hli : h.left ≤ i.val
        · by_cases hir : i.val < h.right
          · have hratio : 0 < a (i.val + 1) / a i.val :=
              div_pos (h.positive _ (by omega) (by omega)) (h.positive _ hli hir.le)
            filter_upwards [(eventually_lt_nhds hratio).filter_mono nhdsWithin_le_nhds,
              (eventually_lt_nhds (one_div_pos.mpr hratio)).filter_mono nhdsWithin_le_nhds,
              self_mem_nhdsWithin] with eps he1 he2 hepos
            intro _ _
            refine ⟨he1.le, (le_div_iff₀ hepos).mpr ?_⟩
            have hm := (lt_div_iff₀ hratio).mp he2
            nlinarith
          · exact Filter.Eventually.of_forall (fun _ _ hi => False.elim (hir hi))
        · exact Filter.Eventually.of_forall (fun _ hi _ => False.elim (hli hi))
    filter_upwards [hfinite, self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with eps hbounds heps heps1
    refine ⟨heps, heps1.le, ?_⟩
    intro i hli hir
    exact hbounds ⟨i, hir.trans_le h.right_le_degree⟩ hli hir

theorem eventually_padded_decreasingRatios {d : ℕ} {a : ℕ → ℝ}
    (h : IntervalSupport d a) (hc : Criterion d a) :
    ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
      DecreasingRatios d (padded a h.left h.right eps) := by
  first
  | filter_upwards [eventually_padding_bounds h] with eps heps
    exact padded_decreasingRatios h hc heps.1 heps.2.1 heps.2.2

theorem continuous_padded (a : ℕ → ℝ) (l r i : ℕ) :
    Continuous (fun eps : ℝ => padded a l r eps i) := by
  first
  | unfold padded
    split_ifs <;> fun_prop

theorem IntervalSupport.padded_zero {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a)
    {i : ℕ} (hi : i ≤ d) : padded a h.left h.right 0 i = a i := by
  first
  | by_cases hil : i < h.left
    · rw [padded_eq_left a h.left_le_right hil.le,
        zero_pow (by omega : h.left - i ≠ 0), mul_zero,
        h.vanishes i hi (Or.inl hil)]
    by_cases hri : h.right < i
    · rw [padded_eq_right a h.left_le_right hri.le,
        zero_pow (by omega : i - h.right ≠ 0), mul_zero,
        h.vanishes i hi (Or.inr hri)]
    exact padded_eq_middle a (by omega) (by omega) 0

theorem value_padded_tendsto {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a) (t s : ℝ) :
    Tendsto (fun eps : ℝ => value d (padded a h.left h.right eps) t s)
      (𝓝[>] (0 : ℝ)) (𝓝 (value d a t s)) := by
  first
  | have hc : Continuous (fun eps : ℝ => value d (padded a h.left h.right eps) t s) := by
      first
      | unfold value
        apply continuous_finsetSum
        intro i _
        exact (((continuous_padded a h.left h.right i).const_mul _).mul continuous_const).mul continuous_const
    have hz : value d (padded a h.left h.right 0) t s = value d a t s := by
      first
      | apply Finset.sum_congr rfl
        intro i hi
        rw [h.padded_zero (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    simpa only [hz] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

end VolumePolynomials.BinarySimplex
end -- closes the original EOF section from source line 10
end -- closes the original EOF section from source line 7
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BinaryBoundarySequences.lean -/

/- BEGIN SOURCE: VolumePolynomials/BinaryBoundaryRealization.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Degenerate simplex realizations

The two approximating simplices have axis lengths affine in the small
parameter. Their limits are exactly the two possibly degenerate simplices
in (A.3), with coordinate order reversed. Their volume identity passes to
the limit for every pair of nonnegative Minkowski weights.
-/

open Set MeasureTheory Filter
open scoped Pointwise BigOperators Topology

namespace VolumePolynomials.BinarySimplex

open AxisSimplex BinarySequences

def leftAxes (d l : ℕ) (C eps : ℝ) (j : Fin d) : ℝ :=
  C * if d - j.val ≤ l then eps else 1

def rightAxes (d l r : ℕ) (C : ℝ) (a : ℕ → ℝ) (eps : ℝ) (j : Fin d) : ℝ :=
  if d - j.val ≤ l then C
  else if d - j.val ≤ r then C * (a (d - j.val) / a (d - j.val - 1))
  else C * eps

theorem card_last_axes {d l : ℕ} (hl : l ≤ d) :
    (Finset.univ.filter (fun j : Fin d => d - j.val ≤ l)).card = l := by
  first
  | by_cases hl0 : l = 0
    · subst l
      have he : Finset.univ.filter (fun j : Fin d => d - j.val ≤ 0) = ∅ := by
        first
        | apply Finset.eq_empty_iff_forall_notMem.mpr
          intro j hj
          have h := (Finset.mem_filter.mp hj).2
          have hjlt := j.isLt
          omega
      simp only [he, Finset.card_empty]
    · have hlt : d - l < d := by omega
      let b : Fin d := ⟨d - l, hlt⟩
      have he : Finset.univ.filter (fun j : Fin d => d - j.val ≤ l) = Finset.Ici b := by
        first
        | ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
          change d - j.val ≤ l ↔ d - l ≤ j.val
          have hjlt := j.isLt
          omega
      rw [he, Fin.card_Ici]
      change d - (d - l) = l
      omega

theorem prod_leftAxes {d l : ℕ} (hl : l ≤ d) (C eps : ℝ) :
    ∏ j, leftAxes d l C eps j = C ^ d * eps ^ l := by
  first
  | simp only [leftAxes, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Finset.prod_filter, Finset.prod_const, card_last_axes hl]

theorem leftAxes_pos {d l : ℕ} {C eps : ℝ} (hC : 0 < C) (heps : 0 < eps) :
    ∀ j : Fin d, 0 < leftAxes d l C eps j := by
  first
  | intro j
    unfold leftAxes
    split_ifs <;> positivity

theorem rightAxes_eq_ratio {d : ℕ} {a : ℕ → ℝ} (h : IntervalSupport d a)
    {eps : ℝ} (heps : 0 < eps) (C : ℝ) (j : Fin d) :
    rightAxes d h.left h.right C a eps j =
      leftAxes d h.left C eps j * ratioAxes d (padded a h.left h.right eps) j := by
  first
  | have hjlt := j.isLt
    have hindex : d - j.val - 1 + 1 = d - j.val := by omega
    by_cases hjl : d - j.val ≤ h.left
    · have hr := padded_ratio_left h.left_le_right
        (h.positive _ le_rfl h.left_le_right) (i := d - j.val - 1) (by omega) heps
      rw [hindex] at hr
      simp only [rightAxes, leftAxes, if_pos hjl, ratioAxes, hr]
      field_simp [heps.ne']
    · by_cases hjr : d - j.val ≤ h.right
      · have hr := padded_ratio_middle a (l := h.left) (r := h.right)
          (i := d - j.val - 1) (by omega) (by omega) eps
        rw [hindex] at hr
        simp only [rightAxes, leftAxes, if_neg hjl, if_pos hjr, ratioAxes, hr, mul_one]
      · have hr := padded_ratio_right h.left_le_right
          (h.positive _ h.left_le_right le_rfl) (i := d - j.val - 1) (by omega) heps
        rw [hindex] at hr
        simp only [rightAxes, leftAxes, if_neg hjl, if_neg hjr, ratioAxes, hr, mul_one]

theorem padded_axis_realization {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ}
    (h : IntervalSupport d a) {eps : ℝ} (heps : 0 < eps)
    (hr : DecreasingRatios d (padded a h.left h.right eps)) :
    Realizes d (padded a h.left h.right eps)
      (axisBody (leftAxes d h.left (commonScale d (a h.left)) eps))
      (axisBody (rightAxes d h.left h.right (commonScale d (a h.left)) a eps)) := by
  first
  | let C := commonScale d (a h.left)
    have ha : 0 < a h.left := h.positive _ le_rfl h.left_le_right
    have hC : 0 < C := commonScale_pos ha
    have hprod : ∏ j, leftAxes d h.left C eps j =
        (d.factorial : ℝ) * padded a h.left h.right eps 0 := by
      first
      | rw [prod_leftAxes (h.left_le_right.trans h.right_le_degree), commonScale_pow hd ha.le,
          padded_eq_left a h.left_le_right (Nat.zero_le _), Nat.sub_zero]
        ring
    have hright : rightAxes d h.left h.right C a eps =
        fun j => leftAxes d h.left C eps j * ratioAxes d (padded a h.left h.right eps) j :=
      funext (rightAxes_eq_ratio h heps C)
    change Realizes d (padded a h.left h.right eps)
      (axisBody (leftAxes d h.left C eps)) (axisBody (rightAxes d h.left h.right C a eps))
    rw [hright]
    exact realizes_ratio_axes (h.padded_pos heps) hr _ (leftAxes_pos hC heps) hprod

theorem continuous_leftAxes (d l : ℕ) (C : ℝ) : Continuous (leftAxes d l C) := by
  first
  | apply continuous_pi
    intro j
    dsimp only [leftAxes]
    split_ifs <;> fun_prop

theorem continuous_rightAxes (d l r : ℕ) (C : ℝ) (a : ℕ → ℝ) :
    Continuous (rightAxes d l r C a) := by
  first
  | apply continuous_pi
    intro j
    dsimp only [rightAxes]
    split_ifs <;> fun_prop

set_option maxHeartbeats 1000000 in
/-- Formula (A.3), with no restriction on the support interval. -/
theorem boundary_axis_realization {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ}
    (h : IntervalSupport d a) (hc : Criterion d a) :
    Realizes d a
      (axisBody (leftAxes d h.left (commonScale d (a h.left)) 0))
      (axisBody (rightAxes d h.left h.right (commonScale d (a h.left)) a 0)) := by
  first
  | let C := commonScale d (a h.left)
    intro t s ht hs
    have hleft : Tendsto (fun eps : ℝ => bodyVolume
        (t • axisBody (leftAxes d h.left C eps) +
          s • axisBody (rightAxes d h.left h.right C a eps)))
        (𝓝[>] (0 : ℝ)) (𝓝 (bodyVolume
        (t • axisBody (leftAxes d h.left C 0) +
          s • axisBody (rightAxes d h.left h.right C a 0)))) := by
      first
      | have hK := (continuous_axisBody d).comp' (continuous_leftAxes d h.left C)
        have hL := (continuous_axisBody d).comp' (continuous_rightAxes d h.left h.right C a)
        have hsum : Continuous (fun eps : ℝ =>
            t • axisBody (leftAxes d h.left C eps) +
              s • axisBody (rightAxes d h.left h.right C a eps)) :=
          (hK.fun_const_smul t).fun_add (hL.fun_const_smul s)
        have hc : Continuous (fun eps : ℝ => bodyVolume
            (t • axisBody (leftAxes d h.left C eps) +
              s • axisBody (rightAxes d h.left h.right C a eps))) :=
          (continuous_bodyVolume d).comp hsum
        exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hright := value_padded_tendsto h t s
    have heq : (fun eps : ℝ => bodyVolume
        (t • axisBody (leftAxes d h.left C eps) +
          s • axisBody (rightAxes d h.left h.right C a eps)))
        =ᶠ[𝓝[>] (0 : ℝ)] fun eps => value d (padded a h.left h.right eps) t s := by
      first
      | filter_upwards [eventually_padded_decreasingRatios h hc, self_mem_nhdsWithin]
          with eps hrat heps
        exact padded_axis_realization hd h heps hrat t s ht hs
    exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

theorem boundary_axes_nonnegative {d : ℕ} {a : ℕ → ℝ}
    (h : IntervalSupport d a) {C : ℝ} (hC : 0 ≤ C) :
    (∀ j : Fin d, 0 ≤ leftAxes d h.left C 0 j) ∧
      (∀ j : Fin d, 0 ≤ rightAxes d h.left h.right C a 0 j) := by
  first
  | constructor
    · intro j
      unfold leftAxes
      split_ifs <;> positivity
    · intro j
      unfold rightAxes
      split_ifs with hjl hjr
      · exact hC
      · have hjlt := j.isLt
        exact mul_nonneg hC (div_nonneg
          (h.positive _ (by omega) hjr).le (h.positive _ (by omega) (by omega)).le)
      · simp only [mul_zero, le_refl]

/-- Full sufficiency in Proposition A.1: every admissible coefficient
sequence, including all zero patterns, is realized by two explicit axis
simplices. No positivity premise on the coefficients is retained. -/
theorem appendix_A_sufficiency {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ}
    (hc : Criterion d a) :
    ∃ k lam : Fin d → ℝ, (∀ i, 0 ≤ k i) ∧ (∀ i, 0 ≤ lam i) ∧
      Realizes d a (axisBody k) (axisBody lam) := by
  first
  | by_cases hz : ∀ i ≤ d, a i = 0
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl,
        zero_axis_realization hd hz⟩
    · have hne : ∃ i ≤ d, a i ≠ 0 := by simpa only [not_forall, exists_prop] using hz
      obtain ⟨h⟩ := intervalSupport_of_criterion hc hne
      let C := commonScale d (a h.left)
      have hC : 0 < C := commonScale_pos (h.positive _ le_rfl h.left_le_right)
      have hn := boundary_axes_nonnegative h hC.le
      exact ⟨leftAxes d h.left C 0, rightAxes d h.left h.right C a 0,
        hn.1, hn.2, boundary_axis_realization hd h hc⟩

end VolumePolynomials.BinarySimplex
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BinaryBoundaryRealization.lean -/

/- BEGIN SOURCE: VolumePolynomials/BinaryRealizationCriterion.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

namespace VolumePolynomials.BinarySimplex

/-- Proposition A.1, in the literal binomial normalization of the paper,
with all nonnegative weights and all degenerate zero patterns retained. -/
theorem appendix_A_realization_iff {d : ℕ} (hd : 0 < d) (a : ℕ → ℝ) :
    (∃ K L : Body d, Realizes d a K L) ↔ BinarySequences.Criterion d a := by
  first
  | constructor
    · rintro ⟨K, L, h⟩
      exact BinaryMixed.criterion_of_realizes hd h
    · intro h
      obtain ⟨k, lam, hk, hlam, hreal⟩ := appendix_A_sufficiency hd h
      exact ⟨AxisSimplex.axisBody k, AxisSimplex.axisBody lam, hreal⟩

end VolumePolynomials.BinarySimplex
end -- closes the original EOF section from source line 9
end -- closes the original EOF section from source line 6
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BinaryRealizationCriterion.lean -/

/- BEGIN SOURCE: VolumePolynomials/BinarySemialgebraic.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-! The complete semialgebraic side of Theorem 1.1, in the actual homogeneous
coefficient space. The binary set is given by the finite quadratic
inequalities of Appendix A, with its normalization justified explicitly. -/

open Set MvPolynomial

namespace VolumePolynomials

def binaryCoordinatePolynomial (d : ℕ) (i : Fin (d + 1)) :
    MvPolynomial (MultiIndex 2 d) ℝ :=
  C (1 / (d.choose i.val : ℝ)) * X (binaryIndex d i)

theorem eval_binaryCoordinatePolynomial {d : ℕ} (c : Coefficients 2 d)
    (i : Fin (d + 1)) :
    MvPolynomial.eval c (binaryCoordinatePolynomial d i) = binaryNormalizedSequence c i.val := by
  first
  | rw [binaryNormalizedSequence_apply]
    simp only [binaryCoordinatePolynomial, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    ring

abbrev BinaryAdmissiblePair (d : ℕ) :=
  {p : Fin (d + 1) × Fin (d + 1) // 1 ≤ p.1.val ∧ p.1.val ≤ p.2.val ∧ p.2.val < d}

def binaryLeftPolynomial (d : ℕ) (p : BinaryAdmissiblePair d) :
    MvPolynomial (MultiIndex 2 d) ℝ :=
  binaryCoordinatePolynomial d ⟨p.1.1.val - 1, by have h := p.1.1.isLt; omega⟩ *
    binaryCoordinatePolynomial d ⟨p.1.2.val + 1, by have h := p.2.2.2; omega⟩

def binaryRightPolynomial (d : ℕ) (p : BinaryAdmissiblePair d) :
    MvPolynomial (MultiIndex 2 d) ℝ :=
  binaryCoordinatePolynomial d p.1.1 * binaryCoordinatePolynomial d p.1.2

theorem binaryCriterion_set_eq (d : ℕ) :
    {c : Coefficients 2 d | BinarySequences.Criterion d (binaryNormalizedSequence c)} =
      (⋂ i : Fin (d + 1), {c | 0 ≤ MvPolynomial.eval c (binaryCoordinatePolynomial d i)}) ∩
      (⋂ p : BinaryAdmissiblePair d,
        {c | MvPolynomial.eval c (binaryLeftPolynomial d p) ≤
          MvPolynomial.eval c (binaryRightPolynomial d p)}) := by
  first
  | ext c
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      eval_binaryCoordinatePolynomial, binaryLeftPolynomial, binaryRightPolynomial,
      MvPolynomial.eval_mul]
    constructor
    · intro h
      refine ⟨fun i => h.1 i.val (Nat.le_of_lt_succ i.isLt), ?_⟩
      intro p
      simpa only [eval_binaryCoordinatePolynomial] using
        h.2 p.1.1.val p.1.2.val p.2.1 p.2.2.1 p.2.2.2
    · rintro ⟨hn, hp⟩
      constructor
      · intro i hid
        exact hn ⟨i, Nat.lt_succ_of_le hid⟩
      · intro i j hi hij hjd
        let p : BinaryAdmissiblePair d :=
          ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hi, hij, hjd⟩
        simpa only [p, eval_binaryCoordinatePolynomial] using hp p

theorem isSemialgebraic_binaryCriterion (d : ℕ) :
    TauCeti.IsSemialgebraic
      {c : Coefficients 2 d | BinarySequences.Criterion d (binaryNormalizedSequence c)} := by
  first
  | rw [binaryCriterion_set_eq]
    apply TauCeti.IsSemialgebraic.inter
    · exact TauCeti.IsSemialgebraic.iInter (fun i =>
        TauCeti.isSemialgebraic_eval_nonneg (binaryCoordinatePolynomial d i))
    · exact TauCeti.IsSemialgebraic.iInter (fun p =>
        TauCeti.isSemialgebraic_eval_le (binaryLeftPolynomial d p) (binaryRightPolynomial d p))

theorem twoBody_realizable_iff {d : ℕ} (hd : 0 < d) (c : Coefficients 2 d) :
    c ∈ VolumeLocus 2 d ↔ BinarySequences.Criterion d (binaryNormalizedSequence c) := by
  first
  | rw [binary_volumeLocus_iff, BinarySimplex.appendix_A_realization_iff hd]

theorem isSemialgebraic_twoBody {d : ℕ} (hd : 0 < d) :
    TauCeti.IsSemialgebraic (VolumeLocus 2 d) := by
  first
  | have heq : VolumeLocus 2 d =
        {c | BinarySequences.Criterion d (binaryNormalizedSequence c)} := by
      first
      | ext c
        exact twoBody_realizable_iff hd c
    rw [heq]
    exact isSemialgebraic_binaryCriterion d

theorem isSemialgebraic_oneBody {d : ℕ} (hd : 0 < d) :
    TauCeti.IsSemialgebraic (VolumeLocus 1 d) := by
  first
  | have heq : VolumeLocus 1 d = {c | 0 ≤ c (oneIndex d)} := by
      first
      | ext c
        exact oneBody_realizable_iff hd c
    rw [heq]
    simpa only [MvPolynomial.eval_X] using
      TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X (oneIndex d) : MvPolynomial (MultiIndex 1 d) ℝ)

theorem isSemialgebraic_volumeLocus_of_le_two {n d : ℕ}
    (hn : 1 ≤ n) (hd : 0 < d) (hn2 : n ≤ 2) :
    TauCeti.IsSemialgebraic (VolumeLocus n d) := by
  first
  | have h : n = 1 ∨ n = 2 := by omega
    rcases h with rfl | rfl
    · exact isSemialgebraic_oneBody hd
    · exact isSemialgebraic_twoBody hd

end VolumePolynomials
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/BinarySemialgebraic.lean -/

/- BEGIN SOURCE: VolumePolynomials/ExtraVariables.lean -/
section


@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# Adding point bodies and retaining all ordinary coefficients

Renaming a homogeneous polynomial into the first coordinates is a polynomial
map of coefficient spaces. Its preimage of the larger realization locus is
exactly the original locus. This transfers nonsemialgebraicity to every
larger number of bodies without assuming an image theorem.
-/

open MvPolynomial Set
open scoped BigOperators Pointwise

namespace VolumePolynomials

def extraVariables {m d : ℕ} (k : ℕ) (c : Coefficients m d) : Coefficients (m + k) d :=
  coefficientsOfPolynomial (MvPolynomial.rename (Fin.castAdd k) (coefficientPolynomial c))

theorem extraVariables_homogeneous {m d : ℕ} (k : ℕ) (c : Coefficients m d) :
    (MvPolynomial.rename (Fin.castAdd k) (coefficientPolynomial c)).IsHomogeneous d :=
  (coefficientPolynomial_homogeneous c).rename_isHomogeneous

theorem evaluate_extraVariables {m d : ℕ} (k : ℕ) (c : Coefficients m d)
    (t : Fin (m + k) → ℝ) :
    evaluate (extraVariables k c) t = evaluate c (fun i => t (Fin.castAdd k i)) := by
  first
  | rw [evaluate_eq_polynomial_eval, extraVariables,
      coefficientPolynomial_coefficientsOfPolynomial _ (extraVariables_homogeneous k c),
      MvPolynomial.eval_rename, ← evaluate_eq_polynomial_eval]
    rfl

def extraPointBodies {m d : ℕ} (k : ℕ) (K : Fin m → Body d) : Fin (m + k) → Body d :=
  Fin.addCases K (fun _ => 0)

theorem weightedSum_extraPointBodies {m d : ℕ} (k : ℕ) (K : Fin m → Body d)
    (t : Fin (m + k) → ℝ) :
    weightedSum (extraPointBodies k K) t = weightedSum K (fun i => t (Fin.castAdd k i)) := by
  first
  | have hzero (r : ℝ) : r • (0 : Body d) = 0 := by
      apply ConvexBody.ext
      change r • ({0} : Set (Space d)) = {0}
      simp
    simp only [weightedSum, Fin.sum_univ_add, extraPointBodies,
      Fin.addCases_left, Fin.addCases_right, hzero, Finset.sum_const_zero, add_zero]

theorem weightedSum_zero_extraWeights {m k d : ℕ} (K : Fin (m + k) → Body d)
    (t : Fin m → ℝ) :
    weightedSum K (Fin.addCases t (fun _ : Fin k => 0)) =
      weightedSum (fun i => K (Fin.castAdd k i)) t := by
  first
  | simp only [weightedSum, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      body_zero_smul, Finset.sum_const_zero, add_zero]

theorem Realizes.extraPointBodies {m d : ℕ} {K : Fin m → Body d} {c : Coefficients m d}
    (h : Realizes K c) (k : ℕ) : Realizes (extraPointBodies k K) (extraVariables k c) := by
  first
  | intro t ht
    rw [evaluate_extraVariables, volumeFunction, weightedSum_extraPointBodies]
    exact h (fun i => t (Fin.castAdd k i)) (fun i => ht _)

theorem Realizes.discard_extra {m k d : ℕ} {K : Fin (m + k) → Body d}
    {c : Coefficients m d} (h : Realizes K (extraVariables k c)) :
    Realizes (fun i => K (Fin.castAdd k i)) c := by
  first
  | intro t ht
    have ht' : ∀ i, (0 : ℝ) ≤ Fin.addCases t (fun _ : Fin k => (0 : ℝ)) i := by
      first
      | intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simpa only [Fin.addCases_left] using ht j
        · intro j
          simp only [Fin.addCases_right, le_refl]
    have he := h (Fin.addCases t (fun _ : Fin k => 0)) ht'
    simpa only [evaluate_extraVariables, Fin.addCases_left, volumeFunction,
      weightedSum_zero_extraWeights] using he

theorem extraVariables_mem_iff {m k d : ℕ} (c : Coefficients m d) :
    extraVariables k c ∈ VolumeLocus (m + k) d ↔ c ∈ VolumeLocus m d := by
  first
  | constructor
    · rintro ⟨K, hK⟩
      exact ⟨_, hK.discard_extra⟩
    · rintro ⟨K, hK⟩
      exact ⟨_, hK.extraPointBodies k⟩

def extraVariableCoordinate {m d : ℕ} (k : ℕ) (β : MultiIndex (m + k) d) :
    MvPolynomial (MultiIndex m d) ℝ :=
  ∑ α : MultiIndex m d,
    if Finsupp.mapDomain (Fin.castAdd k) (exponent α) = exponent β then X α else 0

theorem extraVariableCoordinate_eval {m d : ℕ} (k : ℕ) (c : Coefficients m d)
    (β : MultiIndex (m + k) d) :
    MvPolynomial.eval c (extraVariableCoordinate k β) = extraVariables k c β := by
  first
  | classical
    simp only [extraVariableCoordinate, MvPolynomial.eval_sum, eval_X, map_zero,
      extraVariables, coefficientsOfPolynomial, coefficientPolynomial, map_sum,
      MvPolynomial.coeff_sum, rename_monomial, coeff_monomial]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs <;> simp

theorem not_semialgebraic_extraVariables {m k d : ℕ}
    (h : ¬ TauCeti.IsSemialgebraic (VolumeLocus m d)) :
    ¬ TauCeti.IsSemialgebraic (VolumeLocus (m + k) d) := by
  first
  | intro hlarge
    apply h
    have hs := hlarge.preimage_eval (extraVariableCoordinate (m := m) (d := d) k)
    have heq : (fun c β => MvPolynomial.eval c (extraVariableCoordinate k β)) ⁻¹'
        VolumeLocus (m + k) d = VolumeLocus m d := by
      first
      | ext c
        simpa only [Set.mem_preimage, funext (extraVariableCoordinate_eval k c)] using
          extraVariables_mem_iff (k := k) c
    rwa [heq] at hs

theorem not_semialgebraic_volumeLocus_of_three {n d : ℕ} (hn : 3 ≤ n)
    (h3 : ¬ TauCeti.IsSemialgebraic (VolumeLocus 3 d)) :
    ¬ TauCeti.IsSemialgebraic (VolumeLocus n d) := by
  first
  | have heq : 3 + (n - 3) = n := by omega
    rw [← heq]
    exact not_semialgebraic_extraVariables (k := n - 3) h3

end VolumePolynomials
end -- closes the original EOF section from source line 11
end -- closes the original EOF section from source line 8
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/ExtraVariables.lean -/

/- BEGIN SOURCE: VolumePolynomials/CoefficientMap.lean -/
section

@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# The actual continuous coefficient map

Polynomial existence and uniqueness identify the coefficient vector of every
tuple of compact convex bodies. The definition chooses that uniquely determined
vector; it does not choose a polynomial approximation or assume mixed-volume
continuity. Continuity follows from volume continuity and the finite-dimensional
evaluation embedding proved before polynomial existence.
-/

open Set Topology

namespace VolumePolynomials

def coefficientMap {n d : ℕ} (K : Fin n → Body d) : Coefficients n d :=
  Classical.choose (exists_volume_polynomial K)

theorem coefficientMap_realizes {n d : ℕ} (K : Fin n → Body d) :
    Realizes K (coefficientMap K) :=
  Classical.choose_spec (exists_volume_polynomial K)

theorem Realizes.eq_coefficientMap {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (hc : Realizes K c) : c = coefficientMap K :=
  hc.unique (coefficientMap_realizes K)

theorem realizes_iff_eq_coefficientMap {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} : Realizes K c ↔ c = coefficientMap K :=
  ⟨Realizes.eq_coefficientMap, fun h => h.symm ▸ coefficientMap_realizes K⟩

theorem coefficientMap_nonnegative {n d : ℕ} (K : Fin n → Body d)
    (α : MultiIndex n d) : 0 ≤ coefficientMap K α :=
  (coefficientMap_realizes K).coefficients_nonnegative α

theorem evaluation_coefficientMap {n d : ℕ} (K : Fin n → Body d) :
    evaluationEmbedding n d (coefficientMap K) = volumeEvaluation K :=
  realizes_iff_evaluation_eq.mp (coefficientMap_realizes K)

theorem continuous_coefficientMap (n d : ℕ) :
    Continuous (coefficientMap (n := n) (d := d)) := by
  first
  | apply (isClosedEmbedding_evaluation n d).isEmbedding.continuous_iff.mpr
    have heq : evaluationEmbedding n d ∘ coefficientMap =
        (volumeEvaluation : (Fin n → Body d) → _) := by
      funext K
      exact evaluation_coefficientMap K
    rw [heq]
    exact continuous_volumeEvaluation n d

theorem range_coefficientMap (n d : ℕ) :
    Set.range (coefficientMap (n := n) (d := d)) = VolumeLocus n d := by
  first
  | ext c
    constructor
    · rintro ⟨K, rfl⟩
      exact ⟨K, coefficientMap_realizes K⟩
    · rintro ⟨K, hK⟩
      exact ⟨K, hK.eq_coefficientMap.symm⟩

theorem boundedVolumeLocus_eq_coefficientMap_image (n d : ℕ) (C : Set (Space d)) :
    boundedVolumeLocus n d C = coefficientMap '' boundedTuples n d C := by
  first
  | ext c
    constructor
    · rintro ⟨K, hK, hc⟩
      exact ⟨K, hK, hc.eq_coefficientMap.symm⟩
    · rintro ⟨K, hK, rfl⟩
      exact ⟨K, hK, coefficientMap_realizes K⟩

/-- Proposition 2.4 for every Hausdorff-dense class of tuples, with its
coefficient image interpreted using the actual volume polynomial. -/
theorem closure_coefficientMap_image_of_dense {n d : ℕ} (hd : 0 < d)
    {S : Set (Fin n → Body d)} (hS : Dense S) :
    closure (coefficientMap '' S) = VolumeLocus n d := by
  first
  | apply Set.Subset.antisymm
    · apply closure_minimal _ (isClosed_volumeLocus n d hd)
      rintro c ⟨K, _, rfl⟩
      exact ⟨K, coefficientMap_realizes K⟩
    · rw [← range_coefficientMap]
      exact (continuous_coefficientMap n d).range_subset_closure_image_dense hS

end VolumePolynomials
end -- closes the original EOF section from source line 8
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/CoefficientMap.lean -/

/- BEGIN SOURCE: VolumePolynomials/VolumeLipschitz.lean -/
section

@[expose] public section

set_option autoImplicit false
noncomputable section

/-!
# An explicit volume modulus on a bounded box

Coefficient nonnegativity bounds the volume added by a small Minkowski summand.
Hausdorff distance in `Space d` is the supremum norm, so its unit ball is a cube.
Combining these facts gives a rational uniform modulus for the effective nets.
This follows polynomiality; the qualitative continuity used to prove
polynomiality was established independently by dominated convergence.
-/

open Set MeasureTheory Finset Metric
open scoped Pointwise BigOperators

namespace VolumePolynomials

def coordinateCube (d : ℕ) : Body d where
  carrier := Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))
  convex' := convex_Icc _ _
  isCompact' := isCompact_Icc
  nonempty' := ⟨0, ⟨fun _ => neg_nonpos.mpr zero_le_one, fun _ => zero_le_one⟩⟩

/-- Every nonconstant power of a number in `[0,1]` is bounded by that number. -/
theorem bodyVolume_add_smul_sub_le {d : ℕ} (K L : Body d) {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    bodyVolume (K + h • L) - bodyVolume K ≤ h * bodyVolume (K + L) := by
  first
  | obtain ⟨c, hc, hr⟩ := exists_nonnegative_volume_polynomial ![K, L]
    have heval (s : ℝ) (hs : 0 ≤ s) :
        (∑ α : MultiIndex 2 d, c α * s ^ (α.1 1 : ℕ)) = bodyVolume (K + s • L) := by
      first
      | have hnonneg : ∀ i : Fin 2, 0 ≤ (![1, s] : Fin 2 → ℝ) i := by
          intro i
          fin_cases i <;> simp [hs]
        simpa [evaluate, volumeFunction, weightedSum, Fin.sum_univ_two,
          Fin.prod_univ_two] using hr ![1, s] hnonneg
    have heval0 : (∑ α : MultiIndex 2 d, c α * (0 : ℝ) ^ (α.1 1 : ℕ)) = bodyVolume K := by
      first
      | simpa only [body_zero_smul, add_zero] using heval 0 le_rfl
    have heval1 : (∑ α : MultiIndex 2 d, c α) = bodyVolume (K + L) := by
      first
      | simpa only [one_pow, mul_one, one_smul] using heval 1 zero_le_one
    rw [← heval h hh0, ← heval0, ← heval1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro α _
    by_cases hk : (α.1 1 : ℕ) = 0
    · simpa only [hk, pow_zero, mul_one, sub_self] using mul_nonneg hh0 (hc α)
    · simp only [zero_pow hk, mul_zero, sub_zero]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (pow_le_of_le_one hh0 hh1 hk) (hc α)

/-- Hausdorff control gives literal Minkowski containment in the coordinate cube. -/
theorem body_le_add_coordinateCube_of_dist_le {d : ℕ} (K L : Body d)
    {h : ℝ} (hh : 0 ≤ h) (hKL : dist K L ≤ h) : K ≤ L + h • coordinateCube d := by
  first
  | rcases hh.eq_or_lt with heq | hpos
    · have hz : h = 0 := heq.symm
      rw [hz] at hKL ⊢
      have hsame : K = L := dist_le_zero.mp hKL
      rw [hsame, body_zero_smul, add_zero]
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
      have hnorm : ‖x - y‖ ≤ h := by
        first
        | rw [← dist_eq_norm, ← hxy]
          exact (infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top).trans hKL
      let u : Space d := h⁻¹ • (x - y)
      have hu : u ∈ coordinateCube d := by
        first
        | have habs : ∀ i, |u i| ≤ 1 := by
            intro i
            have hi : |(x - y) i| ≤ h := by
              calc
                |(x - y) i| = ‖(x - y) i‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
                _ ≤ h := hnorm
            change |h⁻¹ * (x - y) i| ≤ 1
            rw [abs_mul, abs_inv, abs_of_pos hpos]
            calc
              h⁻¹ * |(x - y) i| ≤ h⁻¹ * h :=
                mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hpos.le)
              _ = 1 := inv_mul_cancel₀ hpos.ne'
          exact ⟨fun i => (abs_le.mp (habs i)).1, fun i => (abs_le.mp (habs i)).2⟩
      have hscaled : h • u = x - y := by
        first
        | simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      exact Set.mem_add.mpr ⟨y, hy, x - y, ⟨u, hu, hscaled⟩, by abel⟩

theorem bodyVolume_add_coordinateCube_le {d : ℕ} (K : Body d) {R : ℝ}
    (hR : 0 ≤ R) (hK : (K : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R)) :
    bodyVolume (K + coordinateCube d) ≤ (2 * R + 2) ^ d := by
  first
  | have hsub : ((K + coordinateCube d : Body d) : Set (Space d)) ⊆
        Icc (fun _ => -(R + 1)) (fun _ => R + 1) := by
      first
      | rintro _ ⟨x, hx, y, hy, rfl⟩
        have hx' := hK hx
        change y ∈ Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => (1 : ℝ)) at hy
        constructor
        · intro i
          change -(R + 1) ≤ x i + y i
          linarith [hx'.1 i, hy.1 i]
        · intro i
          change x i + y i ≤ R + 1
          linarith [hx'.2 i, hy.2 i]
    have hbound := measureReal_mono hsub
      (show volume (Icc (fun _ : Fin d => -(R + 1)) (fun _ => R + 1)) ≠ ⊤ from
        isCompact_Icc.measure_lt_top.ne)
    have hbox : volume.real (Icc (fun _ : Fin d => -(R + 1)) (fun _ => R + 1)) =
        (2 * R + 2) ^ d := by
      first
      | rw [measureReal_def, Real.volume_Icc_pi_toReal
          (show (fun _ : Fin d => -(R + 1)) ≤ (fun _ => R + 1) from
            fun _ => by linarith)]
        simp only [show R + 1 - -(R + 1) = 2 * R + 2 by ring,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hbound.trans_eq hbox

/-- Explicit uniform continuity of volume on all convex bodies in the box,
including arbitrarily thin and lower-dimensional ones. -/
theorem abs_bodyVolume_sub_le_of_dist_le {d : ℕ} (K L : Body d) {R h : ℝ}
    (hR : 0 ≤ R) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hK : (K : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R))
    (hL : (L : Set (Space d)) ⊆ Icc (fun _ => -R) (fun _ => R))
    (hKL : dist K L ≤ h) :
    |bodyVolume K - bodyVolume L| ≤ h * (2 * R + 2) ^ d := by
  first
  | have hforward : bodyVolume K - bodyVolume L ≤ h * (2 * R + 2) ^ d := by
      first
      | calc
          _ ≤ bodyVolume (L + h • coordinateCube d) - bodyVolume L :=
            sub_le_sub_right (bodyVolume_mono (body_le_add_coordinateCube_of_dist_le K L hh0 hKL)) _
          _ ≤ h * bodyVolume (L + coordinateCube d) := bodyVolume_add_smul_sub_le L _ hh0 hh1
          _ ≤ h * (2 * R + 2) ^ d :=
            mul_le_mul_of_nonneg_left (bodyVolume_add_coordinateCube_le L hR hL) hh0
    have hreverse : bodyVolume L - bodyVolume K ≤ h * (2 * R + 2) ^ d := by
      first
      | calc
          _ ≤ bodyVolume (K + h • coordinateCube d) - bodyVolume K :=
            sub_le_sub_right (bodyVolume_mono (body_le_add_coordinateCube_of_dist_le L K hh0
              (by rwa [dist_comm]))) _
          _ ≤ h * bodyVolume (K + coordinateCube d) := bodyVolume_add_smul_sub_le K _ hh0 hh1
          _ ≤ h * (2 * R + 2) ^ d :=
            mul_le_mul_of_nonneg_left (bodyVolume_add_coordinateCube_le K hR hK) hh0
    exact abs_le.mpr ⟨by linarith, hforward⟩

end VolumePolynomials
end -- closes the original EOF section from source line 12
end -- closes the original EOF section from source line 9
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/VolumeLipschitz.lean -/

/- BEGIN SOURCE: VolumePolynomials/PolytopeDensity.lean -/
section

@[expose] public section
set_option autoImplicit false
noncomputable section

/-!
# The coefficient locus of full-dimensional polytopes

An inscribed finite convex hull followed by arbitrarily small cube addition
approximates every convex body by a full-dimensional polytope. Consequently the
closure of the coefficient locus of such tuples is the whole realization locus.
This gives the full-dimensional-polytope clause of the threshold theorem from
the corresponding nonsemialgebraicity theorem for arbitrary convex bodies.
-/

open Set Metric Topology
open scoped Pointwise

namespace VolumePolynomials
open PolytopeGeometry

theorem coordinateCube_isFiniteHull (d : ℕ) :
    IsFiniteHull (coordinateCube d : Set (Space d)) := by
  first
  | let V : Set (Space d) := Set.pi Set.univ (fun _ => ({-1, 1} : Set ℝ))
    refine ⟨V, Set.Finite.pi (fun _ => (Set.finite_singleton (1 : ℝ)).insert (-1)), ?_⟩
    change Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) = convexHull ℝ V
    dsimp only [V]
    rw [convexHull_pi]
    simp only [convexHull_pair, segment_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num)]
    ext x
    simp only [Set.mem_Icc, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩,
      fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- The interior condition is literal ambient interior, so every body obtained
here is full dimensional even when the original body is a point. -/
theorem interior_add_smul_coordinateCube_nonempty {d : ℕ} (P : Body d)
    {t : ℝ} (ht : 0 < t) :
    (interior ((P + t • coordinateCube d : Body d) : Set (Space d))).Nonempty := by
  first
  | obtain ⟨x, hx⟩ := P.nonempty
    refine ⟨x, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨t, ht, ?_⟩)⟩
    intro y hy
    have hnorm : ‖y - x‖ ≤ t := by
      simpa only [dist_eq_norm] using (Metric.mem_ball.mp hy).le
    let u : Space d := t⁻¹ • (y - x)
    have hu : u ∈ coordinateCube d := by
      have hi (i : Fin d) : |u i| ≤ 1 := by
        have hcoord : |(y - x) i| ≤ t := by
          calc
            |(y - x) i| = ‖(y - x) i‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) i
            _ ≤ t := hnorm
        change |t⁻¹ * (y - x) i| ≤ 1
        rw [abs_mul, abs_inv, abs_of_pos ht]
        calc
          t⁻¹ * |(y - x) i| ≤ t⁻¹ * t :=
            mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr ht.le)
          _ = 1 := inv_mul_cancel₀ ht.ne'
      exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
    have hscale : t • u = y - x := by
      simp only [u, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    exact Set.mem_add.mpr ⟨x, hx, y - x, ⟨u, hu, hscale⟩, by abel⟩

def FullDimensionalPolytope {d : ℕ} (K : Body d) : Prop :=
  IsFiniteHull (K : Set (Space d)) ∧ (interior (K : Set (Space d))).Nonempty

theorem exists_near_fullDimensionalPolytope {d : ℕ} (K : Body d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Body d, FullDimensionalPolytope P ∧ dist P K < ε := by
  first
  | obtain ⟨P, hpoly, _, hPK⟩ := exists_inscribed_finiteHullBody K (half_pos hε)
    have hc : Continuous (fun t : ℝ => P + t • coordinateCube d) := by fun_prop
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0 : ℝ)))
      (ε / 2) (half_pos hε)
    let t : ℝ := δ / 2
    have ht : 0 < t := half_pos hδ
    have htδ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      exact half_lt_self hδ
    let Q : Body d := P + t • coordinateCube d
    have hQP : dist Q P < ε / 2 := by
      simpa only [body_zero_smul, add_zero] using hnear htδ
    refine ⟨Q, ⟨?_, interior_add_smul_coordinateCube_nonempty P ht⟩, ?_⟩
    · exact hpoly.add ((coordinateCube_isFiniteHull d).smul t)
    · calc
        dist Q K ≤ dist Q P + dist P K := dist_triangle Q P K
        _ < ε / 2 + ε / 2 := add_lt_add hQP hPK
        _ = ε := by ring

theorem dense_fullDimensionalPolytopes (d : ℕ) :
    Dense {K : Body d | FullDimensionalPolytope K} := by
  first
  | rw [Metric.dense_iff]
    intro K ε hε
    obtain ⟨P, hP, hPK⟩ := exists_near_fullDimensionalPolytope K hε
    exact ⟨P, hPK, hP⟩

theorem dense_fullDimensionalPolytopeTuples (n d : ℕ) :
    Dense {K : Fin n → Body d | ∀ i, FullDimensionalPolytope (K i)} := by
  first
  | simpa [Set.pi] using
      dense_pi Set.univ (fun (_ : Fin n) _ => dense_fullDimensionalPolytopes d)

def FullDimensionalPolytopeLocus (n d : ℕ) : Set (Coefficients n d) :=
  {c | ∃ K : Fin n → Body d, (∀ i, FullDimensionalPolytope (K i)) ∧ Realizes K c}

theorem fullDimensionalPolytopeLocus_eq_image (n d : ℕ) :
    FullDimensionalPolytopeLocus n d =
      coefficientMap '' {K : Fin n → Body d | ∀ i, FullDimensionalPolytope (K i)} := by
  first
  | ext c
    constructor
    · rintro ⟨K, hK, hc⟩
      exact ⟨K, hK, hc.eq_coefficientMap.symm⟩
    · rintro ⟨K, hK, rfl⟩
      exact ⟨K, hK, coefficientMap_realizes K⟩

theorem closure_fullDimensionalPolytopeLocus (n d : ℕ) (hd : 0 < d) :
    closure (FullDimensionalPolytopeLocus n d) = VolumeLocus n d := by
  first
  | rw [fullDimensionalPolytopeLocus_eq_image]
    exact closure_coefficientMap_image_of_dense hd (dense_fullDimensionalPolytopeTuples n d)

end VolumePolynomials
end -- closes the original EOF section from source line 7
end -- closes the original EOF section from source line 5
end -- closes the synthetic per-file scope
/- END SOURCE: VolumePolynomials/PolytopeDensity.lean -/

/- BEGIN SOURCE: TauCeti/Topology/LocallyConstant/Preconnected.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/



/-!
# Locally constant functions on a preconnected set

A function that is locally constant along a preconnected set takes the same value everywhere on
it. Mathlib's `IsLocallyConstant.apply_eq_of_preconnectedSpace` says this for a locally constant
function on a preconnected *space*; the statement below is the relative form, for a preconnected
subset `s` of an ambient space, with local constancy expressed by the `𝓝[s]` neighbourhood filter
rather than by passing to the subtype.

## Main declarations

* `IsPreconnected.apply_eq_of_eventually_eq`: a function whose value is locally constant along a
  preconnected set is constant along it.

The example at the end of the file spells the statement out on the interval `[0, 1] ⊆ ℝ`, where it
says that a map into a discrete space continuous on `[0, 1]` cannot take two different values
there. That is the obstruction to extending a discrete-valued map off a closed subspace of a
space that is not totally disconnected.
-/

public section

open Filter Topology

namespace IsPreconnected

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- A function that is locally constant along a preconnected set is constant along it.

This is `IsLocallyConstant.apply_eq_of_preconnectedSpace` transported to the subspace `s`, and
the special case of `IsPreconnected.induction₂` for the relation `f y = f x`. -/
theorem apply_eq_of_eventually_eq {Y : Type*} {f : X → Y} (hs : IsPreconnected s)
    (hf : ∀ t ∈ s, ∀ᶠ u in 𝓝[s] t, f u = f t) {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    f a = f b :=
  hs.induction₂ (fun x y => f y = f x) hf (fun _ _ _ _ _ _ hxy hyz => hyz.trans hxy)
    (fun _ _ _ _ => Eq.symm) hb ha

end IsPreconnected

/-- On the preconnected set `[0, 1] ⊆ ℝ`, a map into a discrete space that is continuous there
takes the same value at `0` and at `1`; continuity on a discrete-valued map is local constancy. -/
example {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] {a b : Y} (hab : a ≠ b) :
    ¬ ∃ g : ℝ → Y, ContinuousOn g (Set.Icc 0 1) ∧ g 0 = a ∧ g 1 = b := by
  first
  | rintro ⟨g, hg, rfl, rfl⟩
    -- The singleton `{g t}` is open, so its preimage is a neighbourhood of `t` within `[0, 1]`.
    have h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝[Set.Icc (0 : ℝ) 1] t, g u = g t := fun t ht =>
      (hg t ht).preimage_mem_nhdsWithin ((isOpen_discrete {g t}).mem_nhds rfl)
    exact hab (isPreconnected_Icc.apply_eq_of_eventually_eq h (by norm_num) (by norm_num))
end -- closes the original EOF section from source line 33
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Topology/LocallyConstant/Preconnected.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/SignInvariant.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Sign-invariant functions

A function `f` is *sign-invariant* on a set `s` when it has the same sign at any two points of
`s`, where the sign `SignType.sign` takes the values `-1`, `0` and `1`. In particular a function
that vanishes somewhere on `s` is sign-invariant on `s` only if it vanishes on all of `s`. This is
the invariance asked of the cells of a cylindrical algebraic decomposition adapted to a family of
polynomials: each polynomial of the family is sign-invariant on each cell.

The basic source of sign-invariance is connectedness: a function that is continuous and nowhere
zero on a preconnected set is sign-invariant there, since its sign is a continuous map to the
discrete space `SignType`.

Sign-invariance is preserved by restriction, by precomposition, and by the operations whose result
has a sign determined by the signs of the inputs: negation, products and powers.

A set on which each function of a family is sign-invariant lies inside or outside each set
described by a condition on their signs. If the sets of a cover each have this property, one sample
point from each of them realizes every sign vector that the functions take.

## Main declarations

* `TauCeti.SignInvariant`: sign-invariance of a function on a set.
* `TauCeti.signInvariant_iff_exists`: a sign-invariant function has a single sign on the set.
* `TauCeti.signInvariant_image`: sign-invariance on an image is sign-invariance of the
  composite.
* `TauCeti.SignInvariant.comp`, `TauCeti.SignInvariant.union`: precomposition with a map into
  the set, and unions of two sets that meet.
* `TauCeti.SignInvariant.neg`, `TauCeti.SignInvariant.mul`, `TauCeti.SignInvariant.pow`,
  `TauCeti.signInvariant_finsetProd`: negations, products, powers and finite products of
  sign-invariant functions are sign-invariant.
* `TauCeti.subset_or_disjoint_setOf_sign`: a set on which the functions are sign-invariant lies
  inside or outside each sign-condition set.
* `TauCeti.range_sign_sample_eq`: sample points of a cover by sets on which the functions are
  sign-invariant realize all their sign vectors.
* `IsPreconnected.signInvariant`: a continuous, nowhere-zero function on a preconnected set is
  sign-invariant.
* `IsPreconnected.signInvariant_of_eq_zero_iff`: a continuous function on a preconnected set that
  vanishes everywhere or nowhere there is sign-invariant.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1.
-/

public section

open Set

namespace TauCeti

variable {α β R : Type*}

section Preorder

variable [Zero R] [Preorder R] [DecidableLT R]

/-- A function `f` is sign-invariant on `s` if it has the same sign, possibly zero, at any two
points of `s`. -/
def SignInvariant (f : α → R) (s : Set α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, SignType.sign (f x) = SignType.sign (f y)

variable {f g : α → R} {s t : Set α}

theorem signInvariant_def :
    SignInvariant f s ↔ ∀ x ∈ s, ∀ y ∈ s, SignType.sign (f x) = SignType.sign (f y) :=
  Iff.rfl

/-- A function is sign-invariant on `s` exactly when a single sign is taken at every point of
`s`. -/
theorem signInvariant_iff_exists :
    SignInvariant f s ↔ ∃ σ : SignType, ∀ x ∈ s, SignType.sign (f x) = σ := by
  first
  | refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ x hx y hy ↦ (hσ x hx).trans (hσ y hy).symm⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp⟩
    · exact ⟨SignType.sign (f x), fun y hy ↦ h y hy x hx⟩

theorem SignInvariant.mono (h : SignInvariant f t) (hst : s ⊆ t) : SignInvariant f s :=
  fun x hx y hy ↦ h x (hst hx) y (hst hy)

theorem SignInvariant.congr (h : SignInvariant f s) (hfg : EqOn f g s) : SignInvariant g s :=
  fun x hx y hy ↦ by rw [← hfg hx, ← hfg hy]; exact h x hx y hy

/-- Sign-invariance on an image is sign-invariance of the composite on the source set. -/
theorem signInvariant_image {u : β → α} {s : Set β} :
    SignInvariant f (u '' s) ↔ SignInvariant (f ∘ u) s := by
  first
  | simp [SignInvariant]

/-- Sign-invariance is preserved by precomposition with a map into the set. -/
theorem SignInvariant.comp (h : SignInvariant f t) {u : β → α} {s : Set β} (hu : MapsTo u s t) :
    SignInvariant (f ∘ u) s :=
  fun x hx y hy ↦ h (u x) (hu hx) (u y) (hu hy)

/-- Sign-invariance on two sets that meet is sign-invariance on their union. -/
theorem SignInvariant.union (hs : SignInvariant f s) (ht : SignInvariant f t)
    (hst : (s ∩ t).Nonempty) : SignInvariant f (s ∪ t) := by
  first
  | obtain ⟨z, hzs, hzt⟩ := hst
    have key : ∀ x ∈ s ∪ t, SignType.sign (f x) = SignType.sign (f z) := by
      rintro x (hx | hx)
      exacts [hs x hx z hzs, ht x hx z hzt]
    exact fun x hx y hy ↦ (key x hx).trans (key y hy).symm

/-- A function is sign-invariant on a set containing at most one point. -/
theorem _root_.Set.Subsingleton.signInvariant (hs : s.Subsingleton) : SignInvariant f s :=
  fun x hx y hy ↦ by rw [hs hx hy]

@[simp]
theorem signInvariant_empty : SignInvariant f ∅ :=
  subsingleton_empty.signInvariant

@[simp]
theorem signInvariant_singleton (a : α) : SignInvariant f {a} :=
  subsingleton_singleton.signInvariant

/-- A constant function is sign-invariant on every set. -/
@[simp]
theorem signInvariant_const (c : R) : SignInvariant (fun _ : α ↦ c) s :=
  fun _ _ _ _ ↦ rfl

/-! ### Sign conditions -/

section SignCondition

variable {ι : Type*} {f : ι → α → R}

/-- If each function `f i` is sign-invariant on `t`, then `t` lies inside or outside every set
described by a condition on the signs of the `f i`. -/
theorem subset_or_disjoint_setOf_sign (hf : ∀ i, SignInvariant (f i) t)
    (Φ : (ι → SignType) → Prop) :
    t ⊆ {x | Φ fun i ↦ SignType.sign (f i x)} ∨
      Disjoint t {x | Φ fun i ↦ SignType.sign (f i x)} := by
  first
  | by_cases h : ∃ x ∈ t, Φ fun i ↦ SignType.sign (f i x)
    · obtain ⟨x, hx, hΦ⟩ := h
      refine .inl fun y hy ↦ ?_
      rwa [mem_ofPred_eq, funext fun i ↦ hf i y hy x hx]
    · exact .inr <| disjoint_left.2 fun x hx hΦ ↦ h ⟨x, hx, hΦ⟩

/-- **Sample points realize all sign conditions.** Let the functions `f i` be sign-invariant on
each set of a family `𝒞` covering `α`, and pick a sample point `x E` in each `E ∈ 𝒞`. Then the
sign vectors of the `f i` at the sample points are exactly the sign vectors they take on `α`. -/
theorem range_sign_sample_eq {𝒞 : Set (Set α)} (h𝒞 : ⋃₀ 𝒞 = univ)
    (hf : ∀ i, ∀ E ∈ 𝒞, SignInvariant (f i) E) (x : 𝒞 → α) (hx : ∀ E : 𝒞, x E ∈ (E : Set α)) :
    (range fun E i ↦ SignType.sign (f i (x E))) = range fun y i ↦ SignType.sign (f i y) := by
  first
  | refine (range_comp_subset_range x fun y i ↦ SignType.sign (f i y)).antisymm ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨E, hE, hy⟩ := mem_sUnion.1 (h𝒞 ▸ mem_univ y)
    exact ⟨⟨E, hE⟩, funext fun i ↦ hf i E hE _ (hx ⟨E, hE⟩) y hy⟩

end SignCondition

end Preorder

/-! ### Algebraic operations

The sign of a negation, a product or a power is determined by the signs of its inputs, so these
operations preserve sign-invariance. -/

section AddGroup

variable [AddGroup R] [Preorder R] [DecidableLT R] [AddLeftStrictMono R] {f : α → R} {s : Set α}

/-- The negation of a sign-invariant function is sign-invariant. -/
theorem SignInvariant.neg (h : SignInvariant f s) : SignInvariant (fun x ↦ -f x) s :=
  fun x hx y hy ↦ by simp only [Left.sign_neg, h x hx y hy]

/-- A function is sign-invariant exactly when its negation is. -/
@[simp]
theorem signInvariant_neg_iff : SignInvariant (fun x ↦ -f x) s ↔ SignInvariant f s :=
  ⟨fun h ↦ by simpa using h.neg, SignInvariant.neg⟩

end AddGroup

section Ring

variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {f g : α → R} {s : Set α}

/-- The product of two sign-invariant functions is sign-invariant. -/
theorem SignInvariant.mul (hf : SignInvariant f s) (hg : SignInvariant g s) :
    SignInvariant (fun x ↦ f x * g x) s :=
  fun x hx y hy ↦ by simp only [sign_mul, hf x hx y hy, hg x hx y hy]

/-- A power of a sign-invariant function is sign-invariant. -/
theorem SignInvariant.pow (hf : SignInvariant f s) (n : ℕ) :
    SignInvariant (fun x ↦ f x ^ n) s :=
  fun x hx y hy ↦ by simp only [sign_pow, hf x hx y hy]

end Ring

/-- A finite product of sign-invariant functions is sign-invariant. -/
theorem signInvariant_finsetProd [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {ι : Type*}
    {f : ι → α → R} {s : Set α} (I : Finset ι) (hf : ∀ i ∈ I, SignInvariant (f i) s) :
    SignInvariant (fun x ↦ ∏ i ∈ I, f i x) s := by
  first
  | intro x hx y hy
    simp only [← signHom_apply, map_prod]
    exact Finset.prod_congr rfl fun i hi ↦ hf i hi x hx y hy

/-- A function that is continuous and nowhere zero on a preconnected set is sign-invariant
there. -/
theorem _root_.IsPreconnected.signInvariant [Zero R] [LinearOrder R] [TopologicalSpace R]
    [OrderTopology R] [TopologicalSpace α] {f : α → R} {s : Set α} (hs : IsPreconnected s)
    (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0) : SignInvariant f s :=
  fun _ hx _ hy ↦ hs.constant (f := fun x ↦ SignType.sign (f x))
    (fun z hz ↦ (continuousAt_sign_of_ne_zero (h0 z hz)).comp_continuousWithinAt (hf z hz)) hx hy

/-- A function that is continuous on a preconnected set, and vanishes either at every point of
the set or at none, is sign-invariant there. -/
theorem _root_.IsPreconnected.signInvariant_of_eq_zero_iff [Zero R] [LinearOrder R]
    [TopologicalSpace R] [OrderTopology R] [TopologicalSpace α] {f : α → R} {s : Set α}
    (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, ∀ y ∈ s, f x = 0 ↔ f y = 0) : SignInvariant f s := by
  first
  | intro x hx y hy
    by_cases hfx : f x = 0
    · rw [hfx, (h0 x hx y hy).1 hfx]
    · exact hs.signInvariant hf (fun z hz hfz ↦ hfx ((h0 x hx z hz).2 hfz)) x hx y hy

/-- Local sign-invariance on relative neighborhoods implies sign-invariance on a preconnected
set. No continuity of the function itself is required. -/
theorem _root_.IsPreconnected.signInvariant_of_locally [Zero R] [Preorder R] [DecidableLT R]
    [TopologicalSpace α] {f : α → R} {s : Set α} (hs : IsPreconnected s)
    (hlocal : ∀ x ∈ s, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧ SignInvariant f (s ∩ U)) :
    SignInvariant f s := by
  first
  | rw [signInvariant_def]
    refine fun x hx y hy ↦ hs.apply_eq_of_eventually_eq
      (f := fun a ↦ SignType.sign (f a)) (fun a ha ↦ ?_) hx hy
    obtain ⟨U, hU, haU, h⟩ := hlocal a ha
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds haU)] with b hb hbU
    exact h b ⟨hb, hbU⟩ a ⟨ha, haU⟩

end TauCeti
end -- closes the original EOF section from source line 60
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/SignInvariant.lean -/

/- BEGIN SOURCE: TauCeti/Topology/Connected/Prod.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Preconnected sets in a product with preconnected fibres

A subset of `X × Y` over a preconnected base need not be preconnected even when every vertical
fibre is: the fibres may fail to be linked to one another. They are linked as soon as the set
contains the graph of a continuous map `X → Y`, since that graph is preconnected and meets every
fibre. This is how one shows that the regions between continuous graphs over a connected base,
such as the sectors of a cylindrical stack, are connected.

## Main declarations

* `TauCeti.isPreconnected_of_isPreconnected_preimage_prodMk`: a set with preconnected fibres
  containing the graph of a continuous map over a preconnected base is preconnected.
-/

public section

open Set

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Over a preconnected base, a set `s ⊆ X × Y` is preconnected if each of its fibres
`{y | (x, y) ∈ s}` is preconnected and it contains the graph of a continuous map `f : X → Y`. -/
theorem isPreconnected_of_isPreconnected_preimage_prodMk [PreconnectedSpace X]
    {s : Set (X × Y)} {f : X → Y} (hf : Continuous f) (hfs : ∀ x, (x, f x) ∈ s)
    (hs : ∀ x, IsPreconnected (Prod.mk x ⁻¹' s)) : IsPreconnected s := by
  first
  | rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · rw [eq_empty_of_isEmpty s]
      exact isPreconnected_empty
    -- Every point is joined to `(x₀, f x₀)` through its fibre followed by the graph of `f`.
    refine isPreconnected_of_forall (x₀, f x₀) fun z hz ↦
      ⟨Prod.mk z.1 '' (Prod.mk z.1 ⁻¹' s) ∪ range fun x ↦ (x, f x), ?_, Or.inr ⟨x₀, rfl⟩,
        Or.inl ⟨z.2, hz, rfl⟩, ?_⟩
    · rintro _ (⟨y, hy, rfl⟩ | ⟨x, rfl⟩)
      exacts [hy, hfs x]
    · exact ((hs z.1).image _ (Continuous.prodMk_right z.1).continuousOn).union (z.1, f z.1)
        ⟨f z.1, hfs z.1, rfl⟩ ⟨z.1, rfl⟩ (isPreconnected_range (by fun_prop))

end TauCeti
end -- closes the original EOF section from source line 25
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Topology/Connected/Prod.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/Stack/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Sections and sectors of a stack

A finite family of functions `θ₀ < θ₁ < … < θₖ₋₁` on a base `X` cuts the cylinder `X × α` into a
*stack*: the `k` *sections*, which are the graphs of the `θᵢ`, and the `k + 1` open *sectors*
between consecutive graphs, the lowest and highest sectors being unbounded. These are the cells
built over a base cell when a cylindrical algebraic decomposition is lifted by one dimension.

This file develops the stack geometry for arbitrary functions, independently of the polynomials
whose roots they will be. Sector `j` is defined as the set of points lying above exactly the first
`j` sections. When the functions are ordered pointwise this is the region between section `j - 1`
and section `j`, and the sections and sectors partition the cylinder. For continuous, strictly
ordered functions on a connected base, each sector carries a continuous section, so every part
projects onto the whole base, and every section and sector of a real stack is connected. Finally
`TauCeti.cylinder` places the cylinder over a subset `S` of the coordinate space inside the
coordinate space of one more dimension, with the distinguished coordinate first; it is a
topological embedding, so connectedness of stack cells transfers to their ambient images, the
cells `TauCeti.stackCells` of the stack in the ambient space.

## Main declarations

* `TauCeti.sectionSet`, `TauCeti.sectorSet`: the sections and sectors of a stack.
* `TauCeti.mem_sectorSet_iff_of_monotone`: for ordered functions, a sector is cut out by the two
  adjacent sections.
* `TauCeti.iUnion_sectionSet_union_iUnion_sectorSet`, `TauCeti.pairwise_disjoint_sectionSet`,
  `TauCeti.pairwise_disjoint_sectorSet`, `TauCeti.disjoint_sectionSet_sectorSet`: the sections and
  sectors partition the cylinder.
* `TauCeti.sectionSet_nonempty`, `TauCeti.sectorSet_nonempty`: over a nonempty base, every section
  and every sector of a strictly ordered stack is nonempty.
* `TauCeti.sectorSet_castSucc_succ_eq_image`, `TauCeti.sectorSet_zero_eq_image`,
  `TauCeti.sectorSet_last_eq_image`: a bounded sector is the image of `X × (0, 1)`, and the lowest
  and highest sectors are the images of `X × (-∞, 0)` and `X × (0, ∞)`, under explicit maps that
  are continuous whenever the functions of the stack are, for a topological ring `α` (continuous
  addition suffices for the two unbounded sectors).
* `TauCeti.exists_continuous_forall_mem_sectorSet`: every sector of a continuous strictly ordered
  stack contains the graph of a continuous function.
* `TauCeti.isConnected_sectionSet`, `TauCeti.isConnected_sectorSet`: over a connected base, the
  sections and sectors of a continuous strictly ordered real stack are connected.
* `TauCeti.cylinder`, `TauCeti.isEmbedding_cylinder`: the ambient cylinder embedding.
* `TauCeti.stackCells`: the ambient sections and sectors of a stack over a subset of `α ^ n`.
* `TauCeti.image_cylinder_sectionSet_comp`, `TauCeti.image_cylinder_sectorSet_comp`,
  `TauCeti.stackCells_comp`: ambient stack cells pull back along arbitrary base maps.
* `TauCeti.stackCells_inclusion`: restricting a stack to a subset of its base cuts each ambient
  cell down to the part lying over that subset.
* `TauCeti.sUnion_stackCells`, `TauCeti.pairwiseDisjoint_stackCells`,
  `TauCeti.isConnected_of_mem_stackCells`: the ambient cells of a stack partition the cylinder
  over its base, and over a connected base they are connected.
* `TauCeti.ordConnected_setOf_cons_mem_of_mem_stackCells`: every ambient cell meets each line
  parallel to the distinguished axis in an order-connected set.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1.
-/

public section

open Function Set Topology

namespace TauCeti

variable {X Y α : Type*} {k : ℕ}

/-! ### Sections and sectors -/

section Order

/-- The `i`-th section of the stack defined by `θ`: the graph `Function.graph (θ i)` of `θ i`
in the cylinder `X × α`. -/
def sectionSet (θ : Fin k → X → α) (i : Fin k) : Set (X × α) :=
  (θ i).graph

@[simp]
theorem mem_sectionSet {θ : Fin k → X → α} {i : Fin k} {z : X × α} :
    z ∈ sectionSet θ i ↔ θ i z.1 = z.2 :=
  Iff.rfl

/-- A section is the range of the graph map of its function. -/
theorem sectionSet_eq_range (θ : Fin k → X → α) (i : Fin k) :
    sectionSet θ i = range fun x ↦ (x, θ i x) := by
  first
  | ext ⟨x, t⟩
    simp

/-- Sections pull back along a change of base. -/
theorem sectionSet_comp (θ : Fin k → X → α) (f : Y → X) (i : Fin k) :
    sectionSet (fun i ↦ θ i ∘ f) i = Prod.map f id ⁻¹' sectionSet θ i :=
  (rfl)

/-- Each section lies over the whole base. -/
@[simp]
theorem fst_image_sectionSet (θ : Fin k → X → α) (i : Fin k) :
    Prod.fst '' sectionSet θ i = univ :=
  eq_univ_of_forall fun x ↦ ⟨(x, θ i x), rfl, rfl⟩

/-- Over a nonempty base, every section is nonempty. -/
@[simp]
theorem sectionSet_nonempty [Nonempty X] (θ : Fin k → X → α) (i : Fin k) :
    (sectionSet θ i).Nonempty := by
  first
  | rw [← image_nonempty (f := Prod.fst), fst_image_sectionSet]
    exact univ_nonempty

/-- Distinct sections of a stack whose functions are pointwise injective in the index are
disjoint. -/
theorem pairwise_disjoint_sectionSet {θ : Fin k → X → α}
    (hθ : ∀ x, Injective fun i ↦ θ i x) : Pairwise (Disjoint on sectionSet θ) := by
  first
  | refine fun i i' hii' ↦ disjoint_left.2 fun z hz hz' ↦ hii' (hθ z.1 ?_)
    simp only [mem_sectionSet] at hz hz'
    exact hz.trans hz'.symm

variable [LinearOrder α] {θ : Fin k → X → α}

/-- The `j`-th sector of the stack defined by `θ`, for `j ≤ k`: the points of `X × α` lying
strictly above the first `j` sections and strictly below the others. When there are no sections
the only sector is the whole cylinder. -/
def sectorSet (θ : Fin k → X → α) (j : Fin (k + 1)) : Set (X × α) :=
  {z | (∀ i : Fin k, i.castSucc < j → θ i z.1 < z.2) ∧
    ∀ i : Fin k, j ≤ i.castSucc → z.2 < θ i z.1}

@[simp]
theorem mem_sectorSet {j : Fin (k + 1)} {z : X × α} :
    z ∈ sectorSet θ j ↔ (∀ i : Fin k, i.castSucc < j → θ i z.1 < z.2) ∧
      ∀ i : Fin k, j ≤ i.castSucc → z.2 < θ i z.1 :=
  Iff.rfl

/-- A stack with no sections has the whole cylinder as its unique sector. -/
@[simp]
theorem sectorSet_fin_zero (θ : Fin 0 → X → α) (j : Fin 1) : sectorSet θ j = univ := by
  first
  | ext z
    simp

/-- Sectors pull back along a change of base. -/
theorem sectorSet_comp (θ : Fin k → X → α) (f : Y → X) (j : Fin (k + 1)) :
    sectorSet (fun i ↦ θ i ∘ f) j = Prod.map f id ⁻¹' sectorSet θ j :=
  (rfl)

/-- Each fibre of a sector is order-connected: it is an open interval of `α`, possibly
unbounded. -/
theorem ordConnected_preimage_mk_sectorSet (θ : Fin k → X → α) (j : Fin (k + 1)) (x : X) :
    (Prod.mk x ⁻¹' sectorSet θ j).OrdConnected :=
  ⟨fun _ ha _ hb _ ht ↦ ⟨fun i hi ↦ (ha.1 i hi).trans_le ht.1,
    fun i hi ↦ ht.2.trans_lt (hb.2 i hi)⟩⟩

/-- For pointwise monotone `θ`, a point lies in sector `j` exactly when it is above section
`j - 1` (if `0 < j`) and below section `j` (if `j < k`). -/
theorem mem_sectorSet_iff_of_monotone (hθ : ∀ x, Monotone fun i ↦ θ i x) {j : Fin (k + 1)}
    {z : X × α} :
    z ∈ sectorSet θ j ↔ (∀ i : Fin k, i.succ = j → θ i z.1 < z.2) ∧
      ∀ i : Fin k, i.castSucc = j → z.2 < θ i z.1 := by
  first
  | refine ⟨fun h ↦ ⟨fun i hi ↦ h.1 i (hi ▸ Fin.castSucc_lt_succ), fun i hi ↦ h.2 i hi.ge⟩,
      fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
    · -- The section just below sector `j` lies above section `i`.
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hi)
      exact (hθ z.1 (Fin.castSucc_lt_succ_iff.1 hi)).trans_lt (h.1 j' rfl)
    · -- The section just above sector `j` lies below section `i`.
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (hi.trans_lt (Fin.castSucc_lt_last i)).ne
      exact (h.2 j' rfl).trans_le (hθ z.1 (Fin.castSucc_le_castSucc_iff.1 hi))

/-- For pointwise monotone `θ`, the lowest sector lies below the lowest section. -/
theorem sectorSet_zero {θ : Fin (k + 1) → X → α} (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    sectorSet θ 0 = {z | z.2 < θ 0 z.1} := by
  first
  | ext z
    rw [mem_sectorSet_iff_of_monotone hθ]
    exact ⟨fun h ↦ h.2 0 rfl, fun h ↦ ⟨fun i hi ↦ absurd hi (Fin.succ_ne_zero i),
      fun i hi ↦ by rwa [Fin.castSucc_eq_zero_iff.1 hi]⟩⟩

/-- For pointwise monotone `θ`, the highest sector lies above the highest section. -/
theorem sectorSet_last {θ : Fin (k + 1) → X → α} (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    sectorSet θ (Fin.last (k + 1)) = {z | θ (Fin.last k) z.1 < z.2} := by
  first
  | ext z
    rw [mem_sectorSet_iff_of_monotone hθ]
    exact ⟨fun h ↦ h.1 _ (Fin.succ_last k), fun h ↦ ⟨fun i hi ↦ by rwa [Fin.succ_eq_last_succ.1 hi],
      fun i hi ↦ absurd hi (Fin.castSucc_ne_last i)⟩⟩

/-- For pointwise monotone `θ`, a bounded sector lies between two consecutive sections. -/
theorem sectorSet_castSucc_succ {θ : Fin (k + 1) → X → α} (hθ : ∀ x, Monotone fun i ↦ θ i x)
    (i : Fin k) :
    sectorSet θ i.castSucc.succ = {z | θ i.castSucc z.1 < z.2 ∧ z.2 < θ i.succ z.1} := by
  first
  | ext z
    rw [mem_sectorSet_iff_of_monotone hθ]
    refine ⟨fun h ↦ ⟨h.1 _ rfl, h.2 _ (Fin.succ_castSucc i).symm⟩,
      fun h ↦ ⟨fun i' hi ↦ ?_, fun i' hi ↦ ?_⟩⟩
    · rw [Fin.succ_inj.1 hi]
      exact h.1
    · rw [Fin.castSucc_inj.1 (hi.trans (Fin.succ_castSucc i))]
      exact h.2

/-- Distinct sectors of a stack are disjoint. -/
theorem pairwise_disjoint_sectorSet (θ : Fin k → X → α) :
    Pairwise (Disjoint on sectorSet θ) := by
  first
    -- The section with the index of the lower sector separates the two sectors.
  | suffices ∀ j j' : Fin (k + 1), j < j' → Disjoint (sectorSet θ j) (sectorSet θ j') from
      fun j j' h ↦ h.lt_or_gt.elim (this j j') fun h' ↦ (this j' j h').symm
    refine fun j j' hjj' ↦ disjoint_left.2 fun z hz hz' ↦ ?_
    let i : Fin k := ⟨j, by omega⟩
    exact (hz.2 i le_rfl).not_gt (hz'.1 i hjj')

/-- A section and a sector of a stack are disjoint. -/
theorem disjoint_sectionSet_sectorSet (θ : Fin k → X → α) (i : Fin k) (j : Fin (k + 1)) :
    Disjoint (sectionSet θ i) (sectorSet θ j) := by
  first
  | refine disjoint_left.2 fun z hz hz' ↦ ?_
    rw [mem_sectionSet] at hz
    rcases lt_or_ge i.castSucc j with h | h
    · exact (hz'.1 i h).ne hz
    · exact (hz'.2 i h).ne' hz

/-- For pointwise monotone `θ`, the sections and sectors cover the cylinder. -/
theorem iUnion_sectionSet_union_iUnion_sectorSet (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    (⋃ i, sectionSet θ i) ∪ ⋃ j, sectorSet θ j = univ := by
  first
  | refine eq_univ_of_forall fun z ↦ ?_
    by_cases hsec : ∃ i, θ i z.1 = z.2
    · obtain ⟨i, hi⟩ := hsec
      exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
    simp only [not_exists] at hsec
    refine Or.inr (mem_iUnion.2 ?_)
    by_cases habove : ∃ i, z.2 < θ i z.1
    · -- `z` lies in the sector just below the lowest section above it.
      have hne : (Finset.univ.filter fun i ↦ z.2 < θ i z.1).Nonempty := by
        obtain ⟨i, hi⟩ := habove
        exact ⟨i, by simpa using hi⟩
      let i₀ := (Finset.univ.filter fun i ↦ z.2 < θ i z.1).min' hne
      have hi₀ : z.2 < θ i₀ z.1 := by simpa using Finset.min'_mem _ hne
      refine ⟨i₀.castSucc, fun i hi ↦ ?_, fun i hi ↦ hi₀.trans_le (hθ z.1 (by simpa using hi))⟩
      refine lt_of_le_of_ne (not_lt.1 fun h ↦ ?_) (hsec i)
      exact (Fin.castSucc_lt_castSucc_iff.1 hi).not_ge
        (Finset.min'_le _ _ (by simpa using h))
    · -- `z` lies above every section.
      simp only [not_exists, not_lt] at habove
      exact ⟨Fin.last k, fun i _ ↦ lt_of_le_of_ne (habove i) (hsec i),
        fun i hi ↦ absurd hi (not_le.2 (Fin.castSucc_lt_last i))⟩

/-- For pointwise strictly monotone `θ` with values in a densely ordered type without endpoints,
each sector lies over the whole base. -/
theorem fst_image_sectorSet [Nonempty α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    Prod.fst '' sectorSet θ j = univ := by
  first
  | refine eq_univ_of_forall fun x ↦ ?_
    suffices ∃ t, (x, t) ∈ sectorSet θ j by
      obtain ⟨t, ht⟩ := this
      exact ⟨(x, t), ht, rfl⟩
    cases k with
    | zero => simp
    | succ k =>
      have hm : ∀ x, Monotone fun i ↦ θ i x := fun x ↦ (hθ x).monotone
      cases j using Fin.cases with
      | zero =>
        obtain ⟨t, ht⟩ := exists_lt (θ 0 x)
        exact ⟨t, by rw [sectorSet_zero hm]; exact ht⟩
      | succ j =>
        cases j using Fin.lastCases with
        | last =>
          obtain ⟨t, ht⟩ := exists_gt (θ (Fin.last k) x)
          exact ⟨t, by rw [Fin.succ_last, sectorSet_last hm]; exact ht⟩
        | cast i =>
          obtain ⟨t, ht⟩ := exists_between (hθ x i.castSucc_lt_succ)
          exact ⟨t, by rw [sectorSet_castSucc_succ hm]; exact ht⟩

/-- Over a nonempty base, every sector of a pointwise strictly monotone stack with values in a
densely ordered type without endpoints is nonempty. -/
theorem sectorSet_nonempty [Nonempty X] [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    (sectorSet θ j).Nonempty := by
  first
  | rw [← image_nonempty (f := Prod.fst), fst_image_sectorSet hθ j]
    exact univ_nonempty

/-! ### Parametrizations of the sectors -/

/-- For pointwise strictly monotone `θ` with values in an ordered field, the bounded sector between
sections `i` and `i + 1` is the image of `X × (0, 1)` under the map sending `(x, s)` to the point
`AffineMap.lineMap (θ i x) (θ (i + 1) x) s` of the fibre over `x`. When `α` is a topological ring,
`Continuous.lineMap` shows that this map is continuous whenever the functions of the stack are. -/
theorem sectorSet_castSucc_succ_eq_image [Field α] [IsStrictOrderedRing α]
    {θ : Fin (k + 1) → X → α} (hθ : ∀ x, StrictMono fun i ↦ θ i x) (i : Fin k) :
    sectorSet θ i.castSucc.succ =
      (fun z : X × α ↦ (z.1, AffineMap.lineMap (θ i.castSucc z.1) (θ i.succ z.1) z.2)) ''
        (univ ×ˢ Ioo 0 1) := by
  first
  | ext ⟨x, t⟩
    -- Each fibre is an open interval, which is the open segment between its endpoints.
    have h : t ∈ Ioo (θ i.castSucc x) (θ i.succ x) ↔
        t ∈ AffineMap.lineMap (θ i.castSucc x) (θ i.succ x) '' Ioo (0 : α) 1 := by
      rw [← openSegment_eq_image_lineMap, openSegment_eq_Ioo (hθ x i.castSucc_lt_succ)]
    rw [sectorSet_castSucc_succ fun x ↦ (hθ x).monotone, mem_ofPred_eq, ← mem_Ioo, h]
    simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨x, s, hs, rfl, h⟩, fun ⟨_, s, hs, rfl, h⟩ ↦ ⟨s, hs, h⟩⟩

/-- For pointwise monotone `θ` with values in an ordered additive group, the lowest sector is the
image of `X × (-∞, 0)` under the map translating the height `s` by `θ 0 x`. When addition on `α`
is continuous, this map is continuous whenever `θ 0` is. -/
theorem sectorSet_zero_eq_image [AddCommGroup α] [IsOrderedAddMonoid α] {θ : Fin (k + 1) → X → α}
    (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    sectorSet θ 0 = (fun z : X × α ↦ (z.1, θ 0 z.1 + z.2)) '' (univ ×ˢ Iio 0) := by
  first
  | ext ⟨x, t⟩
    have h : t ∈ Iio (θ 0 x) ↔ t ∈ (θ 0 x + ·) '' Iio 0 := by
      rw [image_const_add_Iio, add_zero]
    rw [sectorSet_zero hθ, mem_ofPred_eq, ← mem_Iio, h]
    simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨x, s, hs, rfl, h⟩, fun ⟨_, s, hs, rfl, h⟩ ↦ ⟨s, hs, h⟩⟩

/-- For pointwise monotone `θ` with values in an ordered additive group, the highest sector is the
image of `X × (0, ∞)` under the map translating the height `s` by `θ k x`. When addition on `α`
is continuous, this map is continuous whenever `θ k` is. -/
theorem sectorSet_last_eq_image [AddCommGroup α] [IsOrderedAddMonoid α] {θ : Fin (k + 1) → X → α}
    (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    sectorSet θ (Fin.last (k + 1)) =
      (fun z : X × α ↦ (z.1, θ (Fin.last k) z.1 + z.2)) '' (univ ×ˢ Ioi 0) := by
  first
  | ext ⟨x, t⟩
    have h : t ∈ Ioi (θ (Fin.last k) x) ↔ t ∈ (θ (Fin.last k) x + ·) '' Ioi 0 := by
      rw [image_const_add_Ioi, add_zero]
    rw [sectorSet_last hθ, mem_ofPred_eq, ← mem_Ioi, h]
    simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨x, s, hs, rfl, h⟩, fun ⟨_, s, hs, rfl, h⟩ ↦ ⟨s, hs, h⟩⟩

end Order

section Topology

variable [TopologicalSpace X] {θ : Fin k → X → α}

/-- A sector bounded by finitely many continuous functions is open in the cylinder.
The functions need not be ordered. -/
theorem isOpen_sectorSet [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α]
    (hc : ∀ i, Continuous (θ i)) (j : Fin (k + 1)) : IsOpen (sectorSet θ j) := by
  first
  | simp only [sectorSet, ofPred_and, ofPred_forall]
    refine (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ ?_).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ ?_)
    · exact isOpen_lt ((hc i).comp continuous_fst) continuous_snd
    · exact isOpen_lt continuous_snd ((hc i).comp continuous_fst)

/-- Over a preconnected base, the section of a continuous function is preconnected. -/
theorem isPreconnected_sectionSet [TopologicalSpace α] [PreconnectedSpace X] {i : Fin k}
    (hθ : Continuous (θ i)) : IsPreconnected (sectionSet θ i) := by
  first
  | rw [sectionSet_eq_range]
    exact isPreconnected_range (by fun_prop)

/-- Over a connected base, the section of a continuous function is connected. -/
theorem isConnected_sectionSet [TopologicalSpace α] [ConnectedSpace X] {i : Fin k}
    (hθ : Continuous (θ i)) : IsConnected (sectionSet θ i) := by
  first
  | rw [sectionSet_eq_range]
    exact isConnected_range (by fun_prop)

/-- Every sector of a stack of continuous, pointwise strictly ordered functions with values in
an ordered semitopological field contains the graph of a continuous function. -/
theorem exists_continuous_forall_mem_sectorSet [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [TopologicalSpace α] [IsSemitopologicalRing α] (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    ∃ σ : X → α, Continuous σ ∧ ∀ x, (x, σ x) ∈ sectorSet θ j := by
  first
  | cases k with
    | zero => exact ⟨fun _ ↦ 0, continuous_const, by simp⟩
    | succ k =>
      have hm : ∀ x, Monotone fun i ↦ θ i x := fun x ↦ (hθ x).monotone
      cases j using Fin.cases with
      | zero =>
        refine ⟨fun x ↦ θ 0 x - 1, by fun_prop, fun x ↦ ?_⟩
        simp [sectorSet_zero hm]
      | succ j =>
        cases j using Fin.lastCases with
        | last =>
          refine ⟨fun x ↦ θ (Fin.last k) x + 1, by fun_prop, fun x ↦ ?_⟩
          rw [Fin.succ_last, sectorSet_last hm]
          simp
        | cast i =>
          refine ⟨fun x ↦ (θ i.castSucc x + θ i.succ x) / 2, by fun_prop, fun x ↦ ?_⟩
          have h := hθ x i.castSucc_lt_succ
          rw [sectorSet_castSucc_succ hm, mem_ofPred_eq]
          constructor <;> linarith

variable {θ : Fin k → X → ℝ}

/-- Over a preconnected base, each sector of a stack of continuous, pointwise strictly ordered
real functions is preconnected. -/
theorem isPreconnected_sectorSet [PreconnectedSpace X] (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    IsPreconnected (sectorSet θ j) := by
  first
  | obtain ⟨σ, hσ, hσj⟩ := exists_continuous_forall_mem_sectorSet hc hθ j
    exact isPreconnected_of_isPreconnected_preimage_prodMk hσ hσj fun x ↦
      (ordConnected_preimage_mk_sectorSet θ j x).isPreconnected

/-- Over a connected base, each sector of a stack of continuous, pointwise strictly ordered real
functions is connected. -/
theorem isConnected_sectorSet [ConnectedSpace X] (hc : ∀ i, Continuous (θ i))
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) :
    IsConnected (sectorSet θ j) :=
  ⟨sectorSet_nonempty hθ j, isPreconnected_sectorSet hc hθ j⟩

end Topology

/-! ### The ambient cylinder -/

section Cylinder

variable {n : ℕ}

/-- The cylinder `S × α` over a set `S` of points of `α ^ n`, placed in `α ^ (n + 1)` with the
distinguished coordinate first. -/
def cylinder (S : Set (Fin n → α)) (z : S × α) : Fin (n + 1) → α :=
  Fin.cons z.2 z.1.val

variable {S : Set (Fin n → α)}

theorem cylinder_def (z : S × α) : cylinder S z = Fin.cons z.2 z.1.val :=
  (rfl)

@[simp]
theorem cylinder_apply_zero (z : S × α) : cylinder S z 0 = z.2 :=
  (rfl)

@[simp]
theorem cylinder_apply_succ (z : S × α) (i : Fin n) : cylinder S z i.succ = z.1.val i :=
  (rfl)

@[simp]
theorem tail_cylinder (z : S × α) : Fin.tail (cylinder S z) = z.1.val :=
  (rfl)

/-- Distinct points of the cylinder over `S` have distinct ambient images. -/
theorem cylinder_injective : Injective (cylinder S) := by
  first
  | intro z z' h
    have h₀ := congr_fun h 0
    have h₁ := congrArg Fin.tail h
    simp only [cylinder_apply_zero, tail_cylinder] at h₀ h₁
    exact Prod.ext (Subtype.ext h₁) h₀

/-- A point lies in the image of a subset `A` of the cylinder over `S` exactly when its last `n`
coordinates lie in `S` and, together with its distinguished coordinate, give a point of `A`. -/
theorem mem_image_cylinder {A : Set (S × α)} {y : Fin (n + 1) → α} :
    y ∈ cylinder S '' A ↔ ∃ h : Fin.tail y ∈ S, (⟨Fin.tail y, h⟩, y 0) ∈ A := by
  first
  | refine ⟨?_, fun ⟨h, hA⟩ ↦ ⟨_, hA, Fin.cons_self_tail y⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact ⟨z.1.2, hz⟩

/-- Forgetting the distinguished coordinate of the image of a subset `A` of the cylinder over `S`
gives the projection of `A` to `S`, as a subset of `α ^ n`. -/
theorem image_tail_image_cylinder (A : Set (S × α)) :
    Fin.tail '' (cylinder S '' A) = Subtype.val '' (Prod.fst '' A) := by
  first
  | simp only [image_image, tail_cylinder]

/-- The cylinder over `S` fills exactly the points whose last `n` coordinates lie in `S`. -/
theorem range_cylinder : range (cylinder S) = {y : Fin (n + 1) → α | Fin.tail y ∈ S} := by
  first
  | ext y
    refine ⟨?_, fun hy ↦ ⟨(⟨Fin.tail y, hy⟩, y 0), Fin.cons_self_tail y⟩⟩
    rintro ⟨z, rfl⟩
    simp

variable [TopologicalSpace α]

/-- The cylinder map is continuous. -/
@[fun_prop]
theorem continuous_cylinder : Continuous (cylinder S) := by
  first
  | unfold cylinder
    fun_prop

/-- The cylinder over `S` is a topological embedding into `α ^ (n + 1)`. -/
theorem isEmbedding_cylinder : IsEmbedding (cylinder S) := by
  first
  | refine .of_comp continuous_cylinder (g := fun y ↦ (Fin.tail y, y 0)) (by fun_prop) ?_
    exact IsEmbedding.subtypeVal.prodMap .id

end Cylinder

/-! ### Stacks in the ambient space -/

section Ambient

variable {n : ℕ}

section Order

variable [LinearOrder α] {C : Set (Fin n → α)} {θ : Fin k → C → α}

/-- The cells of the stack over `C ⊆ α ^ n` defined by `θ`, as subsets of `α ^ (n + 1)`: the
images under `TauCeti.cylinder` of its `k` sections and its `k + 1` sectors. -/
def stackCells (C : Set (Fin n → α)) (θ : Fin k → C → α) : Set (Set (Fin (n + 1) → α)) :=
  range (fun i ↦ cylinder C '' sectionSet θ i) ∪ range fun j ↦ cylinder C '' sectorSet θ j

@[simp]
theorem mem_stackCells {E : Set (Fin (n + 1) → α)} :
    E ∈ stackCells C θ ↔
      (∃ i, cylinder C '' sectionSet θ i = E) ∨ ∃ j, cylinder C '' sectorSet θ j = E :=
  Iff.rfl

theorem image_cylinder_sectionSet_mem_stackCells (i : Fin k) :
    cylinder C '' sectionSet θ i ∈ stackCells C θ :=
  Or.inl ⟨i, rfl⟩

theorem image_cylinder_sectorSet_mem_stackCells (j : Fin (k + 1)) :
    cylinder C '' sectorSet θ j ∈ stackCells C θ :=
  Or.inr ⟨j, rfl⟩

/-- A stack has finitely many cells. -/
theorem finite_stackCells (C : Set (Fin n → α)) (θ : Fin k → C → α) :
    (stackCells C θ).Finite :=
  (finite_range _).union (finite_range _)

section Map

variable {m : ℕ} (θ : Fin k → C → α) (f : (Fin m → α) → Fin n → α)

omit [LinearOrder α] in
/-- Pullback of an ambient section along a base map. The height coordinate is unchanged. -/
theorem image_cylinder_sectionSet_comp (i : Fin k) :
    cylinder (f ⁻¹' C) '' sectionSet (fun i x ↦ θ i ⟨f x.1, x.2⟩) i =
      (fun y ↦ Fin.cons (y 0) (f (Fin.tail y))) ⁻¹' (cylinder C '' sectionSet θ i) := by
  first
  | ext y
    simp only [mem_image_cylinder, mem_sectionSet, mem_preimage, Fin.tail_cons, Fin.cons_zero]

/-- Pullback of an ambient sector along a base map, including either unbounded sector. -/
theorem image_cylinder_sectorSet_comp (j : Fin (k + 1)) :
    cylinder (f ⁻¹' C) '' sectorSet (fun i x ↦ θ i ⟨f x.1, x.2⟩) j =
      (fun y ↦ Fin.cons (y 0) (f (Fin.tail y))) ⁻¹' (cylinder C '' sectorSet θ j) := by
  first
  | ext y
    simp only [mem_image_cylinder, mem_sectorSet, mem_preimage, Fin.tail_cons, Fin.cons_zero]

/-- The cells of a pulled-back stack are precisely the inverse images of the original cells.
This holds even when the base map is not injective or surjective. -/
theorem stackCells_comp :
    stackCells (f ⁻¹' C) (fun i x ↦ θ i ⟨f x.1, x.2⟩) =
      (fun E ↦ (fun y ↦ Fin.cons (y 0) (f (Fin.tail y))) ⁻¹' E) '' stackCells C θ := by
  first
  | ext E
    simp only [mem_stackCells, mem_image]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, Or.inl ⟨i, rfl⟩, (image_cylinder_sectionSet_comp θ f i).symm⟩
      · exact ⟨_, Or.inr ⟨j, rfl⟩, (image_cylinder_sectorSet_comp θ f j).symm⟩
    · rintro ⟨E, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, image_cylinder_sectionSet_comp θ f i⟩
      · exact Or.inr ⟨j, image_cylinder_sectorSet_comp θ f j⟩

end Map

section Restrict

variable {D : Set (Fin n → α)} (h : D ⊆ C)

omit [LinearOrder α] in
/-- Restricting the base of the cylinder from `C` to a subset `D` cuts the image of a subset of
the cylinder over `C` down to the points lying over `D`. -/
theorem image_cylinder_preimage_inclusion (A : Set (C × α)) :
    cylinder D '' (Prod.map (inclusion h) id ⁻¹' A) = cylinder C '' A ∩ Fin.tail ⁻¹' D := by
  first
  | ext y
    simp only [mem_image_cylinder, mem_inter_iff, mem_preimage, Prod.map_apply, inclusion_mk,
      id_eq]
    exact ⟨fun ⟨hD, hA⟩ ↦ ⟨⟨h hD, hA⟩, hD⟩, fun ⟨⟨_, hA⟩, hD⟩ ↦ ⟨hD, hA⟩⟩

variable (θ : Fin k → C → α)

omit [LinearOrder α] in
/-- A section of a stack restricted to a smaller base `D` is the part of the original section
lying over `D`. -/
theorem image_cylinder_sectionSet_inclusion (i : Fin k) :
    cylinder D '' sectionSet (fun i ↦ θ i ∘ inclusion h) i =
      cylinder C '' sectionSet θ i ∩ Fin.tail ⁻¹' D := by
  first
  | rw [sectionSet_comp, image_cylinder_preimage_inclusion]

/-- A sector of a stack restricted to a smaller base `D` is the part of the original sector lying
over `D`, including either unbounded sector. -/
theorem image_cylinder_sectorSet_inclusion (j : Fin (k + 1)) :
    cylinder D '' sectorSet (fun i ↦ θ i ∘ inclusion h) j =
      cylinder C '' sectorSet θ j ∩ Fin.tail ⁻¹' D := by
  first
  | rw [sectorSet_comp, image_cylinder_preimage_inclusion]

/-- The cells of a stack restricted to a smaller base `D` are the parts of the original cells
lying over `D`. -/
theorem stackCells_inclusion :
    stackCells D (fun i ↦ θ i ∘ inclusion h) = (· ∩ Fin.tail ⁻¹' D) '' stackCells C θ := by
  first
  | ext E
    simp only [mem_stackCells, mem_image]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, Or.inl ⟨i, rfl⟩, (image_cylinder_sectionSet_inclusion h θ i).symm⟩
      · exact ⟨_, Or.inr ⟨j, rfl⟩, (image_cylinder_sectorSet_inclusion h θ j).symm⟩
    · rintro ⟨E, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, image_cylinder_sectionSet_inclusion h θ i⟩
      · exact Or.inr ⟨j, image_cylinder_sectorSet_inclusion h θ j⟩

end Restrict

/-- For pointwise strictly monotone `θ` with values in a densely ordered type without endpoints,
every cell of the stack over `C` lies over the whole of `C`. -/
theorem image_tail_of_mem_stackCells [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] (hθ : ∀ x, StrictMono fun i ↦ θ i x) {E : Set (Fin (n + 1) → α)}
    (hE : E ∈ stackCells C θ) : Fin.tail '' E = C := by
  first
  | rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rw [image_tail_image_cylinder]
    · rw [fst_image_sectionSet, Subtype.coe_image_univ]
    · rw [fst_image_sectorSet hθ, Subtype.coe_image_univ]

/-- If over each set in `𝒟` a pointwise strictly ordered stack is chosen, with values in a
densely ordered type without endpoints, then the projections of all the cells of these stacks are
exactly the sets in `𝒟`. -/
theorem image_image_tail_iUnion_stackCells [Nonempty α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] {𝒟 : Set (Set (Fin n → α))} {k : Set (Fin n → α) → ℕ}
    {θ : ∀ C : Set (Fin n → α), Fin (k C) → C → α}
    (hθ : ∀ C ∈ 𝒟, ∀ x, StrictMono fun i ↦ θ C i x) :
    image Fin.tail '' ⋃ C ∈ 𝒟, stackCells C (θ C) = 𝒟 := by
  first
  | ext D
    simp only [mem_image, mem_iUnion₂]
    constructor
    · rintro ⟨E, ⟨C, hC, hE⟩, rfl⟩
      rwa [image_tail_of_mem_stackCells (hθ C hC) hE]
    · intro hD
      exact ⟨_, ⟨D, hD, image_cylinder_sectorSet_mem_stackCells 0⟩,
        image_tail_of_mem_stackCells (hθ D hD) (image_cylinder_sectorSet_mem_stackCells 0)⟩

/-- For pointwise monotone `θ`, the cells of the stack over `C` cover the cylinder over `C`. -/
theorem sUnion_stackCells (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    ⋃₀ stackCells C θ = Fin.tail ⁻¹' C := by
  first
  | ext y
    refine ⟨fun ⟨E, hE, hy⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> exact (mem_image_cylinder.1 hy).1
    · -- The point of the cylinder over `C` above `y` lies in a section or a sector.
      have hz : ((⟨Fin.tail y, h⟩, y 0) : C × α) ∈ (⋃ i, sectionSet θ i) ∪ ⋃ j, sectorSet θ j := by
        rw [iUnion_sectionSet_union_iUnion_sectorSet hθ]
        exact mem_univ _
      rcases hz with hz | hz
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        exact ⟨_, image_cylinder_sectionSet_mem_stackCells i, mem_image_cylinder.2 ⟨h, hi⟩⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        exact ⟨_, image_cylinder_sectorSet_mem_stackCells j, mem_image_cylinder.2 ⟨h, hj⟩⟩

/-- For pointwise injective `θ`, distinct cells of the stack over `C` are disjoint. -/
theorem pairwiseDisjoint_stackCells (hθ : ∀ x, Injective fun i ↦ θ i x) :
    (stackCells C θ).PairwiseDisjoint id := by
  first
  | rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) _ (⟨i', rfl⟩ | ⟨j', rfl⟩) hne <;>
      rw [onFun, id, id, disjoint_image_iff cylinder_injective]
    · exact pairwise_disjoint_sectionSet hθ fun h ↦ hne (h ▸ rfl)
    · exact disjoint_sectionSet_sectorSet θ i j'
    · exact (disjoint_sectionSet_sectorSet θ i' j).symm
    · exact pairwise_disjoint_sectorSet θ fun h ↦ hne (h ▸ rfl)

/-- Every cell of a stack meets each line parallel to the distinguished axis in an
order-connected set: a point or nothing for a section, an open interval for a sector. -/
theorem ordConnected_setOf_cons_mem_of_mem_stackCells {E : Set (Fin (n + 1) → α)}
    (hE : E ∈ stackCells C θ) (x : Fin n → α) : {t | Fin.cons t x ∈ E}.OrdConnected := by
  first
    -- Over `x ∈ C` the slice of `cylinder C '' A` is the fibre of `A` over `x`, else it is empty.
  | have key {A : Set (C × α)} (hA : ∀ x, (Prod.mk x ⁻¹' A).OrdConnected) :
        {t | Fin.cons t x ∈ cylinder C '' A}.OrdConnected := by
      by_cases hx : x ∈ C
      · convert hA ⟨x, hx⟩ using 1
        ext t
        simp only [mem_ofPred_eq, mem_preimage, mem_image_cylinder, Fin.tail_cons, Fin.cons_zero]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
      · convert ordConnected_empty (α := α) using 1
        ext t
        simp only [mem_ofPred_eq, mem_image_cylinder, Fin.tail_cons, mem_empty_iff_false,
          iff_false]
        exact fun ⟨h, _⟩ ↦ hx h
    rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine key fun x ↦ ?_
      convert ordConnected_singleton (a := θ i x) using 1
      ext t
      simp [mem_sectionSet, eq_comm]
    · exact key (ordConnected_preimage_mk_sectorSet θ j)

end Order

/-- For continuous, pointwise strictly monotone real `θ` over a connected base, every cell of the
stack is connected. -/
theorem isConnected_of_mem_stackCells {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    (hC : IsConnected C) (hc : ∀ i, Continuous (θ i)) (hθ : ∀ x, StrictMono fun i ↦ θ i x)
    {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells C θ) : IsConnected E := by
  first
  | have := isConnected_iff_connectedSpace.1 hC
    rcases hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact (isConnected_sectionSet (hc i)).image _ continuous_cylinder.continuousOn
    · exact (isConnected_sectorSet hc hθ j).image _ continuous_cylinder.continuousOn

end Ambient

end TauCeti
end -- closes the original EOF section from source line 71
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/Stack/Basic.lean -/

/- BEGIN SOURCE: TauCeti/Geometry/RealAlgebraic/CAD/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Cylindrical algebraic decompositions

A *cylindrical algebraic decomposition* (CAD) of `ℝ ^ n` is a finite partition of `ℝ ^ n` into
semialgebraic cells, built one dimension at a time. The only CAD of `ℝ ^ 0` is the partition into
the single point. A CAD of `ℝ ^ (n + 1)` is obtained from a CAD of `ℝ ^ n` by choosing, over each
of its cells `C`, finitely many continuous functions `θ₀ < θ₁ < … < θₖ₋₁ : C → ℝ` whose sections
and sectors are semialgebraic, and taking all the sections and sectors of all these stacks. The
distinguished new coordinate is coordinate `0`, as for `TauCeti.cylinder`.

`TauCeti.IsCAD n 𝒞` is this recursive definition, for a set `𝒞` of subsets of `Fin n → ℝ`. The
cells are not assumed to be connected, nor the decomposition to be a partition: these are
theorems. Every cell of a CAD is a nonempty, connected, semialgebraic set, there are finitely many
cells, and they partition `ℝ ^ n`. The projections of the cells of a CAD of `ℝ ^ (n + 1)` form a
CAD of `ℝ ^ n`, and the decomposition is cylindrical: two cells have equal or disjoint
projections, so each cell lies over the whole of the lower cell it meets.

A CAD is *adapted* to a family of polynomials when each of them is sign-invariant on each cell.
Every set described by a condition on their signs is then a union of cells, so its projection is
a union of projected cells and is semialgebraic. Every semialgebraic set is described by such a
condition (`TauCeti.IsSemialgebraic.exists_eq_setOf_sign_eval`); together with the existence of
adapted CADs this gives the closure of semialgebraic sets under projection. One sample point in
each cell of an adapted CAD realizes every sign condition that the polynomials realize anywhere.

Stacks of polynomial functions are semialgebraic. In particular finitely many points of `ℝ`,
together with the open intervals they cut out, form a CAD of `ℝ ^ 1`.

## Main declarations

* `TauCeti.IsSemialgebraicStack`: a continuous, strictly ordered stack with semialgebraic cells.
* `TauCeti.IsCAD`: cylindrical algebraic decompositions, defined recursively.
* `TauCeti.IsCAD.isPartition`, `TauCeti.IsCAD.finite`, `TauCeti.IsCAD.isSemialgebraic`,
  `TauCeti.IsCAD.isConnected`: a CAD is a finite partition into connected semialgebraic cells.
* `TauCeti.IsCAD.image_tail`, `TauCeti.IsCAD.image_tail_eq_or_disjoint`: projecting a CAD gives
  a CAD, and projections of cells are equal or disjoint.
* `TauCeti.IsCAD.isSemialgebraic_image_tail`,
  `TauCeti.IsCAD.isSemialgebraic_image_tail_setOf_sign_eval`: projections of unions of cells, in
  particular of sign-condition sets of polynomials sign-invariant on the cells, are semialgebraic.
* `TauCeti.IsCAD.exists_finite_image_sign_eval_eq`: sample points of an adapted CAD realize all
  sign conditions.
* `TauCeti.isSemialgebraicStack_eval`, `TauCeti.isCAD_stackCells_const`: polynomial stacks, and
  the CAD of `ℝ ^ 1` cut out by finitely many points.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1 (cylindrical algebraic decomposition).
-/

public section

open Function Set Topology MvPolynomial

namespace TauCeti

variable {n k : ℕ}

/-! ### Semialgebraic stacks -/

section Real

variable {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}

/-- A *semialgebraic stack* over `C ⊆ ℝ ^ n`: finitely many continuous functions
`θ₀ < θ₁ < … < θₖ₋₁` on `C` whose sections and sectors, placed in `ℝ ^ (n + 1)` by
`TauCeti.cylinder`, are semialgebraic. These are the stacks from which a cylindrical algebraic
decomposition is built. -/
structure IsSemialgebraicStack (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ) : Prop where
  /-- Each function of the stack is continuous. -/
  continuous : ∀ i, Continuous (θ i)
  /-- The functions of the stack are strictly ordered at each point. -/
  strictMono : ∀ x, StrictMono fun i ↦ θ i x
  /-- Each section of the stack is semialgebraic. -/
  isSemialgebraic_sectionSet : ∀ i, IsSemialgebraic (cylinder C '' sectionSet θ i)
  /-- Each sector of the stack is semialgebraic. -/
  isSemialgebraic_sectorSet : ∀ j, IsSemialgebraic (cylinder C '' sectorSet θ j)

/-- Every cell of a semialgebraic stack is semialgebraic. -/
theorem IsSemialgebraicStack.isSemialgebraic (hθ : IsSemialgebraicStack C θ)
    {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells C θ) : IsSemialgebraic E := by
  first
  | rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [hθ.isSemialgebraic_sectionSet i, hθ.isSemialgebraic_sectorSet j]

/-- A stack of polynomial functions on a semialgebraic set, strictly ordered at each point, is a
semialgebraic stack. -/
theorem isSemialgebraicStack_eval (hC : IsSemialgebraic C) (p : Fin k → MvPolynomial (Fin n) ℝ)
    (hp : ∀ x ∈ C, StrictMono fun i ↦ eval x (p i)) :
    IsSemialgebraicStack C fun i x ↦ eval x.1 (p i) := by
  first
    -- In ambient coordinates, the value of the `i`-th function is a polynomial in the last `n`
    -- coordinates.
  | have hq (i : Fin k) (y : Fin (n + 1) → ℝ) :
        eval y (rename Fin.succ (p i)) = eval (Fin.tail y) (p i) := by
      simp only [eval_rename, Fin.tail_def, comp_def]
    refine ⟨fun i ↦ (continuous_eval (p i)).comp continuous_subtype_val,
      fun x ↦ hp x.1 x.2, fun i ↦ ?_, fun j ↦ ?_⟩
    · convert hC.preimage_tail.inter (isSemialgebraic_eval_eq (rename Fin.succ (p i)) (X 0))
        using 1
      ext y
      rw [mem_image_cylinder]
      simp [hq, eq_comm]
    · have hs (i : Fin k) : IsSemialgebraic {y : Fin (n + 1) → ℝ |
          (i.castSucc < j → eval (Fin.tail y) (p i) < y 0) ∧
            (j ≤ i.castSucc → y 0 < eval (Fin.tail y) (p i))} := by
        rcases lt_or_ge i.castSucc j with h | h
        · simpa [h, h.not_ge, hq] using isSemialgebraic_eval_lt (rename Fin.succ (p i)) (X 0)
        · simpa [h, h.not_gt, hq] using isSemialgebraic_eval_lt (X 0) (rename Fin.succ (p i))
      convert hC.preimage_tail.inter (IsSemialgebraic.iInter hs) using 1
      ext y
      rw [mem_image_cylinder]
      simp [forall_and, and_left_comm]

end Real

/-! ### Cylindrical algebraic decompositions -/

/-- `IsCAD n 𝒞` says that the set `𝒞` of subsets of `ℝ ^ n` is a *cylindrical algebraic
decomposition* of `ℝ ^ n`. The decomposition of `ℝ ^ 0` is the single cell `univ`. A decomposition
of `ℝ ^ (n + 1)` consists of all the cells of the stacks over the cells of a decomposition `𝒟` of
`ℝ ^ n`, where over each cell `C ∈ 𝒟` the stack `θ C` is a semialgebraic stack. The new coordinate
is coordinate `0`. -/
inductive IsCAD : (n : ℕ) → Set (Set (Fin n → ℝ)) → Prop
  /-- The decomposition of `ℝ ^ 0` into a single point. -/
  | zero : IsCAD 0 {univ}
  /-- Lift a decomposition `𝒟` of `ℝ ^ n` by a semialgebraic stack over each of its cells. -/
  | succ {n : ℕ} {𝒟 : Set (Set (Fin n → ℝ))} (k : Set (Fin n → ℝ) → ℕ)
      (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ) :
      IsCAD n 𝒟 → (∀ C ∈ 𝒟, IsSemialgebraicStack C (θ C)) →
        IsCAD (n + 1) (⋃ C ∈ 𝒟, stackCells C (θ C))

namespace IsCAD

variable {𝒞 : Set (Set (Fin n → ℝ))}

/-- Stacks over every cell of a CAD assemble into a CAD whose projections are exactly the
original cells. Any property shared by all stack cells holds on every cell of the new CAD. -/
theorem exists_succ_of_forall_exists_stack (h𝒞 : IsCAD n 𝒞)
    (P : Set (Fin (n + 1) → ℝ) → Prop)
    (h : ∀ C ∈ 𝒞, ∃ k, ∃ θ : Fin k → C → ℝ, IsSemialgebraicStack C θ ∧
      ∀ E ∈ stackCells C θ, P E) :
    ∃ 𝒟, IsCAD (n + 1) 𝒟 ∧ image Fin.tail '' 𝒟 = 𝒞 ∧ ∀ E ∈ 𝒟, P E := by
  first
  | classical
    have hstack (C : Set (Fin n → ℝ)) : ∃ k, ∃ θ : Fin k → C → ℝ, C ∈ 𝒞 →
        IsSemialgebraicStack C θ ∧ ∀ E ∈ stackCells C θ, P E := by
      by_cases hC : C ∈ 𝒞
      · obtain ⟨k, θ, hθ⟩ := h C hC
        exact ⟨k, θ, fun _ ↦ hθ⟩
      · exact ⟨0, Fin.elim0, fun h ↦ (hC h).elim⟩
    choose k θ hθ using hstack
    refine ⟨_, .succ k θ h𝒞 (fun C hC ↦ (hθ C hC).1), ?_, ?_⟩
    · exact image_image_tail_iUnion_stackCells fun C hC ↦ (hθ C hC).1.strictMono
    · intro E hE
      obtain ⟨C, hC, hE⟩ := mem_iUnion₂.mp hE
      exact (hθ C hC).2 E hE

/-- A cylindrical algebraic decomposition has finitely many cells. -/
theorem finite (h : IsCAD n 𝒞) : 𝒞.Finite := by
  first
  | induction h with
    | zero => exact finite_singleton _
    | succ k θ _ _ ih => exact ih.biUnion fun C _ ↦ finite_stackCells C (θ C)

/-- Every cell of a cylindrical algebraic decomposition is semialgebraic. -/
theorem isSemialgebraic (h : IsCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) :
    IsSemialgebraic E := by
  first
  | induction h with
    | zero =>
      rw [mem_singleton_iff.1 hE]
      exact isSemialgebraic_univ
    | succ k θ _ hθ _ =>
      obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 hE
      exact (hθ C hC).isSemialgebraic hE

/-- Every cell of a cylindrical algebraic decomposition is connected, and in particular
nonempty. -/
theorem isConnected (h : IsCAD n 𝒞) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) : IsConnected E := by
  first
  | induction h with
    | zero =>
      rw [mem_singleton_iff.1 hE, univ_unique]
      exact isConnected_singleton
    | succ k θ _ hθ ih =>
      obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 hE
      exact isConnected_of_mem_stackCells (ih hC) (hθ C hC).continuous (hθ C hC).strictMono hE

/-- The cells of a cylindrical algebraic decomposition of `ℝ ^ n` partition `ℝ ^ n`. -/
theorem isPartition (h : IsCAD n 𝒞) : Setoid.IsPartition 𝒞 := by
  first
  | induction h with
    | zero => exact ⟨fun h ↦ empty_ne_univ (mem_singleton_iff.1 h), fun a ↦ ⟨univ, by simp, by simp⟩⟩
    | @succ n 𝒟 k θ h𝒟 hθ ih =>
      refine PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ (fun y ↦ ?_) fun h₀ ↦ ?_
      · -- Cells over distinct base cells have disjoint projections.
        simp only [PairwiseDisjoint, Set.Pairwise, mem_iUnion₂, onFun, id]
        rintro E ⟨C, hC, hE⟩ E' ⟨C', hC', hE'⟩ hne
        rcases eq_or_ne C C' with rfl | hCC'
        · exact pairwiseDisjoint_stackCells (fun x ↦ ((hθ C hC).strictMono x).injective) hE hE'
            hne
        · refine Disjoint.of_image (f := Fin.tail) ?_
          rw [image_tail_of_mem_stackCells (hθ C hC).strictMono hE,
            image_tail_of_mem_stackCells (hθ C' hC').strictMono hE']
          exact ih.pairwiseDisjoint hC hC' hCC'
      · -- A point lies in a cell of the stack over the base cell containing its projection.
        obtain ⟨C, ⟨hC, hyC⟩, -⟩ := ih.2 (Fin.tail y)
        have hy : y ∈ ⋃₀ stackCells C (θ C) := by
          rw [sUnion_stackCells fun x ↦ ((hθ C hC).strictMono x).monotone]
          exact hyC
        obtain ⟨E, hE, hyE⟩ := hy
        exact ⟨E, mem_iUnion₂.2 ⟨C, hC, hE⟩, hyE⟩
      · exact not_nonempty_empty ((IsCAD.succ k θ h𝒟 hθ).isConnected h₀).nonempty

/-- The projections of the cells of a cylindrical algebraic decomposition of `ℝ ^ (n + 1)`,
forgetting the distinguished coordinate `0`, form a cylindrical algebraic decomposition of
`ℝ ^ n`. -/
theorem image_tail {𝒞 : Set (Set (Fin (n + 1) → ℝ))} (h : IsCAD (n + 1) 𝒞) :
    IsCAD n (image Fin.tail '' 𝒞) := by
  first
  | cases h with
    | succ k θ h𝒟 hθ => rwa [image_image_tail_iUnion_stackCells fun C hC ↦ (hθ C hC).strictMono]

/-- A cylindrical algebraic decomposition is cylindrical: the projections of two of its cells are
equal or disjoint. -/
theorem image_tail_eq_or_disjoint {𝒞 : Set (Set (Fin (n + 1) → ℝ))} (h : IsCAD (n + 1) 𝒞)
    {E E' : Set (Fin (n + 1) → ℝ)} (hE : E ∈ 𝒞) (hE' : E' ∈ 𝒞) :
    Fin.tail '' E = Fin.tail '' E' ∨ Disjoint (Fin.tail '' E) (Fin.tail '' E') :=
  h.image_tail.isPartition.pairwiseDisjoint.eq_or_disjoint (mem_image_of_mem _ hE)
    (mem_image_of_mem _ hE')

/-! ### Decompositions adapted to sign conditions -/

/-- **Projections of unions of cells.** If a set `s ⊆ ℝ ^ (n + 1)` contains or misses each cell of
a cylindrical algebraic decomposition, then its projection forgetting coordinate `0` is
semialgebraic: it is the union of the projections of the cells contained in `s`, which are cells
of the projected decomposition. -/
theorem isSemialgebraic_image_tail {𝒞 : Set (Set (Fin (n + 1) → ℝ))} (h : IsCAD (n + 1) 𝒞)
    {s : Set (Fin (n + 1) → ℝ)} (hs : ∀ E ∈ 𝒞, E ⊆ s ∨ Disjoint E s) :
    IsSemialgebraic (Fin.tail '' s) := by
  first
  | have hs' : s = ⋃ E ∈ {E ∈ 𝒞 | E ⊆ s}, E := by
      refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun E hE ↦ hE.2)
      obtain ⟨E, hE, hyE⟩ := mem_sUnion.1 (h.isPartition.sUnion_eq_univ ▸ mem_univ y)
      exact mem_iUnion₂.2 ⟨E, ⟨hE, (hs E hE).resolve_right fun hd ↦ disjoint_left.1 hd hyE hy⟩, hyE⟩
    rw [hs', image_iUnion₂]
    exact .biUnion (h.finite.subset (sep_subset _ _)) fun E hE ↦
      h.image_tail.isSemialgebraic (mem_image_of_mem _ hE.1)

/-- If the polynomials `p i` are sign-invariant on each cell of a cylindrical algebraic
decomposition of `ℝ ^ (n + 1)`, then the projection forgetting coordinate `0` of any set described
by a condition on the signs of the `p i` is semialgebraic. -/
theorem isSemialgebraic_image_tail_setOf_sign_eval {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    (h : IsCAD (n + 1) 𝒞) {ι : Type*} {p : ι → MvPolynomial (Fin (n + 1)) ℝ}
    (hp : ∀ i, ∀ E ∈ 𝒞, SignInvariant (fun x ↦ eval x (p i)) E) (Φ : (ι → SignType) → Prop) :
    IsSemialgebraic (Fin.tail '' {x | Φ fun i ↦ SignType.sign (eval x (p i))}) :=
  h.isSemialgebraic_image_tail fun E hE ↦
    subset_or_disjoint_setOf_sign (f := fun i x ↦ eval x (p i)) (fun i ↦ hp i E hE) Φ

/-- **Sample points.** If the polynomials `p i` are sign-invariant on each cell of a cylindrical
algebraic decomposition of `ℝ ^ n`, there is a finite set `T` of sample points, exactly one in each
cell, at which the `p i` take exactly the sign vectors that they take on `ℝ ^ n`. -/
theorem exists_finite_image_sign_eval_eq (h : IsCAD n 𝒞) {ι : Type*}
    {p : ι → MvPolynomial (Fin n) ℝ} (hp : ∀ i, ∀ E ∈ 𝒞, SignInvariant (fun x ↦ eval x (p i)) E) :
    ∃ T : Set (Fin n → ℝ), T.Finite ∧ (∀ E ∈ 𝒞, ∃ x, E ∩ T = {x}) ∧
      (fun x i ↦ SignType.sign (eval x (p i))) '' T =
        range fun x i ↦ SignType.sign (eval x (p i)) := by
  first
  | choose x hx using fun E : 𝒞 ↦ (h.isConnected E.2).nonempty
    have := h.finite.to_subtype
    refine ⟨range x, finite_range x, fun E hE ↦ ⟨x ⟨E, hE⟩, ?_⟩, ?_⟩
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hx ⟨E, hE⟩, mem_range_self _⟩)
      rintro _ ⟨hyE, E', rfl⟩
      -- the sample of `E'` lies in `E`, so the cells `E'` and `E` meet and are equal
      have hE' : E' = ⟨E, hE⟩ := Subtype.ext <|
        h.isPartition.pairwiseDisjoint.elim E'.2 hE (not_disjoint_iff.2 ⟨_, hx E', hyE⟩)
      rw [mem_singleton_iff, hE']
    · rw [← range_comp]
      exact range_sign_sample_eq h.isPartition.sUnion_eq_univ hp x hx

end IsCAD

/-- The trivial cylindrical algebraic decomposition of `ℝ ^ n` into a single cell. -/
theorem isCAD_singleton_univ (n : ℕ) : IsCAD n {univ} := by
  first
  | induction n with
    | zero => exact .zero
    | succ n ih =>
      convert IsCAD.succ (fun _ ↦ 0)
        (fun C i (x : C) ↦ eval x.1 (Fin.elim0 i : MvPolynomial (Fin n) ℝ)) ih fun C hC ↦ ?_
      · ext E
        simp [range_cylinder, eq_comm]
      · rw [mem_singleton_iff.1 hC]
        exact isSemialgebraicStack_eval isSemialgebraic_univ _ fun _ _ ↦ Subsingleton.strictMono _

/-- Strictly increasing points `c₀ < c₁ < … < cₖ₋₁` of `ℝ`, together with the open intervals they
cut out, form a cylindrical algebraic decomposition of `ℝ ^ 1`. -/
theorem isCAD_stackCells_const {c : Fin k → ℝ} (hc : StrictMono c) :
    IsCAD 1 (stackCells (univ : Set (Fin 0 → ℝ)) fun i _ ↦ c i) := by
  first
  | have hθ : IsSemialgebraicStack (univ : Set (Fin 0 → ℝ)) fun i _ ↦ c i := by
      simpa using isSemialgebraicStack_eval isSemialgebraic_univ (fun i ↦ MvPolynomial.C (c i))
        fun _ _ ↦ by simpa using hc
    convert IsCAD.succ (fun _ ↦ k) (fun _ ↦ fun i _ ↦ c i) .zero fun C hC ↦ by
      rwa [mem_singleton_iff.1 hC]
    simp

end TauCeti
end -- closes the original EOF section from source line 64
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Geometry/RealAlgebraic/CAD/Basic.lean -/

/- BEGIN SOURCE: TauCeti/Data/Finsupp/Fin.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# `Finsupp.cons`, `Finsupp.snoc` and their lexicographic comparison

`Finsupp.cons x s : Fin (n + 1) →₀ M` puts `x` in front of `s`. Adding two of them adds heads and
tails separately. The lexicographic order compares the entries at `0` first, so two of them are
compared by their heads, and then by their tails.

Dually, `Finsupp.snoc s x : Fin (n + 1) →₀ M` appends `x` after `s`, and `Finsupp.init t` forgets
the last entry of `t`; these are the `Finsupp` versions of `Fin.snoc` and `Fin.init`. Adding two
such vectors adds initial parts and last entries separately. Two such vectors are compared
lexicographically by their initial parts first, and then by their last entries.

Finally, `Finsupp.ext_iff_of_fin_three` says that a finitely supported function on `Fin 3` is
determined by its values at any three distinct points, in whatever order they are listed.
-/

public section

namespace Finsupp

variable {n : ℕ} {M : Type*}

theorem cons_add_cons [AddZeroClass M] (x y : M) (s t : Fin n →₀ M) :
    cons x s + cons y t = cons (x + y) (s + t) := by
  first
  | ext i
    cases i using Fin.cases <;> simp

/-- Strict lexicographic comparison of `Finsupp.cons` compares the heads first and compares
the tails when the heads are equal. -/
theorem toLex_cons_lt_toLex_cons_iff [Zero M] [LT M] {x y : M} {s t : Fin n →₀ M} :
    toLex (cons x s) < toLex (cons y t) ↔ x < y ∨ x = y ∧ toLex s < toLex t := by
  first
  | simp only [Lex.lt_iff, ofLex_toLex]
    exact Fin.pi_lex_lt_cons_cons (α := fun _ ↦ M) (s := fun {_} ↦ (· < ·))

section Snoc

variable [Zero M]

/-- `Finsupp.snoc s y : Fin (n + 1) →₀ M` appends `y` after `s`. See `Fin.snoc`. -/
noncomputable def snoc (s : Fin n →₀ M) (y : M) : Fin (n + 1) →₀ M :=
  equivFunOnFinite.symm (Fin.snoc (s : Fin n → M) y)

/-- `Finsupp.init t : Fin n →₀ M` forgets the last entry of `t`. See `Fin.init`. -/
noncomputable def init (t : Fin (n + 1) →₀ M) : Fin n →₀ M :=
  equivFunOnFinite.symm (Fin.init t)

@[simp]
theorem coe_snoc (s : Fin n →₀ M) (y : M) : ⇑(snoc s y) = Fin.snoc (s : Fin n → M) y :=
  (rfl)

@[simp]
theorem coe_init (t : Fin (n + 1) →₀ M) : ⇑(init t) = Fin.init t :=
  (rfl)

theorem snoc_castSucc (s : Fin n →₀ M) (y : M) (i : Fin n) : snoc s y i.castSucc = s i := by
  first
  | simp

theorem snoc_last (s : Fin n →₀ M) (y : M) : snoc s y (Fin.last n) = y := by
  first
  | simp

theorem init_apply (t : Fin (n + 1) →₀ M) (i : Fin n) : init t i = t i.castSucc :=
  (rfl)

@[simp]
theorem init_snoc (s : Fin n →₀ M) (y : M) : init (snoc s y) = s := by
  first
  | ext i
    simp

@[simp]
theorem snoc_init_self (t : Fin (n + 1) →₀ M) : snoc (init t) (t (Fin.last n)) = t := by
  first
  | ext i
    simp

@[simp]
theorem snoc_zero_zero : snoc (0 : Fin n →₀ M) 0 = 0 := by
  first
  | ext i
    cases i using Fin.lastCases <;> simp

theorem snoc_injective2 : Function.Injective2 (snoc (n := n) (M := M)) := by
  first
  | intro s s' y y' h
    exact ⟨by simpa using congrArg init h, by simpa using DFunLike.congr_fun h (Fin.last n)⟩

@[simp]
theorem snoc_inj {s s' : Fin n →₀ M} {y y' : M} : snoc s y = snoc s' y' ↔ s = s' ∧ y = y' :=
  snoc_injective2.eq_iff

theorem eq_snoc_iff {t : Fin (n + 1) →₀ M} {s : Fin n →₀ M} {y : M} :
    t = snoc s y ↔ init t = s ∧ t (Fin.last n) = y := by
  first
  | conv_lhs => rw [← snoc_init_self t]
    exact snoc_inj

/-- Strict lexicographic comparison of `Finsupp.snoc` compares the initial parts first and
compares the last entries when the initial parts are equal. -/
theorem toLex_snoc_lt_toLex_snoc_iff [LT M] {x y : M} {s t : Fin n →₀ M} :
    toLex (snoc s x) < toLex (snoc t y) ↔ toLex s < toLex t ∨ s = t ∧ x < y := by
  first
  | simp only [Lex.lt_iff, ofLex_toLex, coe_snoc]
    constructor
    · rintro ⟨i, hlt, hi⟩
      cases i using Fin.lastCases with
      | last =>
        refine .inr ⟨ext fun j ↦ ?_, by simpa using hi⟩
        simpa using hlt j.castSucc (Fin.castSucc_lt_last j)
      | cast i =>
        refine .inl ⟨i, fun j hj ↦ ?_, by simpa using hi⟩
        simpa using hlt j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj)
    · rintro (⟨i, hlt, hi⟩ | ⟨rfl, h⟩)
      · refine ⟨i.castSucc, fun j hj ↦ ?_, by simpa using hi⟩
        cases j using Fin.lastCases with
        | last => exact absurd hj (Fin.castSucc_lt_last i).not_gt
        | cast j => simpa using hlt j (Fin.castSucc_lt_castSucc_iff.1 hj)
      · refine ⟨Fin.last n, fun j hj ↦ ?_, by simpa using h⟩
        cases j using Fin.lastCases with
        | last => exact absurd hj (lt_irrefl _)
        | cast j => simp

end Snoc

theorem snoc_add_snoc [AddZeroClass M] (s t : Fin n →₀ M) (x y : M) :
    snoc s x + snoc t y = snoc (s + t) (x + y) := by
  first
  | ext i
    cases i using Fin.lastCases <;> simp

/-- A finitely supported function on `Fin 3` is determined by its values at three distinct
points `a, b, c`. -/
theorem ext_iff_of_fin_three [Zero M] {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {d d' : Fin 3 →₀ M} : d = d' ↔ d a = d' a ∧ d b = d' b ∧ d c = d' c := by
  first
  | refine ⟨by rintro rfl; simp, fun ⟨h₁, h₂, h₃⟩ => Finsupp.ext fun x => ?_⟩
    rcases (by omega : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl <;> assumption

end Finsupp
end -- closes the original EOF section from source line 28
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/Finsupp/Fin.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/MvPolynomial/Equiv.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Singling out an arbitrary variable of a polynomial ring in `n + 1` variables

Mathlib's `MvPolynomial.finSuccEquiv` identifies `R[X₀, …, Xₙ]` with the polynomial ring in the
variable `X₀` over `R[X₁, …, Xₙ]`. This file does the same with an arbitrary variable `Xₚ`
singled out: the remaining variables are indexed by `Fin n` through `p.succAbove`, as in the
equivalence `finSuccEquiv' p : Fin (n + 1) ≃ Option (Fin n)`.

This is the form in which a polynomial ring acquires one new variable in the middle of its
list, as happens to the coefficient ring of a grid complex when a grid diagram is stabilized.

## Main definitions

* `MvPolynomial.finSuccEquiv'`: the `R`-algebra isomorphism
  `R[X₀, …, Xₙ] ≃ R[X_{p.succAbove 0}, …, X_{p.succAbove (n-1)}][Xₚ]`.

## Main results

* `MvPolynomial.finSuccEquiv'_X_self`, `MvPolynomial.finSuccEquiv'_rename_succAbove`: the
  singled-out variable goes to the polynomial variable, and the others are constants.
* `MvPolynomial.polynomial_eval_finSuccEquiv'`: evaluating the polynomial variable at `a`
  substitutes `a` for `X p`.
* `MvPolynomial.finSuccEquiv'_zero`: for `p = 0` this is Mathlib's `MvPolynomial.finSuccEquiv`.
* `MvPolynomial.finSuccEquiv'_map`, `MvPolynomial.finSuccEquiv_map`: singling out a variable
  commutes with mapping the coefficients along a ring homomorphism.
* `MvPolynomial.polynomial_eval_map_finSuccEquiv'`, `MvPolynomial.polynomial_eval_map_finSuccEquiv`:
  specializing the other variables to a point `s` and then evaluating the polynomial variable at
  `y` is evaluating at the point obtained by inserting `y` into `s` at position `p`.

The last two results are the compatibility of this equivalence with coefficient maps and with
evaluation. They let a polynomial in `n + 1` variables be treated as a family of univariate
polynomials in `X p` parametrized by the other coordinates, with integer input mapped to the
reals either before or after the variable is singled out.

Dually, the last variable `Xₙ` can be moved into the coefficients instead, through Mathlib's
`MvPolynomial.optionEquivRight` after renaming along `finSuccEquivLast`. This identifies
`R[X₀, …, Xₙ]` with the polynomials in `X₀, …, Xₙ₋₁` whose coefficients are polynomials in `Xₙ`.
The coefficient of `Xᵘ` then has as its coefficient of `Xₙ ^ k` the coefficient of `f` at the
exponent `Finsupp.snoc u k` (`MvPolynomial.optionEquivRight_rename_finSuccEquivLast_coeff_coeff`).
This is the form used for Lazard evaluation, where the base variables are eliminated first and
the last variable is kept.

-/

public section

namespace MvPolynomial

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- The `R`-algebra isomorphism between polynomials in the variables `Fin (n + 1)` and
polynomials in the variable `X p` over the polynomials in the other variables, which are indexed
by `Fin n` through `p.succAbove`. -/
noncomputable def finSuccEquiv' (p : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (renameEquiv R (_root_.finSuccEquiv' p)).trans (optionEquivLeft R (Fin n))

variable {R}

/-- The singled-out variable becomes the polynomial variable. -/
@[simp]
theorem finSuccEquiv'_X_self (p : Fin (n + 1)) : finSuccEquiv' R p (X p) = Polynomial.X := by
  first
  | simp [finSuccEquiv', optionEquivLeft_X_none]

/-- A variable other than the singled-out one becomes a constant. -/
@[simp]
theorem finSuccEquiv'_X_succAbove (p : Fin (n + 1)) (i : Fin n) :
    finSuccEquiv' R p (X (p.succAbove i)) = Polynomial.C (X i) := by
  first
  | simp [finSuccEquiv', optionEquivLeft_X_some]

/-- Polynomials not involving the singled-out variable become constants. -/
@[simp]
theorem finSuccEquiv'_rename_succAbove (p : Fin (n + 1)) (f : MvPolynomial (Fin n) R) :
    finSuccEquiv' R p (rename p.succAbove f) = Polynomial.C f := by
  first
  | have : ((finSuccEquiv' R p).toAlgHom.comp (rename p.succAbove) :
        MvPolynomial (Fin n) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R)) = Polynomial.CAlgHom :=
      algHom_ext fun i => by simp
    exact DFunLike.congr_fun this f

/-- Constants stay constant. -/
@[simp]
theorem finSuccEquiv'_C (p : Fin (n + 1)) (r : R) :
    finSuccEquiv' R p (C r) = Polynomial.C (C r) :=
  (finSuccEquiv' R p).commutes r

/-- The polynomial variable comes from the singled-out variable. -/
@[simp]
theorem finSuccEquiv'_symm_X (p : Fin (n + 1)) :
    (finSuccEquiv' R p).symm Polynomial.X = X p :=
  (finSuccEquiv' R p).symm_apply_eq.mpr (finSuccEquiv'_X_self p).symm

/-- The constants come from the polynomials in the other variables. -/
@[simp]
theorem finSuccEquiv'_symm_C (p : Fin (n + 1)) (f : MvPolynomial (Fin n) R) :
    (finSuccEquiv' R p).symm (Polynomial.C f) = rename p.succAbove f :=
  (finSuccEquiv' R p).symm_apply_eq.mpr (finSuccEquiv'_rename_succAbove p f).symm

/-- Evaluating the singled-out variable at `a` is substituting `a` for `X p` and keeping the
other variables. -/
theorem polynomial_eval_finSuccEquiv' (p : Fin (n + 1)) (a : MvPolynomial (Fin n) R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    Polynomial.eval a (finSuccEquiv' R p f) = aeval (Fin.insertNth p a X) f := by
  first
  | induction f using MvPolynomial.induction_on with
    | C r =>
      rw [← algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes, Polynomial.algebraMap_apply,
        Polynomial.eval_C]
    | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
    | mul_X f i hf =>
      rw [map_mul, Polynomial.eval_mul, hf, map_mul, aeval_X]
      congr 1
      obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp

/-- Singling out the variable `X 0` is `MvPolynomial.finSuccEquiv`. -/
theorem finSuccEquiv'_zero : finSuccEquiv' R (0 : Fin (n + 1)) = finSuccEquiv R n := by
  first
  | rw [finSuccEquiv', finSuccEquiv, _root_.finSuccEquiv'_zero]

/-- Singling out a variable takes its partial derivative to the univariate derivative. -/
@[simp]
theorem finSuccEquiv'_pderiv (f : MvPolynomial (Fin (n + 1)) R) (p : Fin (n + 1)) :
    finSuccEquiv' R p (pderiv p f) = (finSuccEquiv' R p f).derivative := by
  first
  | induction f using MvPolynomial.induction_on with
    | C r => simp [finSuccEquiv'_C]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf =>
      obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;>
        simp [Derivation.leibniz, smul_eq_mul, pderiv_X, hf, Polynomial.derivative_mul,
          mul_comm]

section Map

variable {S : Type*} [CommSemiring S]

/-- Singling out a variable commutes with mapping the coefficients along `φ`. -/
theorem finSuccEquiv'_map (φ : R →+* S) (p : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) :
    finSuccEquiv' S p (map φ f) = (finSuccEquiv' R p f).map (map φ) := by
  first
  | induction f using MvPolynomial.induction_on with
    | C r => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f i hf =>
      simp only [map_mul, Polynomial.map_mul, hf, map_X]
      congr 1
      obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp

/-- Mapping the coefficients along `φ` commutes with the inverse of `finSuccEquiv' R p`. -/
theorem finSuccEquiv'_symm_map (φ : R →+* S) (p : Fin (n + 1))
    (f : Polynomial (MvPolynomial (Fin n) R)) :
    (finSuccEquiv' S p).symm (f.map (map φ)) = map φ ((finSuccEquiv' R p).symm f) := by
  first
  | rw [AlgEquiv.symm_apply_eq, finSuccEquiv'_map, AlgEquiv.apply_symm_apply]

/-- Singling out the variable `X 0` commutes with mapping the coefficients along `φ`. -/
theorem finSuccEquiv_map (φ : R →+* S) (f : MvPolynomial (Fin (n + 1)) R) :
    finSuccEquiv S n (map φ f) = (finSuccEquiv R n f).map (map φ) := by
  first
  | simpa only [finSuccEquiv'_zero] using finSuccEquiv'_map φ 0 f

/-- Specializing the variables other than `X p` along `φ` at the point `s`, and then evaluating
the polynomial variable at `y`, is evaluating along `φ` at the point obtained by inserting `y`
into `s` at position `p`. -/
theorem polynomial_eval_map_finSuccEquiv' (φ : R →+* S) (p : Fin (n + 1)) (s : Fin n → S)
    (y : S) (f : MvPolynomial (Fin (n + 1)) R) :
    ((finSuccEquiv' R p f).map (eval₂Hom φ s)).eval y = eval₂ φ (Fin.insertNth p y s) f := by
  first
  | induction f using MvPolynomial.induction_on with
    | C r => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hf, hg, eval₂_add]
    | mul_X f i hf =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hf, eval₂_mul, eval₂_X]
      congr 1
      obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp

/-- Specializing the variables `X 1, …, X n` along `φ` at the point `s`, and then evaluating the
polynomial variable at `y`, is evaluating along `φ` at the point `Fin.cons y s`. -/
theorem polynomial_eval_map_finSuccEquiv (φ : R →+* S) (s : Fin n → S) (y : S)
    (f : MvPolynomial (Fin (n + 1)) R) :
    ((finSuccEquiv R n f).map (eval₂Hom φ s)).eval y = eval₂ φ (Fin.cons y s) f := by
  first
  | simpa only [finSuccEquiv'_zero, Fin.insertNth_zero'] using
      polynomial_eval_map_finSuccEquiv' φ 0 s y f

end Map

/-- Rotating the last variable to coordinate zero before singling it out is the same as
singling out the last variable directly. This identifies the coordinate-zero convention for
polynomial families with the last-coordinate convention for successive base specialization. -/
theorem finSuccEquiv_rename_finRotate (f : MvPolynomial (Fin (n + 1)) R) :
    finSuccEquiv R n (rename (finRotate (n + 1)) f) =
      optionEquivLeft R (Fin n) (rename finSuccEquivLast f) := by
  first
  | have h : (finSuccEquiv R n).toAlgHom.comp (rename (finRotate (n + 1))) =
        (optionEquivLeft R (Fin n)).toAlgHom.comp (rename finSuccEquivLast) := by
      apply algHom_ext
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [finSuccEquiv_X_zero, optionEquivLeft_X_none]
      · simp [finSuccEquiv_X_succ, optionEquivLeft_X_some]
    exact DFunLike.congr_fun h f

/-- Moving the polynomial variable into the coefficient ring maps a constant multivariate
polynomial by the univariate constant-coefficient homomorphism. -/
theorem optionEquivRight_optionEquivLeft_symm_C {σ : Type*} (g : MvPolynomial σ R) :
    ((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) (Polynomial.C g) =
      map Polynomial.C g := by
  first
  | rw [AlgEquiv.trans_apply]
    induction g using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, optionEquivLeft_symm_C_X,
        optionEquivRight_X_some, hp, map_X]

/-- Moving the univariate variable into the coefficient ring commutes with specializing the
multivariate variables, while retaining the univariate variable as a polynomial variable. -/
theorem eval₂Hom_optionEquivRight_optionEquivLeft_symm {σ S : Type*} [CommSemiring S]
    (f : R →+* S) (x : σ → S) (p : Polynomial (MvPolynomial σ R)) :
    eval₂Hom (Polynomial.mapRingHom f) (Polynomial.C ∘ x)
        (((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) p) =
      p.map (eval₂Hom f x) := by
  first
  | have hC (g : MvPolynomial σ R) :
        eval₂Hom (Polynomial.mapRingHom f) (Polynomial.C ∘ x)
            (((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) (Polynomial.C g)) =
          Polynomial.C (eval₂Hom f x g) := by
      rw [optionEquivRight_optionEquivLeft_symm_C, eval₂Hom_map_hom,
        Polynomial.mapRingHom_comp_C]
      exact (map_eval₂Hom f x Polynomial.C g).symm
    have h : (eval₂Hom (Polynomial.mapRingHom f) (Polynomial.C ∘ x)).comp
        ((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) =
          Polynomial.mapRingHom (eval₂Hom f x) := by
      apply Polynomial.ringHom_ext
      · intro g
        simpa only [RingHom.comp_apply, RingHom.coe_coe, Polynomial.coe_mapRingHom,
          Polynomial.map_C] using hC g
      · simp
    exact RingHom.congr_fun h p

/-- Moving the univariate variable into the coefficient ring and then taking constant
coefficients of all coefficients recovers the constant coefficient in the univariate
variable. -/
theorem map_constantCoeff_optionEquivRight_optionEquivLeft_symm {σ : Type*}
    (p : Polynomial (MvPolynomial σ R)) :
    map Polynomial.constantCoeff (((optionEquivLeft R σ).symm.trans (optionEquivRight R σ)) p) =
      p.coeff 0 := by
  first
  | have hC : Polynomial.constantCoeff.comp (Polynomial.C : R →+* Polynomial R) = RingHom.id R := by
      ext
      simp
    have h : (map (Polynomial.constantCoeff (R := R))).comp
        ((optionEquivLeft R σ).symm.trans (optionEquivRight R σ) :
          Polynomial (MvPolynomial σ R) →+* MvPolynomial σ (Polynomial R)) =
          Polynomial.constantCoeff := by
      apply Polynomial.ringHom_ext
      · intro g
        rw [RingHom.comp_apply, RingHom.coe_coe, optionEquivRight_optionEquivLeft_symm_C, map_map,
          hC, map_id, Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]
      · simp
    exact RingHom.congr_fun h p

section Last

open Finsupp

/-- Moving the last variable into the coefficients sends the monomial `r • X ^ d` to the monomial
in the first `n` variables with exponent `init d` whose coefficient is `r • Xₙ ^ d (Fin.last n)`. -/
theorem optionEquivRight_rename_finSuccEquivLast_monomial (d : Fin (n + 1) →₀ ℕ) (r : R) :
    optionEquivRight R (Fin n) (rename finSuccEquivLast (monomial d r)) =
      monomial (init d) (Polynomial.monomial (d (Fin.last n)) r) := by
  first
  | rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_castSucc, Fin.init, ← Polynomial.C_mul_X_pow_eq_monomial]
    ring

/-- After moving the last variable into the coefficients, the coefficient of `Xₙ ^ k` in the
coefficient of `Xᵘ` is the coefficient of `f` at the exponent `Finsupp.snoc u k`. -/
theorem optionEquivRight_rename_finSuccEquivLast_coeff_coeff (f : MvPolynomial (Fin (n + 1)) R)
    (u : Fin n →₀ ℕ) (k : ℕ) :
    ((optionEquivRight R (Fin n) (rename finSuccEquivLast f)).coeff u).coeff k =
      f.coeff (snoc u k) := by
  first
  | induction f using MvPolynomial.induction_on' with
    | monomial d r =>
      simp only [optionEquivRight_rename_finSuccEquivLast_monomial, coeff_monomial, eq_snoc_iff,
        ite_and]
      split_ifs <;> simp [Polynomial.coeff_monomial, *]
    | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp,
        hq]

end Last

end MvPolynomial
end -- closes the original EOF section from source line 58
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/MvPolynomial/Equiv.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Reductum.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Polynomial reducta

The reductum `p.reductum k` retains exactly the terms of `p` of degree strictly below `k`.
The finite set `p.reducta` contains the reducta at every cutoff through `p.natDegree + 1`, so it
includes both zero and `p` itself.  After any coefficient specialization, one member of this set
maps to the specialized polynomial: take the cutoff immediately above its new degree.  This is
the finite degree-case decomposition needed when polynomial degrees can drop under specialization.

The reductum is `PowerSeries.trunc` applied to `p` viewed as a power series.  Reducta also agree
with repeatedly deleting leading terms, connecting the fixed cutoffs used for specialization to
Mathlib's `eraseLead` API.

## Main results

* `Polynomial.coeff_reductum`: a reductum keeps precisely the coefficients below its cutoff.
* `Polynomial.reductum_reductum`: nested reducta reduce to the smaller cutoff.
* `Polynomial.derivative_reductum`: differentiation lowers the cutoff by one.
* `Polynomial.reductum_natDegree`: the cutoff at the degree deletes the leading term.
* `Polynomial.reducta_map`: coefficient maps carry the reducta onto the reducta of the mapped
  polynomial, with no injectivity or degree-preservation hypothesis.
* `Polynomial.exists_mem_reducta_map_eq`: every coefficient specialization is the image of a
  reductum of the original polynomial.
* `Polynomial.reducta_eq_eraseLeadOrbit`: the bounded cutoffs give exactly the finite orbit under
  repeated deletion of leading terms.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Chapters 4 and 11.
-/

public section

namespace Polynomial

open Polynomial

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The part of `p` of degree strictly below `k`. -/
noncomputable def reductum (p : R[X]) (k : ℕ) : R[X] :=
  PowerSeries.trunc k (p : PowerSeries R)

/-- A reductum is the truncation of `p`, viewed as a power series, at the same cutoff. -/
theorem reductum_eq_trunc (p : R[X]) (k : ℕ) :
    p.reductum k = PowerSeries.trunc k (p : PowerSeries R) := by
  first
  | rw [reductum]

/-- A reductum keeps the coefficients strictly below its cutoff and discards the rest. -/
@[simp, grind =]
theorem coeff_reductum (p : R[X]) (k i : ℕ) :
    (p.reductum k).coeff i = if i < k then p.coeff i else 0 := by
  first
  | simp [reductum, PowerSeries.coeff_trunc]

/-- A reductum is the sum of the monomials of `p` below its cutoff. -/
theorem reductum_eq_sum (p : R[X]) (k : ℕ) :
    p.reductum k = ∑ i ∈ Finset.range k, monomial i (p.coeff i) := by
  first
  | ext i
    simp [coeff_monomial]

/-- The reductum at cutoff zero is zero. -/
@[simp]
theorem reductum_zero (p : R[X]) : p.reductum 0 = 0 := by
  first
  | ext
    simp

/-- Every reductum of the zero polynomial is zero. -/
@[simp]
theorem zero_reductum (k : ℕ) :
    (0 : R[X]).reductum k = 0 := by
  first
  | ext
    simp

/-- Increasing the cutoff by one adjoins the coefficient at the old cutoff. -/
theorem reductum_succ (p : R[X]) (k : ℕ) :
    p.reductum (k + 1) = p.reductum k + monomial k (p.coeff k) := by
  first
  | simpa [reductum] using PowerSeries.trunc_succ (p : PowerSeries R) k

/-- The degree of a reductum is strictly below its cutoff. -/
theorem degree_reductum_lt (p : R[X]) (k : ℕ) :
    (p.reductum k).degree < k := by
  first
  | exact PowerSeries.degree_trunc_lt (p : PowerSeries R) k

/-- The natural degree of a reductum at a positive cutoff is strictly below that cutoff. -/
theorem natDegree_reductum_lt (p : R[X]) (k : ℕ) :
    (p.reductum (k + 1)).natDegree < k + 1 := by
  first
  | exact PowerSeries.natDegree_trunc_lt (p : PowerSeries R) k

/-- A cutoff strictly above the degree does not change a polynomial. -/
theorem reductum_eq_self {p : R[X]} {k : ℕ} (h : p.natDegree < k) :
    p.reductum k = p := by
  first
  | ext i
    rw [coeff_reductum, ite_eq_left_iff]
    intro hi
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Cutting off immediately above the degree returns the original polynomial, including for zero. -/
@[simp]
theorem reductum_natDegree_add_one (p : R[X]) :
    p.reductum (p.natDegree + 1) = p := by
  first
  | exact p.reductum_eq_self (Nat.lt_succ_self _)

/-- Nested reducta use the minimum of their cutoffs. -/
@[simp]
theorem reductum_reductum (p : R[X]) (k l : ℕ) :
    (p.reductum l).reductum k = p.reductum (min k l) := by
  first
  | ext i
    simp only [coeff_reductum, lt_min_iff]
    by_cases hk : i < k <;> by_cases hl : i < l <;> simp [hk, hl]

/-- Taking a smaller reductum after a larger one is the same as taking the smaller reductum
directly. -/
theorem reductum_reductum_of_le (p : R[X]) {k l : ℕ} (h : k ≤ l) :
    (p.reductum l).reductum k = p.reductum k := by
  first
  | rw [reductum_reductum, min_eq_left h]

/-- Reducta commute with coefficient maps, with no degree-preservation hypothesis. -/
@[simp]
theorem reductum_map (f : R →+* S) (p : R[X]) (k : ℕ) :
    (p.map f).reductum k = (p.reductum k).map f := by
  first
  | ext i
    simp [apply_ite f]

/-- Differentiating a reductum lowers its cutoff by one. -/
theorem derivative_reductum (p : R[X]) (k : ℕ) :
    (p.reductum (k + 1)).derivative = p.derivative.reductum k := by
  first
  | ext i
    simp only [coeff_derivative, coeff_reductum]
    by_cases hi : i < k <;> simp [hi]

/-- The reductum at the degree is Mathlib's operation deleting the leading term. -/
theorem reductum_natDegree (p : R[X]) :
    p.reductum p.natDegree = p.eraseLead := by
  first
  | ext i
    rw [coeff_reductum, eraseLead_coeff]
    by_cases hi : i < p.natDegree
    · simp [hi, hi.ne]
    · by_cases hieq : i = p.natDegree
      · simp [hieq]
      · have hlt : p.natDegree < i := lt_of_le_of_ne (Nat.le_of_not_gt hi) (Ne.symm hieq)
        simp [hi, hieq, coeff_eq_zero_of_natDegree_lt hlt]

/-- Below the degree of `p`, taking a reductum is unaffected by first deleting the leading term. -/
theorem reductum_eraseLead (p : R[X]) {k : ℕ} (h : k ≤ p.natDegree) :
    p.eraseLead.reductum k = p.reductum k := by
  first
  | ext i
    simp only [coeff_reductum, eraseLead_coeff]
    by_cases hi : i < k
    · have hine : i ≠ p.natDegree := (hi.trans_le h).ne
      simp [hi, hine]
    · simp [hi]

/-- A cutoff above the degree of `p.eraseLead` but not above the degree of `p` deletes exactly
the leading term. -/
theorem reductum_eq_eraseLead_of_lt_of_le {p : R[X]} {k : ℕ}
    (h₁ : p.eraseLead.natDegree < k) (h₂ : k ≤ p.natDegree) :
    p.reductum k = p.eraseLead := by
  first
  | rw [← p.reductum_eraseLead h₂, p.eraseLead.reductum_eq_self h₁]

/-- The finite set of all reducta at cutoffs from zero through one above the degree. -/
noncomputable def reducta (p : R[X]) : Finset R[X] := by
  first
  | classical
    exact (Finset.range (p.natDegree + 2)).image p.reductum

/-- Membership in `reducta` is membership at one of its bounded cutoffs. -/
theorem mem_reducta {p q : R[X]} :
    q ∈ p.reducta ↔ ∃ k < p.natDegree + 2, p.reductum k = q := by
  first
  | classical
    simp [reducta]

/-- Zero belongs to the reducta of every polynomial. -/
@[simp]
theorem zero_mem_reducta (p : R[X]) : 0 ∈ p.reducta := by
  first
  | rw [mem_reducta]
    exact ⟨0, by omega, p.reductum_zero⟩

/-- Every polynomial belongs to its own reducta. -/
@[simp]
theorem self_mem_reducta (p : R[X]) : p ∈ p.reducta := by
  first
  | rw [mem_reducta]
    exact ⟨p.natDegree + 1, by omega, p.reductum_natDegree_add_one⟩

/-- The reductum at every cutoff belongs to the reducta, including cutoffs past the degree. -/
@[simp]
theorem reductum_mem_reducta (p : R[X]) (k : ℕ) : p.reductum k ∈ p.reducta := by
  first
  | by_cases hk : k < p.natDegree + 2
    · exact mem_reducta.2 ⟨k, hk, rfl⟩
    · rw [p.reductum_eq_self (by omega)]
      exact p.self_mem_reducta

/-- Deleting the leading term produces a member of the reducta. -/
theorem eraseLead_mem_reducta (p : R[X]) :
    p.eraseLead ∈ p.reducta := by
  first
  | rw [mem_reducta]
    exact ⟨p.natDegree, by omega, p.reductum_natDegree⟩

/-- The only reductum of the zero polynomial is zero. -/
@[simp]
theorem reducta_zero : (0 : R[X]).reducta = {0} := by
  first
  | ext q
    rw [mem_reducta, Finset.mem_singleton]
    constructor
    · rintro ⟨k, _, hq⟩
      simpa using hq.symm
    · intro hq
      exact ⟨0, by omega, by simp [hq]⟩

open scoped Classical in
/-- The reducta consist of `p` together with the reducta after deleting its leading term. -/
theorem reducta_eq_insert_eraseLead_reducta (p : R[X]) :
    p.reducta = insert p p.eraseLead.reducta := by
  first
  | classical
    ext q
    constructor
    · intro hq
      rw [mem_reducta] at hq
      obtain ⟨k, hk, rfl⟩ := hq
      rw [Finset.mem_insert]
      by_cases hkp : k ≤ p.natDegree
      · right
        by_cases hke : k < p.eraseLead.natDegree + 2
        · rw [mem_reducta]
          exact ⟨k, hke, p.reductum_eraseLead hkp⟩
        · rw [reductum_eq_eraseLead_of_lt_of_le (by omega) hkp]
          exact p.eraseLead.self_mem_reducta
      · left
        have hk' : k = p.natDegree + 1 := by omega
        simp [hk']
    · intro hq
      rw [Finset.mem_insert] at hq
      rcases hq with hqp | hq
      · subst q
        exact p.self_mem_reducta
      · rw [mem_reducta] at hq
        obtain ⟨k, _, rfl⟩ := hq
        by_cases hkp : k ≤ p.natDegree
        · rw [mem_reducta]
          exact ⟨k, by omega, (p.reductum_eraseLead hkp).symm⟩
        · have hdeg : p.eraseLead.natDegree < k :=
            p.eraseLead_natDegree_le_aux.trans_lt (Nat.lt_of_not_ge hkp)
          rw [p.eraseLead.reductum_eq_self hdeg]
          exact p.eraseLead_mem_reducta

/-- The finite orbit obtained by repeatedly deleting leading terms, including the zero polynomial
at the end. -/
noncomputable def eraseLeadOrbit (p : R[X]) : Finset R[X] := by
  first
  | classical
    exact (Finset.range (p.support.card + 1)).image fun k ↦ (eraseLead^[k]) p

/-- Membership in the `eraseLead` orbit is being one of the first `p.support.card + 1` iterates
of `eraseLead` on `p`. -/
theorem mem_eraseLeadOrbit {p q : R[X]} :
    q ∈ p.eraseLeadOrbit ↔ ∃ k ≤ p.support.card, (eraseLead^[k]) p = q := by
  first
  | classical
    simp [eraseLeadOrbit]

/-- The orbit of zero under `eraseLead` is the singleton containing zero. -/
@[simp]
theorem eraseLeadOrbit_zero :
    eraseLeadOrbit (0 : R[X]) = {0} := by
  first
  | classical
    simp [eraseLeadOrbit]

open scoped Classical in
/-- The `eraseLead` orbit of a polynomial is the polynomial together with the orbit of the
polynomial with its leading term deleted. -/
theorem eraseLeadOrbit_eq_insert (p : R[X]) :
    p.eraseLeadOrbit = insert p p.eraseLead.eraseLeadOrbit := by
  first
  | classical
    by_cases hp : p = 0
    · subst hp
      simp
    ext q
    simp only [eraseLeadOrbit, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => simp
      | succ k =>
          right
          refine ⟨k, ?_, ?_⟩
          · have hcard := card_support_eraseLead_add_one hp
            omega
          · exact Function.iterate_succ_apply eraseLead k p
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · refine ⟨k + 1, ?_, ?_⟩
        · have hcard := card_support_eraseLead_add_one hp
          omega
        · exact (Function.iterate_succ_apply eraseLead k p).symm

/-- The finite set of reducta at bounded cutoffs is exactly the finite orbit under deletion of
leading terms. -/
theorem reducta_eq_eraseLeadOrbit (p : R[X]) :
    p.reducta = p.eraseLeadOrbit := by
  first
  | classical
    induction hn : p.support.card using Nat.strong_induction_on generalizing p with
    | h n ih =>
        by_cases hp : p = 0
        · subst p
          rw [reducta_zero, eraseLeadOrbit_zero]
        · have hcard : p.eraseLead.support.card < n := by
            have := card_support_eraseLead_add_one hp
            omega
          rw [p.reducta_eq_insert_eraseLead_reducta, p.eraseLeadOrbit_eq_insert,
            ih _ hcard p.eraseLead rfl]

/-- Every iterate of `eraseLead` on `p` lies in its `eraseLead` orbit, including the iterates past
the point where the orbit reaches zero. -/
theorem iterate_eraseLead_mem_eraseLeadOrbit (p : R[X]) (k : ℕ) :
    (eraseLead^[k]) p ∈ p.eraseLeadOrbit := by
  first
  | classical
    rw [← reducta_eq_eraseLeadOrbit]
    induction k generalizing p with
    | zero => exact p.self_mem_reducta
    | succ k ih =>
        rw [Function.iterate_succ_apply, reducta_eq_insert_eraseLead_reducta]
        exact Finset.mem_insert_of_mem (ih _)

open scoped Classical in
/-- Coefficient maps carry all reducta exactly to the reducta of the mapped polynomial, with no
injectivity or degree-preservation hypothesis. -/
theorem reducta_map (f : R →+* S) (p : R[X]) :
    (p.map f).reducta = p.reducta.image (Polynomial.map f) := by
  first
  | classical
    have hdeg : (p.map f).natDegree ≤ p.natDegree := natDegree_map_le
    ext q
    rw [Finset.mem_image]
    constructor
    · rw [mem_reducta]
      rintro ⟨k, hk, rfl⟩
      exact ⟨p.reductum k, mem_reducta.2 ⟨k, by omega, rfl⟩, (p.reductum_map f k).symm⟩
    · rintro ⟨_, hq, rfl⟩
      obtain ⟨k, -, rfl⟩ := mem_reducta.1 hq
      rw [← reductum_map]
      by_cases hk : k < (p.map f).natDegree + 2
      · exact mem_reducta.2 ⟨k, hk, rfl⟩
      · rw [reductum_eq_self (by omega)]
        exact (p.map f).self_mem_reducta

/-- Cutting off immediately above the degree after specialization maps back to the specialized
polynomial.  This gives an explicit member of `p.reducta` witnessing
`exists_mem_reducta_map_eq`. -/
theorem map_reductum_natDegree_map_add_one (f : R →+* S) (p : R[X]) :
    (p.reductum ((p.map f).natDegree + 1)).map f = p.map f := by
  first
  | rw [← reductum_map, reductum_natDegree_add_one]

/-- Cutting off immediately above the degree after specialization gives a reductum whose own
degree is the specialized degree, so formal degree bounds taken at this reductum are the actual
degrees after specialization. -/
theorem natDegree_reductum_natDegree_map_add_one (f : R →+* S) (p : R[X]) :
    (p.reductum ((p.map f).natDegree + 1)).natDegree = (p.map f).natDegree := by
  first
  | refine Nat.le_antisymm (Nat.lt_succ_iff.mp (p.natDegree_reductum_lt _)) ?_
    conv_lhs => rw [← map_reductum_natDegree_map_add_one f p]
    exact natDegree_map_le

/-- Every coefficient specialization is the image of a member of the original polynomial's finite
set of reducta. -/
theorem exists_mem_reducta_map_eq (f : R →+* S) (p : R[X]) :
    ∃ q ∈ p.reducta, q.map f = p.map f := by
  first
  | classical
    have h := (p.map f).self_mem_reducta
    rw [reducta_map, Finset.mem_image] at h
    exact h

end Polynomial
end -- closes the original EOF section from source line 43
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Reductum.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Coeff/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Coefficients of shifted polynomials with a degree bound

Multiplication by `X ^ l` shifts a polynomial's coefficients by `l`. When its degree is
bounded by `n`, the shifted coefficients vanish outside the window from `l` to `l + n`.
This identity identifies bounded coefficient rows with coefficients of shifted polynomials.
-/

public section

namespace TauCeti

open Polynomial

/-- The coefficients of `X ^ l * p` vanish outside the window from `l` to `l + n`
when `p.natDegree ≤ n`. -/
theorem _root_.Polynomial.coeff_X_pow_mul_of_natDegree_le {R : Type*} [Semiring R]
    {p : R[X]} {n : ℕ} (hp : p.natDegree ≤ n) (l d : ℕ) :
    (X ^ l * p).coeff d = if l ≤ d ∧ d ≤ l + n then p.coeff (d - l) else 0 := by
  first
  | rw [coeff_X_pow_mul']
    by_cases h : l ≤ d
    · by_cases h' : d ≤ l + n
      · simp [h, h']
      · have hz : p.coeff (d - l) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h, h', hz]
    · simp [h]

end TauCeti
end -- closes the original EOF section from source line 18
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Coeff/Basic.lean -/

/- BEGIN SOURCE: TauCeti/Data/Finset/Inversions.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Inversions of a map on a finite set

For a map `f : α → β` between linear orders and a finite set `s ⊆ α`, the inversions of `f` on
`s` are the pairs `a < b` of elements of `s` whose order `f` reverses, `f b < f a`. When `f` is
injective, the parity of their number is the sign of the permutation of `s` obtained by comparing
the order of `s` with the order of its image `f(s)`. For a permutation `σ` of `Fin n`,
`TauCeti.sign_eq_neg_one_pow_card_inversion` identifies `(-1) ^ #(Finset.univ.inversions σ)` with
`Equiv.Perm.sign σ`.

These signs compare two orderings of the same finite set. In a signed cube totalization the edge
`S ⟶ S ∪ {a}` carries the sign `(-1) ^ #{b ∈ S | b < a}`, and reordering the indices of the cube
by `f` changes these signs by the inversion signs of `f` on the two vertices of the edge
(`Finset.neg_one_pow_card_inversions_insert`). Inversion signs are multiplicative under
composition (`Finset.neg_one_pow_card_inversions_comp`).

## Main definitions

* `Finset.inversions f s`: the pairs `(a, b)` of elements of `s` with `a < b` and `f b < f a`.

## Main results

* `Finset.inversions_univ`: on a whole finite type, the inversions are all pairs `a < b` with
  `f b < f a`.
* `Finset.card_inversions_insert`: adjoining a new element `a` to `s` adds the inversions
  involving `a`.
* `Finset.card_inversions_insert_add_card_filter_lt`: for an injective map, the same comparison
  of `insert a s` with `s` as a count of elements, up to an even number.
* `Finset.neg_one_pow_card_inversions_insert`: the inversion sign of an injective map on
  `insert a s`, compared with that on `s`, is the sign relating the position of `a` in `s` to the
  position of `f a` in `f(s)`.
* `Finset.even_card_inversions_comp`: the inversion counts of `f` on `s`, of `g` on `f(s)` and of
  `g ∘ f` on `s` add up to an even number.
* `Finset.neg_one_pow_card_inversions_comp`: the inversion sign of `g ∘ f` on `s` is the product
  of the inversion signs of `f` on `s` and of `g` on `f(s)`.
-/

public section

open Function

namespace Finset

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- The inversions of `f` on `s`: the pairs `(a, b)` of elements of `s` with `a < b` whose order
`f` reverses, `f b < f a`. -/
def inversions (f : α → β) (s : Finset α) : Finset (α × α) :=
  {p ∈ s ×ˢ s | p.1 < p.2 ∧ f p.2 < f p.1}

@[simp]
theorem mem_inversions {f : α → β} {s : Finset α} {p : α × α} :
    p ∈ s.inversions f ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 ∧ f p.2 < f p.1 := by
  first
  | simp [inversions, and_assoc]

@[simp]
theorem inversions_empty (f : α → β) : (∅ : Finset α).inversions f = ∅ := by
  first
  | ext
    simp

/-- A monotone map has no inversions. -/
theorem inversions_eq_empty_of_monotone {f : α → β} (hf : Monotone f) (s : Finset α) :
    s.inversions f = ∅ := by
  first
  | ext p
    simp only [mem_inversions, notMem_empty, iff_false, not_and]
    exact fun _ _ h ↦ (hf h.le).not_gt

/-- On the whole of a finite type, the inversions of `f` are all the pairs `a < b` with
`f b < f a`. -/
theorem inversions_univ [Fintype α] (f : α → β) :
    univ.inversions f = univ.filter fun p : α × α ↦ p.1 < p.2 ∧ f p.2 < f p.1 := by
  first
  | rw [inversions, univ_product_univ]

@[simp]
theorem inversions_id (s : Finset α) : s.inversions id = ∅ :=
  inversions_eq_empty_of_monotone monotone_id s

/-- Adjoining a new element `a` to `s` adds the inversions `(b, a)` with `b < a` and the
inversions `(a, b)` with `a < b`. -/
theorem card_inversions_insert (f : α → β) {s : Finset α} {a : α} (ha : a ∉ s) :
    #((insert a s).inversions f) = #(s.inversions f) + #{b ∈ s | b < a ∧ f a < f b} +
      #{b ∈ s | a < b ∧ f b < f a} := by
  first
  | have hdecomp : (insert a s).inversions f = s.inversions f ∪
        {b ∈ s | b < a ∧ f a < f b}.image (·, a) ∪ {b ∈ s | a < b ∧ f b < f a}.image (a, ·) := by
      ext ⟨x, y⟩
      simp only [mem_inversions, mem_insert, mem_union, mem_image, mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | hx, rfl | hy, hxy, hf⟩
        · exact absurd hxy (lt_irrefl _)
        · exact Or.inr ⟨y, ⟨hy, hxy, hf⟩, rfl, rfl⟩
        · exact Or.inl (Or.inr ⟨x, ⟨hx, hxy, hf⟩, rfl, rfl⟩)
        · exact Or.inl (Or.inl ⟨hx, hy, hxy, hf⟩)
      · rintro ((⟨hx, hy, hxy, hf⟩ | ⟨b, ⟨hb, hba, hfb⟩, rfl, rfl⟩) | ⟨b, ⟨hb, hab, hfb⟩, rfl, rfl⟩)
        · exact ⟨Or.inr hx, Or.inr hy, hxy, hf⟩
        · exact ⟨Or.inr hb, Or.inl rfl, hba, hfb⟩
        · exact ⟨Or.inl rfl, Or.inr hb, hab, hfb⟩
    rw [hdecomp, card_union_of_disjoint, card_union_of_disjoint,
      card_image_of_injective _ (Prod.mk_left_injective a),
      card_image_of_injective _ (Prod.mk_right_injective a)]
    · rw [disjoint_left]
      simp only [mem_inversions, mem_image, mem_filter, not_exists, not_and]
      rintro p ⟨-, hp, -⟩ b - rfl
      exact ha hp
    · rw [disjoint_left]
      simp only [mem_union, mem_inversions, mem_image, mem_filter, not_exists, not_and]
      rintro p (⟨hp, -⟩ | ⟨b, ⟨hb, -⟩, rfl⟩) c - h
      · subst h
        exact ha hp
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact ha hb

/-- For an injective map and `a ∉ s`, the inversions on `insert a s` and the elements of `s`
below `a` together count the inversions on `s` and the elements of `s` whose image lies below
`f a`, up to an even number. -/
theorem card_inversions_insert_add_card_filter_lt {f : α → β} (hf : Injective f)
    {s : Finset α} {a : α} (ha : a ∉ s) :
    #((insert a s).inversions f) + #{b ∈ s | b < a} =
      #(s.inversions f) + #{b ∈ s | f b < f a} + 2 * #{b ∈ s | b < a ∧ f a < f b} := by
  first
  | have hne {b : α} (hb : b ∈ s) : b ≠ a := fun h ↦ ha (h ▸ hb)
    -- Split the elements below `a`, and those whose image lies below `f a`, according to the
    -- other order.
    have h₁ := card_filter_add_card_filter_not (s := {b ∈ s | b < a}) (fun b ↦ f b < f a)
    have h₂ := card_filter_add_card_filter_not (s := {b ∈ s | f b < f a}) (fun b ↦ b < a)
    simp only [filter_filter] at h₁ h₂
    rw [filter_congr fun b hb ↦ show b < a ∧ ¬f b < f a ↔ b < a ∧ f a < f b by
      grind [hf.ne (hne hb)]] at h₁
    rw [filter_congr fun b hb ↦ show f b < f a ∧ ¬b < a ↔ a < b ∧ f b < f a by
      grind [hne hb]] at h₂
    rw [filter_congr fun b _ ↦ show f b < f a ∧ b < a ↔ b < a ∧ f b < f a from and_comm] at h₂
    rw [card_inversions_insert f ha]
    omega

/-- **Reordering signs along an edge.** For an injective map `f` and `a ∉ s`, the inversion sign
of `f` on `insert a s`, times the sign recording the position of `a` in `s`, is the inversion sign
of `f` on `s` times the sign recording the position of `f a` in `f(s)`. -/
theorem neg_one_pow_card_inversions_insert {R : Type*} [Monoid R] [HasDistribNeg R]
    {f : α → β} (hf : Injective f) {s : Finset α} {a : α} (ha : a ∉ s) :
    (-1 : R) ^ #((insert a s).inversions f) * (-1) ^ #{b ∈ s | b < a} =
      (-1) ^ #(s.inversions f) * (-1) ^ #{b ∈ s | f b < f a} := by
  first
  | rw [← pow_add, ← pow_add, card_inversions_insert_add_card_filter_lt hf ha, pow_add _ _ (2 * _),
      pow_mul, neg_one_sq, one_pow, mul_one]

/-- The parities of the inversion counts of `f` on `s`, of `g` on `f(s)` and of `g ∘ f` on `s` add
up to zero. -/
theorem even_card_inversions_comp {f : α ↪ β} {g : β → γ} (hg : Injective g)
    (s : Finset α) :
    Even (#(s.inversions (g ∘ f)) + #(s.inversions f) + #((s.map f).inversions g)) := by
  first
  | classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfa : f a ∉ s.map f := by simpa using ha
      have h₁ := card_inversions_insert_add_card_filter_lt (hg.comp f.injective) ha
      have h₂ := card_inversions_insert_add_card_filter_lt f.injective ha
      have h₃ := card_inversions_insert_add_card_filter_lt hg hfa
      rw [map_insert]
      rw [filter_map, card_map, filter_map, card_map] at h₃
      simp only [comp_apply] at h₁ h₃ ⊢
      rw [Nat.even_iff] at ih ⊢
      omega

/-- **Inversion signs are multiplicative.** For an embedding `f` and an injective map `g`, the
inversion sign of `g ∘ f` on `s` is the product of the inversion signs of `f` on `s` and of `g` on
`f(s)`. -/
theorem neg_one_pow_card_inversions_comp {R : Type*} [Monoid R] [HasDistribNeg R] (f : α ↪ β)
    {g : β → γ} (hg : Injective g) (s : Finset α) :
    (-1 : R) ^ #(s.inversions (g ∘ f)) =
      (-1) ^ #(s.inversions f) * (-1) ^ #((s.map f).inversions g) := by
  first
  | have h := even_card_inversions_comp (f := f) hg s
    rw [add_assoc, Nat.even_add] at h
    rw [← pow_add]
    rcases Nat.even_or_odd #(s.inversions (g ∘ f)) with h' | h'
    · rw [h'.neg_one_pow, (h.1 h').neg_one_pow]
    · have h'' : Odd (#(s.inversions f) + #((s.map f).inversions g)) :=
        Nat.not_even_iff_odd.1 fun h'' ↦ Nat.not_even_iff_odd.2 h' (h.2 h'')
      rw [h'.neg_one_pow, h''.neg_one_pow]

end Finset
end -- closes the original EOF section from source line 48
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/Finset/Inversions.lean -/

/- BEGIN SOURCE: TauCeti/GroupTheory/Perm/Inversion.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Signs of permutations, inversions, and signed-sum reindexing

An *inversion* of `σ : Equiv.Perm (Fin n)` is a pair of indices `i < j` with `σ j < σ i`. The
sign of `σ` is `(-1)` raised to the number of inversions. Mathlib exposes the sign as the product
`Equiv.Perm.sign_eq_prod_prod_Ioi`; this file turns that product into the cardinality of the
finite set of inversions, which is the form met by combinatorial permutation counts. It also
records the sign of a shuffle of two ordered blocks. Finally, it uses the sign of a block swap to
reindex signed sums over permutations when rotating index blocks.

## Main results

* `TauCeti.sign_eq_neg_one_pow_card_inversion`: the sign of a permutation `σ` of `Fin n` is
  `(-1)` to the number of its inversions `Finset.univ.inversions σ`.
* `Fin.sign_revPerm`: reversing `Fin n` has sign `(-1) ^ n.choose 2`.
* `TauCeti.sign_shuffle`: the sign of a shuffle permutation is a power of `-1`.
* `TauCeti.sign_finAddFlip_trans_finCongr`: the block swap of `Fin (m + n)`, which exchanges the
  first `m` indices with the last `n`, has sign `(-1) ^ (m * n)`.
* `TauCeti.sum_sign_smul_permCongr_mul`: reindexing a signed sum over permutations along an
  equivalence followed by right multiplication.
* `TauCeti.sum_sign_smul_rotate_blocks`: reindexing a signed sum over permutations along a
  block swap moves the last block of `k` indices in front of the other `l + m` at the cost of
  the sign `(-1) ^ (k * (l + m))`; graded identities for iterated wedge products reorder their
  factors this way.

The sign of the block swap was first proved on the earlier Tau Ceti split branch at commit
`05c2722248` and is adapted here to current `main`.
-/

public section

namespace TauCeti

variable {n : ℕ}

/-- The sign of a permutation of `Fin n` is `(-1)` raised to the number of its inversions
`Finset.univ.inversions σ`, the pairs of columns `i < j` whose values are in the opposite order. -/
theorem sign_eq_neg_one_pow_card_inversion (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Finset.univ.inversions σ).card := by
  first
  | classical
    rw [Finset.inversions_univ]
    have hIoi : ∀ i : Fin n, Finset.Ioi i = Finset.univ.filter fun j : Fin n => i < j := by
      intro i
      ext j
      simp
    have hprod :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1)) =
          ∏ p ∈ Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2,
            (if σ p.1 < σ p.2 then (1 : ℤˣ) else -1) := by
      rw [Finset.prod_filter, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => by rw [hIoi i, Finset.prod_filter]
    have hinv :
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).filter
            (fun p => ¬ σ p.1 < σ p.2) =
          Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1 := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun p _ => ?_
      constructor
      · rintro ⟨hlt, hnot⟩
        have hne : σ p.1 ≠ σ p.2 := fun h => (ne_of_lt hlt) (σ.injective h)
        exact ⟨hlt, lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)⟩
      · rintro ⟨hlt, hgt⟩
        exact ⟨hlt, not_lt.mpr (le_of_lt hgt)⟩
    rw [σ.sign_eq_prod_prod_Ioi, hprod, Finset.prod_ite]
    simp only [Finset.prod_const_one, Finset.prod_const, one_mul]
    rw [hinv]

/-- Reversing the order of `Fin n` has sign `(-1) ^ n.choose 2`: every pair of indices is an
inversion. -/
@[simp]
theorem _root_.Fin.sign_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = (-1) ^ n.choose 2 := by
  first
  | have h : (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
        Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 :=
      Finset.filter_congr fun p _ => by simp
    rw [sign_eq_neg_one_pow_card_inversion, Finset.inversions_univ, h,
      Fintype.card_product_filter_lt, Fintype.card_fin]

private lemma card_inversion_finAddFlip_trans_finCongr (m n : ℕ) :
    (Finset.univ.filter fun p : Fin (m + n) × Fin (m + n) =>
      p.1 < p.2 ∧
        (finAddFlip.trans (finCongr (add_comm n m))) p.2 <
          (finAddFlip.trans (finCongr (add_comm n m))) p.1).card = m * n := by
  first
  | classical
    let e := Equiv.prodCongr
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))
    let f : Fin m × Fin n ↪ (Fin m ⊕ Fin n) × (Fin m ⊕ Fin n) :=
      ⟨Prod.map Sum.inl Sum.inr, Sum.inl_injective.prodMap Sum.inr_injective⟩
    calc
      _ = ((Finset.univ.filter fun p : (Fin m ⊕ Fin n) × (Fin m ⊕ Fin n) =>
          (e p).1 < (e p).2 ∧
            (finAddFlip.trans (finCongr (add_comm n m))) (e p).2 <
              (finAddFlip.trans (finCongr (add_comm n m))) (e p).1).map e.toEmbedding).card := by
        congr 1
        ext p
        simp [e]
      _ = m * n := by
        rw [Finset.card_map]
        have hfilter :
            (Finset.univ.filter fun p : (Fin m ⊕ Fin n) × (Fin m ⊕ Fin n) =>
              (e p).1 < (e p).2 ∧
                (finAddFlip.trans (finCongr (add_comm n m))) (e p).2 <
                  (finAddFlip.trans (finCongr (add_comm n m))) (e p).1) =
              Finset.univ.map f := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e, f,
            Equiv.prodCongr_apply, Function.Embedding.coeFn_mk, Prod.map_apply, Prod.exists,
            Prod.mk.injEq]
          rcases a with a | a <;> rcases b with b | b <;>
            simp [finAddFlip, Fin.ext_iff, ← Fin.val_fin_lt, Fin.val_castAdd, Fin.val_natAdd,
              Fin.val_addNat] <;> omega
        rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]

/-- The block swap of `Fin (m + n)`, exchanging the first `m` indices with the last `n` while
preserving the order within each block, has sign `(-1) ^ (m * n)`: its inversions are exactly the
`m * n` pairs taken from different blocks. -/
theorem sign_finAddFlip_trans_finCongr (m n : ℕ) :
    Equiv.Perm.sign (finAddFlip.trans (finCongr (add_comm n m))) = (-1) ^ (m * n) := by
  first
  | rw [sign_eq_neg_one_pow_card_inversion, Finset.inversions_univ,
      card_inversion_finAddFlip_trans_finCongr]

section

open _root_.Finset

variable {k : ℕ}

/-- The sign of a shuffle permutation.  Let `e : Fin k ⊕ Fin m ≃ Fin n` be increasing on each
summand, so that the images of `Sum.inl` form a `k`-element set `I` and the images of `Sum.inr`
form its complement.  Then the sign of the shuffle, viewed as a permutation of `Fin n`, is
`(-1)` raised to the sum of the elements of `I` plus the sum of the positions in the first
summand.

Mathlib records the same sign for the `k`-subset `I` as `Set.powersetCard.sign I`, and
`Set.powersetCard.sign_eq_permOfDisjoint_sign` identifies that with the shuffle sign below; the
present form is the one met by determinants reindexed along `finSumEquivOfFinset`. -/
theorem sign_shuffle {m : ℕ} (h : k + m = n) (e : Fin k ⊕ Fin m ≃ Fin n)
    (hl : StrictMono (e ∘ Sum.inl)) (hr : StrictMono (e ∘ Sum.inr)) :
    Equiv.Perm.sign ((finSumFinEquiv.trans (finCongr h)).symm.trans e) =
      (-1) ^ (∑ a, (e (.inl a) : ℕ) + ∑ a : Fin k, (a : ℕ)) := by
  first
  | have hl' (a b) : e (.inl a) < e (.inl b) ↔ a < b := hl.lt_iff_lt
    have hr' (a b) : e (.inr a) < e (.inr b) ↔ a < b := hr.lt_iff_lt
    have h₁ (a b : Fin k) : Fin.castAdd m a < Fin.castAdd m b ↔ a < b := Iff.rfl
    have h₂ (a : Fin k) (b : Fin m) : Fin.castAdd m a < Fin.natAdd k b := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega
    have h₃ {α : Type} [Preorder α] (a b : α) : ¬(a < b ∧ b < a) := fun h ↦ lt_asymm h.1 h.2
    -- The only inversions are pairs `(inl a, inr b)` with `e (inr b) < e (inl a)`.
    -- For each `a`, the number of such `b` is the position of `e (inl a)` minus `a`.
    have hcount (a : Fin k) : #{b | e (.inr b) < e (.inl a)} + a = (e (.inl a) : ℕ) := by
      rw [← Fin.card_Iio, ← Fin.card_Iio (e _), ← filter_gt_eq_Iio, ← filter_gt_eq_Iio]
      simp only [card_filter, ← e.sum_comp (fun x ↦ ite _ _ _), Fintype.sum_sum_type, hl']
      ring
    -- Mathlib's product formula for the sign, with the interval `Iio` written as a filter, so that
    -- the double product can be reindexed along `E`.
    have hsign (τ : Equiv.Perm (Fin n)) :
        Equiv.Perm.sign τ = ∏ y, ∏ x, if x < y ∧ τ y < τ x then (-1 : ℤˣ) else 1 := by
      rw [τ.sign_eq_prod_prod_Iio]
      refine prod_congr rfl fun y _ ↦ ?_
      rw [← filter_gt_eq_Iio, prod_filter]
      refine prod_congr rfl fun x _ ↦ ?_
      split_ifs <;> grind [EmbeddingLike.apply_eq_iff_eq]
    set E := finSumFinEquiv.trans (finCongr h)
    rw [hsign, ← E.prod_comp]
    simp_rw [← E.prod_comp (fun x ↦ ite _ _ _)]
    have hprod :
        (∏ x : Fin k ⊕ Fin m, ∏ i : Fin k ⊕ Fin m,
            if E i < E x ∧ (E.symm.trans e) (E x) < (E.symm.trans e) (E i) then (-1 : ℤˣ) else 1) =
          ∏ x : Fin m, ∏ y : Fin k,
            if e (Sum.inr x) < e (Sum.inl y) then (-1 : ℤˣ) else 1 := by
      simp [Fintype.prod_sum_type, E, hl', hr', h₁, h₂, (h₂ _ _).not_gt, h₃]
    rw [hprod, prod_comm, ← sum_congr rfl fun a _ ↦ hcount a, sum_add_distrib, add_assoc,
      ← two_mul, pow_add, pow_mul]
    simp [prod_ite, prod_pow_eq_pow_sum]

end

/-- Reindexing a signed sum over permutations by `τ ↦ c.permCongr τ * B` contributes the sign of
`B`. -/
theorem sum_sign_smul_permCongr_mul {a b : ℕ} {M : Type*} [AddCommGroup M]
    (c : Fin a ≃ Fin b) (B : Equiv.Perm (Fin b)) (f : Equiv.Perm (Fin b) → M) :
    ∑ τ : Equiv.Perm (Fin a), Equiv.Perm.sign τ • f (c.permCongr τ * B) =
      Equiv.Perm.sign B • ∑ σ : Equiv.Perm (Fin b), Equiv.Perm.sign σ • f σ := by
  first
  | rw [Finset.smul_sum]
    refine Fintype.sum_equiv (c.permCongr.trans (Equiv.mulRight B)) _ _ fun τ => ?_
    have hsign : Equiv.Perm.sign τ =
        Equiv.Perm.sign B * Equiv.Perm.sign (c.permCongr τ * B) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, mul_comm, mul_assoc, ← sq]
      simp [Int.units_sq]
    simp only [Equiv.trans_apply, Equiv.coe_mulRight, hsign, mul_smul]

open Equiv in
/-- Rotating three blocks of indices in a signed sum over permutations: a summand reading its three
arguments off the blocks of sizes `l`, `m` and `k` of `Fin (l + m + k)`, in the order last, first,
second, sums to `(-1) ^ (k * (l + m))` times the same summand reading them off the blocks of sizes
`k`, `l` and `m` of `Fin (k + l + m)` in order. This is the reindexing along the block swap moving
the last `k` indices to the front. -/
theorem sum_sign_smul_rotate_blocks {γ M : Type*} [AddCommGroup M] {k l m : ℕ}
    (g : (Fin k → γ) → (Fin l → γ) → (Fin m → γ) → M) (v : Fin (k + l + m) → γ) :
    ∑ τ : Perm (Fin (l + m + k)), Perm.sign τ •
        g (fun i => v (Fin.cast (show l + m + k = k + l + m by omega)
            (τ (Fin.natAdd (l + m) i))))
          (fun j => v (Fin.cast (show l + m + k = k + l + m by omega)
            (τ (Fin.castAdd k (Fin.castAdd m j)))))
          (fun r => v (Fin.cast (show l + m + k = k + l + m by omega)
            (τ (Fin.castAdd k (Fin.natAdd l r))))) =
      (-1 : ℤˣ) ^ (k * (l + m)) • ∑ σ : Perm (Fin (k + l + m)), Perm.sign σ •
        g (fun i => v (σ (Fin.castAdd m (Fin.castAdd l i))))
          (fun j => v (σ (Fin.castAdd m (Fin.natAdd k j))))
          (fun r => v (σ (Fin.natAdd (k + l) r))) := by
  first
    -- Reindex by `τ ↦ c τ c⁻¹ * B`, where `c` is the cast and `B` moves the last block of `k`
    -- indices to the front; `B` is the block swap of `Fin (k + (l + m))`, of sign
    -- `(-1) ^ (k * (l + m))`, conjugated by the associativity cast.
  | set c : Fin (l + m + k) ≃ Fin (k + l + m) := finCongr (show l + m + k = k + l + m by omega)
    set d : Fin (k + (l + m)) ≃ Fin (k + l + m) := finCongr (Nat.add_assoc k l m).symm
    set B : Perm (Fin (k + l + m)) :=
      d.permCongr (finAddFlip.trans (finCongr (Nat.add_comm (l + m) k)))
    have hB : Perm.sign B = (-1) ^ (k * (l + m)) := by
      rw [Perm.sign_permCongr, sign_finAddFlip_trans_finCongr]
    have h₁ (i : Fin k) : B (Fin.castAdd m (Fin.castAdd l i)) = c (Fin.natAdd (l + m) i) := by
      have : d.symm (Fin.castAdd m (Fin.castAdd l i)) = Fin.castAdd (l + m) i := Fin.ext rfl
      simp only [B, Equiv.permCongr_apply, this, Equiv.trans_apply, finAddFlip_apply_castAdd]
      exact Fin.ext rfl
    have h₂ (j : Fin l) : B (Fin.castAdd m (Fin.natAdd k j)) =
        c (Fin.castAdd k (Fin.castAdd m j)) := by
      have : d.symm (Fin.castAdd m (Fin.natAdd k j)) = Fin.natAdd k (Fin.castAdd m j) := Fin.ext rfl
      simp only [B, Equiv.permCongr_apply, this, Equiv.trans_apply, finAddFlip_apply_natAdd]
      exact Fin.ext rfl
    have h₃ (r : Fin m) : B (Fin.natAdd (k + l) r) = c (Fin.castAdd k (Fin.natAdd l r)) := by
      have : d.symm (Fin.natAdd (k + l) r) = Fin.natAdd k (Fin.natAdd l r) :=
        Fin.ext (Nat.add_assoc k l r)
      simp only [B, Equiv.permCongr_apply, this, Equiv.trans_apply, finAddFlip_apply_natAdd]
      exact Fin.ext rfl
    let f : Perm (Fin (k + l + m)) → M := fun σ =>
      g (fun i => v (σ (Fin.castAdd m (Fin.castAdd l i))))
        (fun j => v (σ (Fin.castAdd m (Fin.natAdd k j))))
        (fun r => v (σ (Fin.natAdd (k + l) r)))
    calc
      _ = ∑ τ : Perm (Fin (l + m + k)), Perm.sign τ • f (c.permCongr τ * B) := by
        apply Finset.sum_congr rfl
        intro τ _
        simp only [f, Perm.mul_apply, h₁, h₂, h₃, Equiv.permCongr_apply,
          Equiv.symm_apply_apply]
        simp only [c, finCongr_apply]
      _ = _ := (sum_sign_smul_permCongr_mul c B f).trans (by rw [hB])

end TauCeti
end -- closes the original EOF section from source line 40
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/GroupTheory/Perm/Inversion.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/Basic.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Principal subresultant coefficients

This file defines the fixed-bound principal subresultant coefficient of two polynomials.  For
`j ≤ min m n`, its matrix is obtained from the Sylvester matrix by deleting the first and last `j`
rows and the last `j` columns from each polynomial block.  Thus the coefficient at index zero is the
resultant, while the terminal coefficient is a power of the coefficient at the smaller bound.

Keeping the bounds explicit is essential for specialization: mapping coefficients commutes with
the construction even when the degrees of the mapped polynomials drop.  These determinants are
the scalar data used by subresultant gcd criteria and projection operators.

## Main results

* `TauCeti.coefficientRow_dotProduct`: a row of shifted polynomial coefficients reads any
  coefficient of `A * q + B * p` from the coefficient vector of `(A, B)`.
* `Polynomial.subresultantMatrix_mulVec`: the matrix acts on a pair of coefficient vectors as
  `(A, B) ↦ A * q + B * p`, its row `i` reading the coefficient of degree `i + j`.
* `Polynomial.psc_zero`: the zeroth principal subresultant coefficient is the resultant.
* `Polynomial.psc_map_map`: fixed-bound principal subresultant coefficients commute with coefficient
  maps.
* `Polynomial.psc_map_of_natDegree_eq`: at the actual degrees, they commute with coefficient maps
  that preserve both degrees.
* `Polynomial.psc_comm`: swapping the polynomials multiplies by `(-1) ^ ((m - j) * (n - j))`.
* `Polynomial.psc_left_bound`, `Polynomial.psc_right_bound`: at a formal degree bound, the
  determinant is a power of the coefficient at that bound.
* `Polynomial.psc_min`: the terminal determinant is a power of the coefficient at the smaller
  degree bound.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Chapter 4.
* Q. Vermande, *Cylindrical Algebraic Decomposition in Coq/Rocq*, §3.
-/

public section

namespace TauCeti

open Polynomial

variable {R S : Type*}

/-- The square coefficient matrix whose determinant is the principal subresultant coefficient at
index `j` and formal degree bounds `m` and `n`.

Row `i` reads the coefficient of degree `i + j`. The first `m - j` columns read
`q, X*q, ..., X^(m-j-1)*q` and the last `n - j` columns read `p, X*p, ..., X^(n-j-1)*p`, with
`q` and `p` truncated to their formal bounds `n` and `m`; when `q.natDegree ≤ n` and
`p.natDegree ≤ m` the entries are exactly those coefficients
(`Polynomial.subresultantMatrix_apply_eq_coeff`). For `j ≤ min m n`, the case subresultant
applications use, the rows read the degrees `j, ..., m+n-j-1`. -/
def _root_.Polynomial.subresultantMatrix [Semiring R] (p q : R[X]) (m n j : ℕ) :
    Matrix (Fin ((m - j) + (n - j))) (Fin ((m - j) + (n - j))) R :=
  Matrix.of fun i k =>
    k.addCases
      (fun k => if (k : ℕ) ≤ i.val + j ∧ i.val + j ≤ k.val + n then
        q.coeff (i.val + j - k.val) else 0)
      (fun k => if (k : ℕ) ≤ i.val + j ∧ i.val + j ≤ k.val + m then
        p.coeff (i.val + j - k.val) else 0)

/-- An entry of a principal subresultant matrix in the first, `q`-column block. -/
@[simp]
theorem _root_.Polynomial.subresultantMatrix_castAdd [Semiring R]
    (p q : R[X]) (m n j : ℕ)
    (i : Fin ((m - j) + (n - j))) (k : Fin (m - j)) :
    subresultantMatrix p q m n j i (Fin.castAdd (n - j) k) =
      if (k : ℕ) ≤ i.val + j ∧ i.val + j ≤ k.val + n then
        q.coeff (i.val + j - k.val) else 0 := by
  first
  | simp [subresultantMatrix]

/-- An entry of a principal subresultant matrix in the second, `p`-column block. -/
@[simp]
theorem _root_.Polynomial.subresultantMatrix_natAdd [Semiring R]
    (p q : R[X]) (m n j : ℕ)
    (i : Fin ((m - j) + (n - j))) (k : Fin (n - j)) :
    subresultantMatrix p q m n j i (Fin.natAdd (m - j) k) =
      if (k : ℕ) ≤ i.val + j ∧ i.val + j ≤ k.val + m then
        p.coeff (i.val + j - k.val) else 0 := by
  first
  | simp [subresultantMatrix]

/-- When the formal bounds dominate the degrees, subresultant entries are simply
coefficients of the shifted input polynomials. -/
theorem _root_.Polynomial.subresultantMatrix_apply_eq_coeff [Semiring R]
    {p q : R[X]} {m n : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (j : ℕ)
    (i k : Fin ((m - j) + (n - j))) :
    subresultantMatrix p q m n j i k =
      k.addCases (fun k => (X ^ k.val * q).coeff (i.val + j))
        (fun k => (X ^ k.val * p).coeff (i.val + j)) := by
  first
  | induction k using Fin.addCases <;>
      simp [subresultantMatrix, coeff_X_pow_mul_of_natDegree_le hm,
        coeff_X_pow_mul_of_natDegree_le hn]

/-- At index zero, the principal subresultant matrix is Mathlib's Sylvester matrix. -/
@[simp]
theorem _root_.Polynomial.subresultantMatrix_zero [Semiring R]
    (p q : R[X]) (m n : ℕ) :
    subresultantMatrix p q m n 0 = p.sylvester q m n := by
  first
  | ext i k
    induction k using Fin.addCases <;> simp [subresultantMatrix, Polynomial.sylvester]

/-- Mapping coefficients maps every entry of the fixed-bound principal subresultant matrix. -/
@[simp]
theorem _root_.Polynomial.subresultantMatrix_map_map [Semiring R] [Semiring S] (f : R →+* S)
    (p q : R[X]) (m n j : ℕ) :
    subresultantMatrix (p.map f) (q.map f) m n j =
      f.mapMatrix (subresultantMatrix p q m n j) := by
  first
  | ext i k
    induction k using Fin.addCases <;> simp [subresultantMatrix, apply_ite f]

/-- Swapping the polynomials and their bounds swaps the two column blocks of the principal
subresultant matrix. -/
theorem _root_.Polynomial.subresultantMatrix_comm [Semiring R] (p q : R[X]) (m n j : ℕ) :
    subresultantMatrix p q m n j =
      (subresultantMatrix q p n m j).reindex (finCongr (add_comm (n - j) (m - j))) finAddFlip := by
  first
  | ext i k
    induction k using Fin.addCases <;> simp [subresultantMatrix, finAddFlip]

/-- A row of coefficients of shifted `q` and `p` reads the coefficient of degree `d` of
`A * q + B * p`, where the two blocks of `v` are the coefficients of `A` and `B`.
The row lengths are arbitrary, and the formal bounds dominate the actual input degrees. -/
theorem coefficientRow_dotProduct [CommSemiring R] [DecidableEq R]
    {p q : R[X]} {m n : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (a b d : ℕ) (v : Fin (a + b) → R) :
    (Fin.addCases
      (fun l : Fin a => if (l : ℕ) ≤ d ∧ d ≤ l.val + n then q.coeff (d - l.val) else 0)
      (fun l : Fin b => if (l : ℕ) ≤ d ∧ d ≤ l.val + m then p.coeff (d - l.val) else 0))
      ⬝ᵥ v =
      (ofFn a (fun l => v (Fin.castAdd b l)) * q +
        ofFn b (fun l => v (Fin.natAdd a l)) * p).coeff d := by
  first
  | simp_rw [← coeff_X_pow_mul_of_natDegree_le hn, ← coeff_X_pow_mul_of_natDegree_le hm]
    simp only [dotProduct, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      ofFn_eq_sum_monomial, Finset.sum_mul, coeff_add, finsetSum_coeff]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_ <;>
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, mul_comm]

/-- The principal subresultant matrix acts on a vector as the linear map `(A, B) ↦ A * q + B * p`,
where `A` and `B` are the polynomials whose coefficients are the first `m - j` and the last `n - j`
entries of the vector: entry `i` of the result is the coefficient of degree `i + j`.  The formal
bounds must dominate the actual degrees. -/
theorem _root_.Polynomial.subresultantMatrix_mulVec [CommSemiring R] [DecidableEq R]
    {p q : R[X]} {m n : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (j : ℕ)
    (v : Fin ((m - j) + (n - j)) → R) (i : Fin ((m - j) + (n - j))) :
    (subresultantMatrix p q m n j).mulVec v i =
      (ofFn (m - j) (fun k => v (Fin.castAdd (n - j) k)) * q +
        ofFn (n - j) (fun k => v (Fin.natAdd (m - j) k)) * p).coeff (i + j) :=
  coefficientRow_dotProduct hm hn (m - j) (n - j) (i.val + j) v

/-- The principal subresultant coefficient at index `j` and formal degree bounds `m` and `n`.

The bounds are part of the data: they are not recomputed after coefficient specialization. -/
def _root_.Polynomial.psc [CommRing R] (p q : R[X]) (m n j : ℕ) : R :=
  (subresultantMatrix p q m n j).det

/-- The principal subresultant coefficient is the determinant of the principal subresultant
matrix. -/
theorem _root_.Polynomial.psc_def [CommRing R] (p q : R[X]) (m n j : ℕ) :
    psc p q m n j = (subresultantMatrix p q m n j).det := by
  first
  | rw [psc]

/-- The zeroth principal subresultant coefficient is the fixed-bound resultant. -/
@[simp]
theorem _root_.Polynomial.psc_zero [CommRing R] (p q : R[X]) (m n : ℕ) :
    psc p q m n 0 = Polynomial.resultant p q m n := by
  first
  | simp [psc_def, Polynomial.resultant]

/-- Principal subresultant coefficients commute with coefficient maps at fixed bounds.  No
degree-preservation hypothesis is needed. -/
@[simp]
theorem _root_.Polynomial.psc_map_map [CommRing R] [CommRing S] (f : R →+* S)
    (p q : R[X]) (m n j : ℕ) :
    psc (p.map f) (q.map f) m n j = f (psc p q m n j) := by
  first
  | simp [psc_def, RingHom.map_det]

/-- At the actual degrees, principal subresultant coefficients commute with a coefficient map that
preserves both degrees, for instance one that does not kill the leading coefficients
(`Polynomial.natDegree_map_of_leadingCoeff_ne_zero`). When a degree drops, the specialized
coefficients at the smaller actual degrees are given instead by the degree-drop formulas
`Polynomial.map_psc_of_right_degree_drop` and `Polynomial.map_psc_of_left_degree_drop`. -/
theorem _root_.Polynomial.psc_map_of_natDegree_eq [CommRing R] [CommRing S] (f : R →+* S)
    {p q : R[X]} (hp : (p.map f).natDegree = p.natDegree) (hq : (q.map f).natDegree = q.natDegree)
    (j : ℕ) :
    psc (p.map f) (q.map f) (p.map f).natDegree (q.map f).natDegree j =
      f (psc p q p.natDegree q.natDegree j) := by
  first
  | rw [hp, hq, psc_map_map]

/-- Swapping the polynomials and their bounds changes the principal subresultant coefficient by
the sign `(-1) ^ ((m - j) * (n - j))`. -/
theorem _root_.Polynomial.psc_comm [CommRing R] (p q : R[X]) (m n j : ℕ) :
    psc p q m n j = (-1) ^ ((m - j) * (n - j)) * psc q p n m j := by
  first
  | rw [psc_def, psc_def, subresultantMatrix_comm, Matrix.det_reindex, finCongr_symm,
      sign_finAddFlip_trans_finCongr, mul_comm (n - j)]
    simp

/-- At the left formal degree bound, the principal coefficient is the corresponding power of the
left polynomial's coefficient.  This is the terminal coefficient when `m ≤ n`; when `n < m`,
both sides reduce to `1` because the index is beyond the subresultant range. -/
@[simp]
theorem _root_.Polynomial.psc_left_bound [CommRing R]
    (p q : R[X]) (m n : ℕ) :
    psc p q m n m = p.coeff m ^ (n - m) := by
  first
  | let M := subresultantMatrix p q m n m
    have htri : M.IsUpperTriangular := by
      intro i k hki
      induction k using Fin.addCases with
      | left k => exact Fin.elim0 (Fin.cast (by simp) k)
      | right k =>
          have hki' : (k : ℕ) < (i : ℕ) := by
            simpa only [id_eq, Fin.val_natAdd, Nat.sub_self, zero_add] using Fin.lt_def.mp hki
          simp only [M, subresultantMatrix, Matrix.of_apply, Fin.addCases_right]
          split_ifs with h
          · omega
          · rfl
    have hdiag (i : Fin ((m - m) + (n - m))) : M i i = p.coeff m := by
      induction i using Fin.addCases with
      | left i => exact Fin.elim0 (Fin.cast (by simp) i)
      | right i => simp [M, subresultantMatrix]
    rw [psc_def, Matrix.det_of_isUpperTriangular htri]
    simp_rw [hdiag]
    simp

/-- At the right formal degree bound, the principal coefficient is the corresponding power of the
right polynomial's coefficient.  This is the terminal coefficient when `n ≤ m`; when `m < n`,
both sides reduce to `1` because the index is beyond the subresultant range. -/
@[simp]
theorem _root_.Polynomial.psc_right_bound [CommRing R]
    (p q : R[X]) (m n : ℕ) :
    psc p q m n n = q.coeff n ^ (m - n) := by
  first
  | rw [psc_comm, psc_left_bound]
    simp

/-- The principal coefficient at the terminal subresultant index is a power of the coefficient
at the smaller formal degree bound. -/
@[simp]
theorem _root_.Polynomial.psc_min [CommRing R] (p q : R[X]) (m n : ℕ) :
    psc p q m n (min m n) =
      if m ≤ n then p.coeff m ^ (n - m) else q.coeff n ^ (m - n) := by
  first
  | by_cases hmn : m ≤ n
    · simp [hmn]
    · have hnm : n ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge hmn)
      simp [hmn, hnm]

end TauCeti
end -- closes the original EOF section from source line 50
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/Basic.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Degree/Operations.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Degrees of polynomial sums and products

Mathlib's `Polynomial.degree_mul_le` bounds the degree of a product by the sum of the degrees.
This file records the strict form with one factor of degree below a natural number `a` and the
other of `natDegree` at most `n`: the product has degree below `a + n`.  Stating the bound with
`degree` on the strict side lets the zero polynomial through on either side, which is what a
coefficient window of prescribed length needs when it is read off polynomials that may vanish.

`TauCeti.degree_mul_add_mul_lt_of_degree_lt_of_natDegree_le` combines two such product bounds
into the coefficient window used for polynomial relations with formal degree bounds `m` and `n`.
`Polynomial.natDegree_multiset_prod_X_sub_C_le` bounds the degree of a product of `card s` monic
linear factors by `card s` over any commutative ring, without the nontriviality that Mathlib's
`Polynomial.natDegree_multiset_prod_X_sub_C_eq_card` needs.
`Polynomial.natDegree_X_pow_add_C_mul_X_add_C` reads off the degree of the trinomial
`X ^ n + C a * X + C b` for `2 ≤ n`, and `Polynomial.natDegree_comp_C_mul_X_add_C` shows
that an affine substitution `X ↦ a X + b` with `a ≠ 0` keeps the degree.
`Polynomial.sub_C_ne_zero` records that a nonconstant polynomial differs from every constant
polynomial, and `Polynomial.natDegree_one_sub_C_mul_le` bounds the degree of `1 - C a * p` by that
of `p`; in particular `Polynomial.natDegree_one_sub_C_mul_X_le` shows that `1 - t X` has degree at
most one.
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [Semiring R]

/-- The product of a polynomial of degree below `a` with one of degree at most `n` has degree
below `a + n`; the zero polynomial is allowed on either side. -/
theorem _root_.Polynomial.degree_mul_lt_of_degree_lt_of_natDegree_le {A q : R[X]} {a n : ℕ}
    (hA : A.degree < a) (hq : q.natDegree ≤ n) :
    (A * q).degree < ((a + n : ℕ) : WithBot ℕ) := by
  first
  | rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · calc (A * q).degree ≤ A.degree + q.degree := degree_mul_le A q
        _ < (a : WithBot ℕ) + n :=
          WithBot.add_lt_add_of_lt_of_le (degree_ne_bot.mpr hq0) hA (degree_le_of_natDegree_le hq)
        _ = ((a + n : ℕ) : WithBot ℕ) := by push_cast; rfl

/-- A relation with multipliers of degrees below `m - j` and `n - j` has degree below
`(m - j) + (n - j) + j`, provided the input degrees are bounded by `m` and `n` and `j` lies
below both bounds. Either input or multiplier may be zero. -/
theorem degree_mul_add_mul_lt_of_degree_lt_of_natDegree_le {p q A B : R[X]} {m n j : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (hjm : j ≤ m) (hjn : j ≤ n)
    (hA : A.degree < (m - j : ℕ)) (hB : B.degree < (n - j : ℕ)) :
    (A * q + B * p).degree < (((m - j) + (n - j) + j : ℕ) : WithBot ℕ) := by
  first
  | apply (degree_add_le _ _).trans_lt
    apply max_lt
    · exact (degree_mul_lt_of_degree_lt_of_natDegree_le hA hn).trans_le
        (WithBot.coe_le_coe.mpr (by omega : m - j + n ≤ (m - j) + (n - j) + j))
    · exact (degree_mul_lt_of_degree_lt_of_natDegree_le hB hm).trans_le
        (WithBot.coe_le_coe.mpr (by omega : n - j + m ≤ (m - j) + (n - j) + j))

/-- A product of `card s` monic linear factors has degree at most `card s`; unlike
`natDegree_multiset_prod_X_sub_C_eq_card`, this needs no nontriviality. -/
theorem _root_.Polynomial.natDegree_multiset_prod_X_sub_C_le {S : Type*} [CommRing S]
    (s : Multiset S) : (s.map fun a ↦ X - C a).prod.natDegree ≤ Multiset.card s := by
  first
  | induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
      exact natDegree_mul_le.trans (add_le_add (natDegree_X_sub_C_le a) ih)

/-- A nonconstant polynomial differs from every constant polynomial. -/
theorem _root_.Polynomial.sub_C_ne_zero {S : Type*} [Ring S] {p : S[X]} (hp : 0 < p.natDegree)
    (a : S) : p - C a ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rwa [natDegree_sub_C])

/-- Subtracting a constant multiple of `p` from one gives degree at most that of `p`. -/
theorem _root_.Polynomial.natDegree_one_sub_C_mul_le {S : Type*} [Ring S] (a : S) (p : S[X]) :
    (1 - C a * p).natDegree ≤ p.natDegree :=
  (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_C_mul_le _ _))

/-- The linear polynomial `1 - t X` has degree at most one. -/
theorem _root_.Polynomial.natDegree_one_sub_C_mul_X_le {S : Type*} [Ring S] (t : S) :
    (1 - C t * X).natDegree ≤ 1 :=
  (natDegree_one_sub_C_mul_le t X).trans natDegree_X_le

/-- For `2 ≤ n`, the trinomial `X ^ n + C a * X + C b` has degree `n`. -/
theorem _root_.Polynomial.natDegree_X_pow_add_C_mul_X_add_C [Nontrivial R] (a b : R) {n : ℕ}
    (hn : 2 ≤ n) : (X ^ n + C a * X + C b).natDegree = n := by
  first
  | rw [add_assoc, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]
    exact degree_linear_le.trans_lt (by exact_mod_cast (by omega : 1 < n))

/-- An affine substitution `X ↦ a X + b` with `a ≠ 0` keeps the degree. -/
@[simp]
theorem _root_.Polynomial.natDegree_comp_C_mul_X_add_C [NoZeroDivisors R] {a : R} (ha : a ≠ 0)
    (b : R) (p : R[X]) : (p.comp (C a * X + C b)).natDegree = p.natDegree := by
  first
  | rw [natDegree_comp, natDegree_linear ha, mul_one]

end TauCeti
end -- closes the original EOF section from source line 36
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Degree/Operations.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/FieldDivision.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Linear relations between polynomials over a field

A relation `A * q + B * p = 0` between polynomials over a field says that `A * q` is divisible by
`p`; dividing by the gcd of `p` and `q` leaves coprime quotients, so in fact `p / gcd p q` divides
`A`.  So a nonzero `A` in such a relation has degree at least `deg p - deg (gcd p q)`: this is the
degree bound behind the nonvanishing of the principal subresultant coefficient at the degree of
the gcd.
-/

public section

namespace TauCeti

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- In a relation `A * q + B * p = 0` with `p ≠ 0`, if `A` has degree below
`deg p - deg (gcd p q)`, then `A = 0`: dividing by the gcd leaves coprime quotients, so
`p / gcd p q` divides `A`. -/
theorem _root_.Polynomial.eq_zero_of_mul_add_mul_eq_zero_of_degree_lt {p q A B : K[X]}
    (hp : p ≠ 0) (hAB : A * q + B * p = 0)
    (hA : A.degree < ((p.natDegree - (EuclideanDomain.gcd p q).natDegree : ℕ) : WithBot ℕ)) :
    A = 0 := by
  first
  | set g := EuclideanDomain.gcd p q
    have hg0 : g ≠ 0 := fun h => hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
    have hp' : g * (p / g) = p :=
      EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_left p q)
    have hq' : g * (q / g) = q :=
      EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_right p q)
    -- Mathlib states the coprimality of the gcd quotients for `GCDMonoid.gcd`; the `GCDMonoid`
    -- structure `EuclideanDomain.gcdMonoid` has `GCDMonoid.gcd = EuclideanDomain.gcd` by definition.
    have hcop : IsCoprime (p / g) (q / g) :=
      letI := EuclideanDomain.gcdMonoid K[X]
      isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg0
    have hrel : A * (q / g) + B * (p / g) = 0 := by
      refine mul_left_cancel₀ hg0 ?_
      calc g * (A * (q / g) + B * (p / g)) = A * (g * (q / g)) + B * (g * (p / g)) := by ring
        _ = A * q + B * p := by rw [hp', hq']
        _ = g * 0 := by rw [hAB, mul_zero]
    have hpA : p / g ∣ A := hcop.dvd_of_dvd_mul_right ⟨-B, by linear_combination hrel⟩
    have hp'0 : p / g ≠ 0 := by
      intro h
      rw [h, mul_zero] at hp'
      exact hp hp'.symm
    refine eq_zero_of_dvd_of_degree_lt hpA (hA.trans_le ?_)
    rw [degree_eq_natDegree hp'0]
    have := natDegree_mul hg0 hp'0
    rw [hp'] at this
    exact WithBot.coe_le_coe.mpr (by omega : p.natDegree - g.natDegree ≤ (p / g).natDegree)

end TauCeti
end -- closes the original EOF section from source line 21
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/FieldDivision.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/OfFn.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


-- Proof-only: supply `Polynomial.X_sub_C_pow_dvd_iff` and `Polynomial.X_pow_dvd_iff`.

/-!
# Recovering a polynomial of bounded degree from its coefficient vector

`Polynomial.ofFn n` and `Polynomial.toFn n` pass between vectors of length `n` and polynomials.
Mathlib records that a polynomial of `natDegree` below `n` is recovered from its first `n`
coefficients; this file states the same recovery in terms of `degree`, so that it also applies
to the zero polynomial. This file also records evaluation of the coefficient vector and
reconstruction of a coordinate vector as a power of `X`, and characterizes divisibility of
`ofFn n f` by `(X - t) ^ r` through the Taylor coefficients of order `< r` at `t`.
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [Semiring R] [DecidableEq R]

omit [DecidableEq R] in
/-- Evaluating the coefficient vector reads the corresponding polynomial coefficient. -/
@[simp]
theorem _root_.Polynomial.toFn_apply (n : ℕ) (p : R[X]) (i : Fin n) :
    toFn n p i = p.coeff i := (rfl)

-- Mathlib's `ofFn` takes `[DecidableEq R]`, so this instance occurs in the statement.
/-- The coordinate vector with value one at `l` reconstructs the monomial `X ^ l.val`. -/
@[simp]
theorem _root_.Polynomial.ofFn_single {n : ℕ} (l : Fin n) :
    ofFn n (fun i => if i = l then (1 : R) else 0) = X ^ l.val := by
  first
  | simp [ofFn_eq_sum_monomial, apply_ite (monomial _), monomial_one_right_eq_X_pow]

/-- A polynomial of degree below `n` is recovered from its vector of first `n` coefficients.
This is the `degree` form of `Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt`, which also covers
the zero polynomial. -/
theorem _root_.Polynomial.ofFn_comp_toFn_eq_id_of_degree_lt {n : ℕ} {p : R[X]} (h : p.degree < n) :
    ofFn n (toFn n p) = p := by
  first
  | rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt hp).mpr h)

/-- `(X - t) ^ r` divides the polynomial with coefficient vector `f` if and only if its Taylor
coefficients of order `< r` at `t` vanish. -/
theorem _root_.Polynomial.X_sub_C_pow_dvd_ofFn_iff {R : Type*} [CommRing R] [DecidableEq R]
    (t : R) (r : ℕ) {n : ℕ} (f : Fin n → R) :
    (X - C t) ^ r ∣ ofFn n f ↔
      ∀ k < r, ∑ i : Fin n, f i * (t ^ ((i : ℕ) - k) * ((i : ℕ).choose k : R)) = 0 := by
  first
  | rw [ofFn_eq_sum_monomial, X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
    refine forall₂_congr fun k _ ↦ ?_
    simp [← C_mul_X_pow_eq_monomial, finsetSum_coeff, coeff_X_add_C_pow]

end TauCeti
end -- closes the original EOF section from source line 25
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/OfFn.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/GCD.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The subresultant gcd criterion

Over a field, the principal subresultant coefficients of two polynomials locate the degree of
their greatest common divisor: taken at the actual degree of the nonzero left polynomial and at
any bound dominating the degree of the right one, they vanish at every index below the degree
of the gcd and are nonzero at that degree.  Hence, at the actual degrees of any two polynomials,
the degree of the gcd is the least index with a nonzero principal subresultant coefficient.

Both halves read the principal subresultant matrix as the linear map `(A, B) ↦ A * q + B * p` on
polynomials of bounded degree, through `Polynomial.subresultantMatrix_mulVec`.  A common factor
of degree `d > j` supplies the kernel vector `(p / g, -(q / g))` at index `j`; at index `d`, a
kernel vector is a relation `A * q + B * p = 0` whose degrees are too small for a nonzero
solution, by the Bézout identity for the gcd.

## Main results

* `Polynomial.psc_eq_zero_of_mul_add_mul_eq_zero`: a nontrivial relation `A * q + B * p = 0` with
  `A` and `B` of degrees below `m - j` and `n - j` forces the principal coefficient at `j` to
  vanish.
* `Polynomial.psc_eq_zero_of_lt_natDegree_gcd`: the principal coefficients vanish below the
  degree of the gcd.
* `Polynomial.psc_natDegree_gcd_ne_zero`: the principal coefficient at the degree of the gcd is
  nonzero.
* `Polynomial.natDegree_gcd_eq_iff_psc`: the degree of the gcd is the least index with a nonzero
  principal subresultant coefficient.
* `Polynomial.natDegree_gcd_eq_of_psc_eq_zero_iff`: two pairs of polynomials whose principal
  subresultant coefficients vanish at the same indices have gcds of the same degree.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Chapter 4, Proposition 4.25 and Corollary 4.26.
* Q. Vermande, *Cylindrical Algebraic Decomposition in Coq/Rocq*, §3.
-/

public section

namespace TauCeti

open Polynomial

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A nontrivial relation `A * q + B * p = 0`, with `A` and `B` of degrees below `m - j` and
`n - j`, is a kernel vector of the principal subresultant matrix at index `j`, so the principal
subresultant coefficient vanishes there. -/
theorem _root_.Polynomial.psc_eq_zero_of_mul_add_mul_eq_zero {p q A B : R[X]} {m n j : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hA : A.degree < (m - j : ℕ)) (hB : B.degree < (n - j : ℕ))
    (hAB : A * q + B * p = 0) (hne : A ≠ 0 ∨ B ≠ 0) :
    psc p q m n j = 0 := by
  first
  | classical
    rw [psc_def, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨Fin.append (toFn (m - j) A) (toFn (n - j) B), fun h0 => ?_, ?_⟩
    · have hA0 : toFn (m - j) A = 0 := funext fun k => by
        simpa using congrFun h0 (Fin.castAdd (n - j) k)
      have hB0 : toFn (n - j) B = 0 := funext fun k => by
        simpa using congrFun h0 (Fin.natAdd (m - j) k)
      rcases hne with hne | hne
      · exact hne (by rw [← ofFn_comp_toFn_eq_id_of_degree_lt hA, hA0, map_zero])
      · exact hne (by rw [← ofFn_comp_toFn_eq_id_of_degree_lt hB, hB0, map_zero])
    · funext i
      rw [subresultantMatrix_mulVec hm hn]
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
      rw [ofFn_comp_toFn_eq_id_of_degree_lt hA, ofFn_comp_toFn_eq_id_of_degree_lt hB, hAB, coeff_zero]

end Domain

section Field

variable {K : Type*} [Field K] [DecidableEq K]

/-- Below the degree of the gcd, the principal subresultant coefficients vanish, at any formal
degree bounds dominating the actual degrees. -/
theorem _root_.Polynomial.psc_eq_zero_of_lt_natDegree_gcd {p q : K[X]}
    {m n j : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hj : j < (EuclideanDomain.gcd p q).natDegree) : psc p q m n j = 0 := by
  first
  | set g := EuclideanDomain.gcd p q
    have hg0 : g ≠ 0 := by
      rintro h
      rw [h, natDegree_zero] at hj
      exact absurd hj (Nat.not_lt_zero j)
    have hpg : g * (p / g) = p :=
      EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_left p q)
    have hqg : g * (q / g) = q :=
      EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_right p q)
    -- The degree of a quotient by `g` drops by `g.natDegree`, so both quotients fit the bounds.
    have hdeg : ∀ {r : K[X]} {k : ℕ}, r.natDegree ≤ k → g * (r / g) = r →
        (r / g).degree < (k - j : ℕ) := by
      intro r k hk hrg
      rcases eq_or_ne r 0 with rfl | hr
      · rw [EuclideanDomain.zero_div, degree_zero]
        exact WithBot.bot_lt_coe _
      · have hrg0 : r / g ≠ 0 := by
          rintro h
          rw [h, mul_zero] at hrg
          exact hr hrg.symm
        have := natDegree_mul hg0 hrg0
        rw [hrg] at this
        exact (natDegree_lt_iff_degree_lt hrg0).mp (by omega)
    refine psc_eq_zero_of_mul_add_mul_eq_zero (A := p / g) (B := -(q / g)) hm hn (hdeg hm hpg)
      (by rw [degree_neg]; exact hdeg hn hqg) ?_ ?_
    · rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero]
      calc p / g * q = p / g * (g * (q / g)) := by rw [hqg]
        _ = q / g * (g * (p / g)) := by ring
        _ = q / g * p := by rw [hpg]
    · rcases eq_or_ne p 0 with rfl | hp
      · have hq : q ≠ 0 := fun h => hg0 (EuclideanDomain.gcd_eq_zero_iff.mpr ⟨rfl, h⟩)
        refine Or.inr (neg_ne_zero.mpr fun h => hq ?_)
        rw [h, mul_zero] at hqg
        exact hqg.symm
      · refine Or.inl fun h => hp ?_
        rw [h, mul_zero] at hpg
        exact hpg.symm

/-- At the degree of the gcd, the principal subresultant coefficient is nonzero, provided the left
bound is the actual degree of the nonzero left polynomial and the right bound dominates the degree
of the right polynomial. -/
theorem _root_.Polynomial.psc_natDegree_gcd_ne_zero {p q : K[X]} {m n : ℕ}
    (hp : p ≠ 0) (hm : p.natDegree = m) (hn : q.natDegree ≤ n) :
    psc p q m n (EuclideanDomain.gcd p q).natDegree ≠ 0 := by
  first
  | set g := EuclideanDomain.gcd p q with hg
    clear_value g
    set d := g.natDegree with hd
    clear_value d
    have hgp : g ∣ p := hg ▸ EuclideanDomain.gcd_dvd_left p q
    have hgq : g ∣ q := hg ▸ EuclideanDomain.gcd_dvd_right p q
    have hg0 : g ≠ 0 := fun h => hp (EuclideanDomain.gcd_eq_zero_iff.mp (hg ▸ h)).1
    have hdm : d ≤ m := hd ▸ hm ▸ natDegree_le_of_dvd hgp hp
    rw [psc_def, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv, hMv⟩
    -- The kernel vector encodes a relation `A * q + B * p` with no coefficients in degrees
    -- `d, …, m + n - d - 1` and degree below `m + n - d`, hence of degree below `d = deg g`.
    have hwin (i : Fin ((m - d) + (n - d))) :
        (ofFn (m - d) (fun k => v (Fin.castAdd (n - d) k)) * q +
          ofFn (n - d) (fun k => v (Fin.natAdd (m - d) k)) * p).coeff (i + d) = 0 := by
      rw [← subresultantMatrix_mulVec hm.le hn, hMv, Pi.zero_apply]
    generalize hA : ofFn (m - d) (fun k => v (Fin.castAdd (n - d) k)) = A at hwin
    generalize hB : ofFn (n - d) (fun k => v (Fin.natAdd (m - d) k)) = B at hwin
    have hAdeg : A.degree < (m - d : ℕ) := hA ▸ ofFn_degree_lt _
    have hBdeg : B.degree < (n - d : ℕ) := hB ▸ ofFn_degree_lt _
    have hsumdeg : (A * q + B * p).degree < ((m - d) + (n - d) + d : ℕ) := by
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [mul_zero, zero_add]
        exact (degree_mul_lt_of_degree_lt_of_natDegree_le hBdeg hm.le).trans_le
          (WithBot.coe_le_coe.mpr (by omega : n - d + m ≤ m - d + (n - d) + d))
      · exact degree_mul_add_mul_lt_of_degree_lt_of_natDegree_le hm.le hn hdm
          (hd ▸ (natDegree_le_of_dvd hgq hq0).trans hn) hAdeg hBdeg
    have hdeg : (A * q + B * p).degree < d := by
      rw [degree_lt_iff_coeff_zero]
      intro e he
      by_cases hlt : e < (m - d) + (n - d) + d
      · have := hwin ⟨e - d, by omega⟩
        rwa [Nat.sub_add_cancel he] at this
      · apply coeff_eq_zero_of_degree_lt
        exact hsumdeg.trans_le (WithBot.coe_le_coe.mpr
          (by omega : (m - d) + (n - d) + d ≤ e))
    have hzero : A * q + B * p = 0 :=
      eq_zero_of_dvd_of_degree_lt (dvd_add (dvd_mul_of_dvd_right hgq _) (dvd_mul_of_dvd_right hgp _))
        (by rw [degree_eq_natDegree hg0, ← hd]; exact hdeg)
    -- Divide the relation by `g` and use Bézout to see that `A = 0`, then `B = 0`.
    have hA0 : A = 0 :=
      eq_zero_of_mul_add_mul_eq_zero_of_degree_lt hp hzero (by rw [hm, ← hg, ← hd]; exact hAdeg)
    have hB0 : B = 0 := by
      rw [hA0, zero_mul, zero_add] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hp
    -- Both coefficient blocks of `v` vanish.
    apply hv
    rw [hA0] at hA
    rw [hB0] at hB
    have h1 := injective_ofFn (m - d) (hA.trans (map_zero _).symm)
    have h2 := injective_ofFn (n - d) (hB.trans (map_zero _).symm)
    funext i
    induction i using Fin.addCases with
    | left k => exact congrFun h1 k
    | right k => exact congrFun h2 k

/-- The subresultant gcd criterion: at the actual degrees, the degree of the gcd of `p` and `q`
is the least index with nonzero principal subresultant coefficient.  When `p = 0`, the gcd is `q`
and the criterion reads off the empty terminal determinant at `q.natDegree`. -/
theorem _root_.Polynomial.natDegree_gcd_eq_iff_psc (p q : K[X]) (j : ℕ) :
    (EuclideanDomain.gcd p q).natDegree = j ↔
      psc p q p.natDegree q.natDegree j ≠ 0 ∧
        ∀ i < j, psc p q p.natDegree q.natDegree i = 0 := by
  first
  | have hne : psc p q p.natDegree q.natDegree (EuclideanDomain.gcd p q).natDegree ≠ 0 := by
      rcases eq_or_ne p 0 with rfl | hp
      · rw [EuclideanDomain.gcd_zero_left, natDegree_zero, psc_right_bound, Nat.zero_sub, pow_zero]
        exact one_ne_zero
      · exact psc_natDegree_gcd_ne_zero hp rfl le_rfl
    constructor
    · rintro rfl
      exact ⟨hne, fun i hi => psc_eq_zero_of_lt_natDegree_gcd le_rfl le_rfl hi⟩
    · rintro ⟨hj, hlt⟩
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with h | h
      · exact hne (hlt _ h)
      · exact hj (psc_eq_zero_of_lt_natDegree_gcd le_rfl le_rfl h)

/-- The degree of the gcd is determined by which principal subresultant coefficients vanish, at
the actual degrees and at indices up to the smaller degree. If the coefficients of a pair `p', q'`
of nonzero polynomials vanish exactly where those of `p, q` do, the two gcds have the same degree;
the two pairs may live over different fields. -/
theorem _root_.Polynomial.natDegree_gcd_eq_of_psc_eq_zero_iff {L : Type*} [Field L]
    [DecidableEq L] {p q : K[X]} {p' q' : L[X]} (hp' : p' ≠ 0) (hq' : q' ≠ 0)
    (h : ∀ j ≤ min p'.natDegree q'.natDegree,
      psc p q p.natDegree q.natDegree j = 0 ↔ psc p' q' p'.natDegree q'.natDegree j = 0) :
    (EuclideanDomain.gcd p q).natDegree = (EuclideanDomain.gcd p' q').natDegree := by
  first
  | set d := (EuclideanDomain.gcd p' q').natDegree
    have hd : d ≤ min p'.natDegree q'.natDegree :=
      le_min (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left p' q') hp')
        (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right p' q') hq')
    obtain ⟨hne, hlt⟩ := (natDegree_gcd_eq_iff_psc p' q' d).1 rfl
    exact (natDegree_gcd_eq_iff_psc p q d).2
      ⟨fun h0 => hne ((h d hd).1 h0), fun i hi => (h i (hi.le.trans hd)).2 (hlt i hi)⟩

end Field

end TauCeti
end -- closes the original EOF section from source line 51
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Subresultant/GCD.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Degree/Map.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Degrees of a polynomial under two coefficient maps

If two ring homomorphisms `φ` and `ψ` send exactly the same coefficients of a polynomial `p` to
zero, then `p.map φ` vanishes exactly when `p.map ψ` does, and the two have the same degree. This
is how the zero pattern of finitely many coefficients fixes the degrees of specialized
polynomials, for instance at two points of a base set on which a projection set used in
cylindrical algebraic decomposition is sign-invariant.
-/

public section

namespace Polynomial

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T] {φ : R →+* S} {ψ : R →+* T}
  {p : R[X]}

/-- If `φ` and `ψ` send the same coefficients of `p` to zero, then `p.map φ` and `p.map ψ` have
the same degree. Only the coefficients up to `p.natDegree` need to be checked. -/
theorem degree_map_eq_of_map_coeff_eq_zero_iff
    (h : ∀ i ≤ p.natDegree, φ (p.coeff i) = 0 ↔ ψ (p.coeff i) = 0) :
    (p.map φ).degree = (p.map ψ).degree := by
  first
  | have h' (i : ℕ) : φ (p.coeff i) = 0 ↔ ψ (p.coeff i) = 0 := by
      rcases le_or_gt i p.natDegree with hi | hi
      · exact h i hi
      · simp [coeff_eq_zero_of_natDegree_lt hi]
    have key (n : WithBot ℕ) : (p.map φ).degree ≤ n ↔ (p.map ψ).degree ≤ n := by
      simp only [degree_le_iff_coeff_zero, coeff_map, h']
    exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

/-- If `φ` and `ψ` send the same coefficients of `p` to zero, then `p.map φ` vanishes exactly
when `p.map ψ` does. Only the coefficients up to `p.natDegree` need to be checked. -/
theorem map_eq_zero_iff_of_map_coeff_eq_zero_iff
    (h : ∀ i ≤ p.natDegree, φ (p.coeff i) = 0 ↔ ψ (p.coeff i) = 0) :
    p.map φ = 0 ↔ p.map ψ = 0 := by
  first
  | rw [← degree_eq_bot, ← degree_eq_bot, degree_map_eq_of_map_coeff_eq_zero_iff h]

/-- If `φ` and `ψ` send the same coefficients of `p` to zero, then `p.map φ` and `p.map ψ` have
the same `natDegree`. Only the coefficients up to `p.natDegree` need to be checked. -/
theorem natDegree_map_eq_of_map_coeff_eq_zero_iff
    (h : ∀ i ≤ p.natDegree, φ (p.coeff i) = 0 ↔ ψ (p.coeff i) = 0) :
    (p.map φ).natDegree = (p.map ψ).natDegree :=
  natDegree_eq_of_degree_eq (degree_map_eq_of_map_coeff_eq_zero_iff h)

end Polynomial
end -- closes the original EOF section from source line 20
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Degree/Map.lean -/

/- BEGIN SOURCE: TauCeti/Algebra/Polynomial/Derivative.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Polynomial derivatives

This file records auxiliary results relating Mathlib's polynomial derivative APIs, computing
iterated derivatives after a linear change of variables, and controlling degrees of derivatives
under coefficient maps.
The roots of all nonzero iterated derivatives of a polynomial form a finite set.

The derivation `Polynomial.derivative'` has `Polynomial.derivative` as its underlying function,
and every scalar multiple of it is locally nilpotent.

For a polynomial `p` with coefficients in an `R`-algebra `S`, possibly noncommutative, evaluating
`p′` at the central element `algebraMap R S t` expands as a sum of the coefficients of `p`
weighted by scalars depending on `t`.

A coefficient map can lower the degree of a polynomial, and in positive characteristic it can
lower the degree of a derivative even when it preserves the degree of the polynomial itself.
Over an additively torsion-free target the second phenomenon cannot occur: preserving the degree
of `p` preserves the degree of `p.derivative`.

A self-reciprocal polynomial `p` of even degree bound `2 g`, one with `X ^ (2 g) p (1 / X) = p (X)`,
satisfies `p' (1) = g p (1)`: the coefficients in degrees `i` and `2 g - i` agree and their
weights `i - g` and `g - i` cancel. The characteristic polynomial of a symplectic matrix is the
basic example.

For `δ ≠ 0` over a semiring without zero divisors, the operator `q ↦ q' + δ q` and all of its
iterates preserve the degree of a polynomial and have trivial kernel.
-/

public section

namespace Polynomial

open Set

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The roots of the nonzero derivatives of `p`, of every order, form a finite set. -/
theorem finite_setOfPred_isRoot_iterate_derivative (p : R[X]) :
    {z | ∃ k, derivative^[k] p ≠ 0 ∧ (derivative^[k] p).IsRoot z}.Finite := by
  first
  | have hk : {k | derivative^[k] p ≠ 0}.Finite := (finite_Iic p.natDegree).subset
      fun k hk ↦ not_lt.1 fun h ↦ hk (iterate_derivative_eq_zero h)
    exact (hk.biUnion fun k hk ↦ finite_setOfPred_isRoot hk).subset
      fun z ⟨k, hk, hz⟩ ↦ mem_biUnion hk hz

end Polynomial

namespace TauCeti

open Polynomial

variable {R S : Type*}

/-- The derivation `derivative'` has the ordinary polynomial derivative as its underlying
function. -/
theorem _root_.Polynomial.coe_derivative' [CommSemiring R] :
    ⇑(derivative' : Derivation R R[X] R[X]) = derivative :=
  _root_.funext derivative'_apply

/-- The scaled derivative `r • d / dX` is locally nilpotent: some iterate of it kills each
polynomial. -/
theorem _root_.Polynomial.exists_iterate_smul_derivative'_apply_eq_zero [CommSemiring R] (r : R)
    (p : R[X]) : ∃ n, (r • derivative' : Derivation R R[X] R[X])^[n] p = 0 := by
  first
  | refine ⟨p.natDegree + 1, ?_⟩
    rw [← Derivation.coeFn_coe, ← Module.End.coe_pow, Derivation.coe_smul_linearMap, smul_pow,
      LinearMap.smul_apply, Module.End.pow_apply, Derivation.coeFn_coe, coe_derivative',
      iterate_derivative_eq_zero (Nat.lt_succ_self _), smul_zero]

/-- The `k`-th derivative of `p (a X + b)` is `a ^ k p⁽ᵏ⁾ (a X + b)`. -/
theorem _root_.Polynomial.iterate_derivative_comp_C_mul_X_add_C [CommSemiring R] (p : R[X])
    (a b : R) (k : ℕ) :
    derivative^[k] (p.comp (C a * X + C b)) =
      C (a ^ k) * (derivative^[k] p).comp (C a * X + C b) := by
  first
  | induction k with
    | zero => simp
    | succ k ih =>
      simp [Function.iterate_succ_apply', ih, derivative_comp, derivative_pow, pow_succ, C_mul]
      ring

/-- The `k`-th derivative of `p (a X)` is `a ^ k p⁽ᵏ⁾ (a X)`. -/
theorem _root_.Polynomial.iterate_derivative_comp_C_mul_X [CommSemiring R] (p : R[X]) (a : R)
    (k : ℕ) :
    derivative^[k] (p.comp (C a * X)) = C (a ^ k) * (derivative^[k] p).comp (C a * X) := by
  first
  | simpa using p.iterate_derivative_comp_C_mul_X_add_C a 0 k

/-- **Reciprocal-polynomial identity.** A polynomial `p` of degree at most `2 g` which is its own
reflection at `2 g`, that is `X ^ (2 g) p (1 / X) = p (X)`, satisfies `p' (1) = g p (1)`. -/
theorem _root_.Polynomial.derivative_eval_one_of_reflect_eq [CommRing R] {p : R[X]} {g : ℕ}
    (hp : p.natDegree ≤ 2 * g) (h : p.reflect (2 * g) = p) :
    p.derivative.eval 1 = g * p.eval 1 := by
  first
  | have hlt : p.natDegree < 2 * g + 1 := Nat.lt_succ_of_le hp
    rw [derivative_eval, sum_over_range' _ (fun _ ↦ by simp) _ hlt, eval_eq_sum_range' hlt,
      Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    -- The terms in degrees `i` and `2 g - i` cancel, and the term in degree `g` vanishes.
    refine Finset.sum_involution (fun i _ ↦ 2 * g - i) (fun i hi ↦ ?_) (fun i hi hne ↦ ?_)
      (fun i hi ↦ ?_) (fun i hi ↦ ?_) <;>
      have hi : i ≤ 2 * g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    · have hc : p.coeff (2 * g - i) = p.coeff i := by
        conv_rhs => rw [← h]
        rw [coeff_reflect, revAt_le hi]
      rw [hc, Nat.cast_sub hi]
      push_cast
      ring
    · intro heq
      obtain rfl : i = g := by omega
      simp [mul_comm] at hne
    · simp only [Finset.mem_range]
      omega
    · omega

section AlgebraMap

variable [CommSemiring R] [Semiring S] [Algebra R S]

/-- Evaluating the derivative of a polynomial at the image of a scalar `t`, with the same range of
coefficients as `Polynomial.eval_algebraMap_eq_sum_range`. -/
theorem _root_.Polynomial.derivative_eval_algebraMap_eq_sum_range (p : S[X]) (t : R) :
    p.derivative.eval (algebraMap R S t) =
      ∑ i ∈ Finset.range (p.natDegree + 1), ((i : R) * t ^ (i - 1)) • p.coeff i := by
  first
  | rw [derivative_eval, sum_over_range _ fun n ↦ by simp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Algebra.commutes]
    simp [mul_assoc]

end AlgebraMap

variable [Semiring R] [Semiring S] [HasUniqueDiv S]

/-- A coefficient map into an additively torsion-free semiring which preserves the degree of a
polynomial also preserves the degree of its derivative. -/
theorem _root_.Polynomial.natDegree_map_derivative_eq_of_natDegree_map_eq {f : R →+* S}
    {p : R[X]} (h : (p.map f).natDegree = p.natDegree) :
    (p.derivative.map f).natDegree = p.derivative.natDegree := by
  first
  | refine Nat.le_antisymm natDegree_map_le ?_
    rw [← derivative_map, natDegree_derivative (p.map f), h]
    exact natDegree_derivative_le p

section ShiftedDerivative

variable [NoZeroDivisors R] {δ : R} {q : R[X]}

/-- For `δ ≠ 0`, the coefficient of `X ^ deg q` in `q' + δ q` is `δ` times the leading coefficient
of `q`, so this polynomial is nonzero when `q` is. -/
private theorem coeff_natDegree_derivative_add_C_mul_ne_zero (hδ : δ ≠ 0) (hq : q ≠ 0) :
    (derivative q + C δ * q).coeff q.natDegree ≠ 0 := by
  first
  | rw [coeff_add, coeff_derivative, coeff_natDegree_succ_eq_zero, zero_mul, zero_add, coeff_C_mul]
    exact mul_ne_zero hδ (leadingCoeff_ne_zero.2 hq)

/-- For `δ ≠ 0`, the operator `q ↦ q' + δ q` (the derivative of `x ↦ q(x) e^(δ x)`, divided by
`e^(δ x)`) preserves the degree of a polynomial. -/
@[simp]
theorem _root_.Polynomial.natDegree_derivative_add_C_mul (hδ : δ ≠ 0) :
    (derivative q + C δ * q).natDegree = q.natDegree := by
  first
  | rcases eq_or_ne q 0 with rfl | hq
    · simp
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_
      (coeff_natDegree_derivative_add_C_mul_ne_zero hδ hq)
    exact natDegree_add_le_of_degree_le (natDegree_derivative_le q |>.trans (Nat.sub_le _ _))
      (natDegree_C_mul_le δ q)

/-- For `δ ≠ 0`, the operator `q ↦ q' + δ q` has trivial kernel. -/
@[simp]
theorem _root_.Polynomial.derivative_add_C_mul_eq_zero_iff (hδ : δ ≠ 0) :
    derivative q + C δ * q = 0 ↔ q = 0 := by
  first
  | refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    by_contra hq
    exact coeff_natDegree_derivative_add_C_mul_ne_zero hδ hq (by rw [h, coeff_zero])

/-- For `δ ≠ 0`, every iterate of the operator `q ↦ q' + δ q` preserves the degree of a
polynomial. -/
@[simp]
theorem _root_.Polynomial.natDegree_iterate_derivative_add_C_mul (hδ : δ ≠ 0) (n : ℕ) :
    ((fun r ↦ derivative r + C δ * r)^[n] q).natDegree = q.natDegree := by
  first
  | induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', natDegree_derivative_add_C_mul hδ, ih]

/-- For `δ ≠ 0`, every iterate of the operator `q ↦ q' + δ q` has trivial kernel. -/
@[simp]
theorem _root_.Polynomial.iterate_derivative_add_C_mul_eq_zero_iff (hδ : δ ≠ 0) (n : ℕ) :
    (fun r ↦ derivative r + C δ * r)^[n] q = 0 ↔ q = 0 := by
  first
  | induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', derivative_add_C_mul_eq_zero_iff hδ, ih]

end ShiftedDerivative

end TauCeti
end -- closes the original EOF section from source line 42
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Algebra/Polynomial/Derivative.lean -/

/- BEGIN SOURCE: TauCeti/Data/Multiset/Rel.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Lifted relations between multisets as parallel enumerations

Mathlib's `Multiset.Rel r s t` lifts a relation `r` to multisets: it holds when the elements of
`s` and `t` can be paired off one-to-one with each pair related by `r`. This file records the
corresponding statement in terms of enumerations: `Multiset.Rel r s t` holds exactly when `s` and
`t` are enumerated by one family indexed by `Fin n`, with entries of equal index related.

This is the form in which a matching of two multisets of roots is usually produced, by
enumerating the roots of two polynomials in parallel. When each element of `t` is related to at
most one element of `s`, the file also characterizes `Multiset.Rel r s t` by counting, for each
element of `s`, the elements of `t` related to it.
-/

public section

namespace Multiset

variable {α β : Type*} {r : α → β → Prop}

/-- Two multisets are related by `Multiset.Rel r` exactly when they can be enumerated in
parallel, by families indexed by the same `Fin n`, with entries of equal index related by `r`. -/
theorem rel_iff_exists_fin {s : Multiset α} {t : Multiset β} :
    Rel r s t ↔ ∃ (n : ℕ) (a : Fin n → α) (b : Fin n → β),
      s = Finset.univ.val.map a ∧ t = Finset.univ.val.map b ∧ ∀ i, r (a i) (b i) := by
  first
  | refine ⟨fun h => ?_, fun ⟨n, a, b, hs, ht, hab⟩ => ?_⟩
    · induction h with
      | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp, by simp, fun i => i.elim0⟩
      | @cons x y _ _ hxy _ ih =>
        obtain ⟨n, a, b, rfl, rfl, hab⟩ := ih
        exact ⟨n + 1, Fin.cons x a, Fin.cons y b, by simp [List.ofFn_succ],
          by simp [List.ofFn_succ], Fin.cases hxy hab⟩
    · subst hs ht
      exact rel_map.2 (rel_refl_of_refl_on fun i _ => hab i)

/-- **Matching versus counting.** Suppose each element of `t` is related by `r` to at most one
element of `s`. Then `s` and `t` are related by `Multiset.Rel r` exactly when each `a ∈ s` is
related to as many elements of `t`, counted with multiplicity, as its multiplicity in `s`, and
every element of `t` is related to some element of `s`. -/
theorem rel_iff_forall_countP_eq_count [DecidableEq α] [∀ a, DecidablePred (r a)]
    {s : Multiset α} {t : Multiset β}
    (huniq : ∀ b ∈ t, ∀ a ∈ s, ∀ a' ∈ s, r a b → r a' b → a = a') :
    Rel r s t ↔ (∀ a ∈ s, t.countP (r a) = s.count a) ∧ ∀ b ∈ t, ∃ a ∈ s, r a b := by
  first
  | rcases s.empty_or_exists_mem with rfl | ⟨a₀, -⟩
    · simp [rel_zero_left, eq_zero_iff_forall_notMem]
    have : Nonempty α := ⟨a₀⟩
    -- on both sides `s` is the image of `t` under the map sending each element to its partner
    have hcount : ∀ φ : β → α, (∀ b ∈ t, φ b ∈ s) → (∀ b ∈ t, r (φ b) b) →
        ∀ a ∈ s, (t.map φ).count a = t.countP (r a) := fun φ hφ hφr a ha => by
      rw [count_map, ← countP_eq_card_filter]
      exact countP_congr rfl fun b hb => propext
        ⟨fun h => h ▸ hφr b hb, fun h => huniq b hb a ha (φ b) (hφ b hb) h (hφr b hb)⟩
    refine ⟨fun h => ?_, fun ⟨hst, hex⟩ => ?_⟩
    · have hex : ∀ b ∈ t, ∃ a ∈ s, r a b := fun b hb =>
        exists_mem_of_rel_of_mem (rel_flip.2 h) hb
      choose! φ hφ hφr using hex
      have hs : s = t.map φ := rel_eq.1 <| rel_map_right.2 <|
        h.mono fun a ha b hb hab => huniq b hb a ha (φ b) (hφ b hb) hab (hφr b hb)
      refine ⟨fun a ha => ?_, fun b hb => ⟨φ b, hφ b hb, hφr b hb⟩⟩
      rw [← hcount φ hφ hφr a ha, ← hs]
    · choose! φ hφ hφr using hex
      have hs : s = t.map φ := ext.2 fun a => by
        by_cases ha : a ∈ s
        · rw [hcount φ hφ hφr a ha, hst a ha]
        · rw [count_eq_zero.2 ha, count_eq_zero.2 fun hm => ha <| by
            obtain ⟨b, hb, rfl⟩ := mem_map.1 hm
            exact hφ b hb]
      rw [hs]
      exact rel_map_left.2 (rel_refl_of_refl_on hφr)

end Multiset
end -- closes the original EOF section from source line 24
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/Data/Multiset/Rel.lean -/

/- BEGIN SOURCE: TauCeti/RingTheory/Polynomial/Vieta.lean -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Vieta's formulas for a family of roots indexed by a finite type

Mathlib reads the coefficients of a product of linear factors off the elementary symmetric
functions of the multiset of its roots (`Multiset.prod_X_sub_C_coeff`). Here the roots are a
family `x : σ → S` indexed by a finite type and the elementary symmetric functions are the
values of `MvPolynomial.esymm`: the `k`-th elementary symmetric polynomial at `x` is `(-1) ^ k`
times the coefficient of `∏ i, (X - C (x i))` in degree `card σ - k`.

Over a domain a monic polynomial of degree `card σ` whose roots, listed with multiplicity, are
the values of `x` is exactly that product, so the same formula computes its coefficients.

## Main results

* `MvPolynomial.aeval_esymm_eq_coeff_prod_X_sub_C`: the elementary symmetric polynomials at `x`
  are the signed coefficients of `∏ i, (X - C (x i))`.
* `Polynomial.eq_prod_X_sub_C_of_monic_of_roots_eq`: a monic polynomial whose roots are listed by
  `x` is the product of the linear factors `X - C (x i)`.
-/

public section

namespace MvPolynomial

variable {σ R S : Type*} [Fintype σ] [CommSemiring R] [CommRing S] [Algebra R S]

/-- **Vieta's formulas for an indexed family of roots**: the `k`-th elementary symmetric
polynomial, evaluated at `x : σ → S`, is `(-1) ^ k` times the coefficient of the monic polynomial
`∏ i, (X - C (x i))` in degree `card σ - k`. -/
theorem aeval_esymm_eq_coeff_prod_X_sub_C (x : σ → S) {k : ℕ} (hk : k ≤ Fintype.card σ) :
    aeval x (esymm σ R k) =
      (-1) ^ k * (∏ i, (Polynomial.X - Polynomial.C (x i))).coeff (Fintype.card σ - k) := by
  first
  | have hcard : Multiset.card (Finset.univ.val.map x) = Fintype.card σ := by simp
    have hprod : (∏ i, (Polynomial.X - Polynomial.C (x i))) =
        ((Finset.univ.val.map x).map fun t => Polynomial.X - Polynomial.C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    rw [aeval_esymm_eq_multiset_esymm, hprod,
      Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact Nat.sub_le _ _), hcard,
      Nat.sub_sub_self hk, ← mul_assoc, ← pow_add, ← Nat.two_mul, pow_mul]
    norm_num

end MvPolynomial

namespace Polynomial

variable {σ R : Type*} [Fintype σ] [CommRing R] [IsDomain R]

/-- A monic polynomial of degree `card σ` whose roots, with multiplicity, are listed by
`x : σ → R` is the product of the linear factors `X - C (x i)`. -/
theorem eq_prod_X_sub_C_of_monic_of_roots_eq {f : R[X]} {x : σ → R} (hf : f.Monic)
    (hdeg : f.natDegree = Fintype.card σ) (hroots : f.roots = Finset.univ.val.map x) :
    f = ∏ i, (X - C (x i)) := by
  first
  | have hcard : Multiset.card f.roots = f.natDegree := by simp [hroots, hdeg]
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hcard]
    rw [hroots, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl

end Polynomial
end -- closes the original EOF section from source line 30
end -- closes the synthetic per-file scope
/- END SOURCE: TauCeti/RingTheory/Polynomial/Vieta.lean -/
