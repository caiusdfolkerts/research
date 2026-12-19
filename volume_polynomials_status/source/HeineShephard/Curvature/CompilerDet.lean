module

public import HeineShephard.Curvature.CompilerOps
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Uniform determinant and principal minor programs

Enumerate injective words to obtain the permutations in the Leibniz
formula. The sign is computed by comparisons at pairs of positions.
No matrix dimension is fixed in the program.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MixedVolume.Represented MvPolynomial

variable {d k : ℕ}

def Distinct (w : Word) :=
  AllMem (List.range w.length) fun i => AllMem (List.range w.length) fun j =>
    (¬ (w.getD i 0 = w.getD j 0)) ∨ i = j

instance : DecidablePred Distinct := by intro w; unfold Distinct; infer_instance

def arrangements (d k : ℕ) : List Word :=
  (Data.words k d).filter fun w => Distinct w

def sign (w : Word) : ℚ :=
  ((List.range w.length).map fun j =>
    ((List.range w.length).map fun i =>
      if i < j then if w.getD i 0 < w.getD j 0 then (1 : ℚ) else -1 else 1).prod).prod

def det (d : ℕ) (A : ℕ → ℕ → Poly) : Poly :=
  total (arrangements d d) fun w =>
    times (const (sign w)) (product (List.range d) fun i => A (w.getD i 0) i)

def minor (w : Word) (A : ℕ → ℕ → Poly) : Poly :=
  det w.length fun i j => A (w.getD i 0) (w.getD j 0)

theorem distinct_pack (v : Fin k → Fin d) : Distinct (Data.pack v) ↔ Function.Injective v := by
  simp only [Distinct, Data.pack_length, Data.allRange, Data.pack_getD, Fin.val_inj, ← imp_iff_not_or]
  rfl

theorem mem_arrangements {w : Word} :
    w ∈ arrangements d k ↔ ∃ v : Fin k → Fin d, Function.Injective v ∧ Data.pack v = w := by
  simp only [arrangements, List.mem_filter, Data.mem_words, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, rfl⟩, h⟩
    exact ⟨v, (distinct_pack v).mp h, rfl⟩
  · rintro ⟨v, h, rfl⟩
    exact ⟨⟨v, rfl⟩, (distinct_pack v).mpr h⟩

theorem sign_pack (π : Equiv.Perm (Fin d)) :
    sign (Data.pack π) = (π.sign : ℤ) := by
  simp only [sign, Data.pack_length, range_product, Data.pack_getD, π.sign_eq_prod_prod_Iio,
    Units.coe_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show Finset.Iio j = Finset.univ.filter (fun i => i < j) from by ext; simp,
    Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fin.lt_def]
  split_ifs <;> norm_num

private noncomputable def permEquiv (d : ℕ) :
    Equiv.Perm (Fin d) ≃ {v : Fin d → Fin d // Function.Injective v} where
  toFun π := ⟨π, π.injective⟩
  invFun v := Equiv.ofBijective v.val (Finite.injective_iff_bijective.mp v.property)
  left_inv _ := Equiv.ext (fun _ => rfl)
  right_inv _ := rfl

theorem denote_det (d : ℕ) (A : ℕ → ℕ → Poly) :
    denote (det d A) =
      (Matrix.of fun i j : Fin d => denote (A i.val j.val)).det := by
  classical
  rw [det, denote_total, arrangements,
    Data.sum_words_filter Distinct Function.Injective (fun v => distinct_pack v),
    ← Equiv.sum_comp (permEquiv d), Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [show (permEquiv d π).val = ⇑π from rfl, denote_times, denote_const, sign_pack, map_intCast, denote_prod,
    Data.pack_getD, Matrix.of_apply]

theorem denote_minor (v : Fin k → Fin d) (hv : Function.Injective v)
    (A : ℕ → ℕ → Poly) :
    denote (minor (Data.pack v) A) =
      principalMinor (Matrix.of fun i j : Fin d => denote (A i.val j.val))
        (Finset.univ.image v) := by
  let e : Fin k ≃ ↥(Finset.univ.image v) := Equiv.ofBijective
    (fun i => ⟨v i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ h => hv (congrArg Subtype.val h), by
      rintro ⟨_, h⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨i, rfl⟩⟩
  rw [minor, Data.pack_length, denote_det, principalMinor, ← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Data.pack_getD]
  rfl

section Programs

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_arrangements {d k : α → ℕ} (hd : Primitive d) (hk : Primitive k) :
    Primitive (fun x => arrangements (d x) (k x)) := by
  unfold arrangements Distinct
  fun_prop

@[fun_prop] theorem primitive_sign {w : α → Word} (hw : Primitive w) :
    Primitive (fun x => sign (w x)) := by unfold sign; fun_prop

@[fun_prop] theorem effective_arrangements {d k : α → ℕ} (hd : Effective d) (hk : Effective k) :
    Effective (fun x => arrangements (d x) (k x)) :=
  (primitive_arrangements Primitive.fst Primitive.snd).effective.comp (hd.pair hk)

@[fun_prop] theorem effective_sign {w : α → Word} (hw : Effective w) :
    Effective (fun x => sign (w x)) := (primitive_sign Primitive.id).effective.comp hw

@[fun_prop] theorem effective_det {d : α → ℕ} {A : α → ℕ → ℕ → Poly}
    (hd : Effective d) (ha : Effective (fun p : α × ℕ × ℕ => A p.1 p.2.1 p.2.2)) :
    Effective (fun x => det (d x) (A x)) := by
  unfold det
  fun_prop

@[fun_prop] theorem effective_minor {w : α → Word} {A : α → ℕ → ℕ → Poly}
    (hw : Effective w) (ha : Effective (fun p : α × ℕ × ℕ => A p.1 p.2.1 p.2.2)) :
    Effective (fun x => minor (w x) (A x)) := by
  unfold minor
  fun_prop

end Programs

end HeineShephard.Curvature.Checker
