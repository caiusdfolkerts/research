module

public import HeineShephard.Curvature.CompilerSplit

/-!
# Evaluation, integration, and extraction of coefficients

Each operation processes the first block of a sparse polynomial and
leaves a polynomial in the remaining indices. The spherical integral
uses the rational weights of (4.4).
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MvPolynomial MixedVolume.Represented

variable {d : ℕ}

def atPoint (d j : ℕ) (p : Poly) : Poly :=
  p.map fun m => (m.1 * ((List.range d).map fun i =>
    Data.probeCoordinate d j i ^ frequency m.2 i).prod, shiftDown d m.2)

def integrate (d : ℕ) (p : Poly) : Poly :=
  p.map fun m => (m.1 * Data.sphereData (counts d m.2), shiftDown d m.2)

def extract (w : Word) (p : Poly) : Poly :=
  p.map fun m => (if Data.key (counts w.length m.2) = Data.key w then m.1 else 0,
    shiftDown w.length m.2)

variable {α : Type} [Representation α]

@[fun_prop] theorem primitive_atPoint {d j : α → ℕ} {p : α → Poly}
    (hd : Primitive d) (hj : Primitive j) (hp : Primitive p) :
    Primitive (fun x => atPoint (d x) (j x) (p x)) := by
  unfold atPoint frequency
  fun_prop

@[fun_prop] theorem primitive_integrate {d : α → ℕ} {p : α → Poly}
    (hd : Primitive d) (hp : Primitive p) :
    Primitive (fun x => integrate (d x) (p x)) := by unfold integrate; fun_prop

@[fun_prop] theorem primitive_extract {w : α → Word} {p : α → Poly}
    (hw : Primitive w) (hp : Primitive p) :
    Primitive (fun x => extract (w x) (p x)) := by unfold extract; fun_prop

@[fun_prop] theorem effective_atPoint {d j : α → ℕ} {p : α → Poly}
    (hd : Effective d) (hj : Effective j) (hp : Effective p) :
    Effective (fun x => atPoint (d x) (j x) (p x)) :=
  (primitive_atPoint Primitive.fst (Primitive.fst.comp Primitive.snd)
    (Primitive.snd.comp Primitive.snd)).effective.comp (hd.pair (hj.pair hp))

@[fun_prop] theorem effective_integrate {d : α → ℕ} {p : α → Poly}
    (hd : Effective d) (hp : Effective p) :
    Effective (fun x => integrate (d x) (p x)) :=
  (primitive_integrate Primitive.fst Primitive.snd).effective.comp (hd.pair hp)

@[fun_prop] theorem effective_extract {w : α → Word} {p : α → Poly}
    (hw : Effective w) (hp : Effective p) :
    Effective (fun x => extract (w x) (p x)) :=
  (primitive_extract Primitive.fst Primitive.snd).effective.comp (hw.pair hp)

theorem term_scale (q b : ℚ) (w : Word) :
    term (q * b, w) = term (q,w) * C b := by
  rw [mul_comm _ (C b), term, term, C_mul_monomial, mul_comm q b]

theorem denote_atPoint (d j : ℕ) (p : Poly) :
    denote (atPoint d j p) =
      eval ((Data.tables d).point Ring j) (separate d (denote p)) := by
  induction p with
  | nil => simp [atPoint]
  | cons m p ih =>
    unfold atPoint at ih ⊢
    rw [List.map_cons, denote_cons, ih, denote_cons, map_add, map_add, separate_term,
      eval_monomial, term_scale, range_product, map_prod, Finsupp.prod_fintype _
        _ (fun _ => pow_zero _)]
    simp only [map_pow, degrees_apply]
    rfl

private noncomputable def mean (d : ℕ) : MvPolynomial (Fin d) Ring →ₗ[Ring] Ring :=
  let l : (Fin d →₀ ℕ) → Ring →ₗ[Ring] Ring := fun a =>
    LinearMap.mulRight Ring (C (sphereMonomial a))
  { toFun := fun p => Finsupp.lsum Ring l p.coeff
    map_add' := by intro p q; rw [AddMonoidAlgebra.coeff_add, map_add]
    map_smul' := by
      intro r p
      rw [show (r • p).coeff = r • p.coeff by ext; simp, map_smul]
      rfl }

private theorem mean_monomial (e : Fin d →₀ ℕ) (q : Ring) :
    mean d (monomial e q) = q * C (sphereMonomial e) := by
  change sphereMean (monomial e q) = _
  by_cases h : q = 0 <;> simp [sphereMean, support_monomial, h, MvPolynomial.algebraMap_eq]

theorem denote_integrate (d : ℕ) (p : Poly) :
    denote (integrate d p) = sphereMean (separate d (denote p)) := by
  change denote (integrate d p) = mean d (separate d (denote p))
  induction p with
  | nil => simp [integrate]
  | cons m p ih =>
    unfold integrate at ih ⊢
    rw [List.map_cons, denote_cons, ih, denote_cons, map_add, map_add, separate_term,
      mean_monomial, term_scale, counts_eq, Data.sphereData_eq]

theorem denote_extract (e : Fin d →₀ ℕ) (p : Poly) :
    denote (extract (Data.exponentList e) p) = (separate d (denote p)).coeff e := by
  have hi : Function.Injective (Data.exponentList (d := d)) := by
    intro x y h
    ext i
    rw [← Data.exponentList_getD x i, h, Data.exponentList_getD]
  induction p with
  | nil => simp [extract]
  | cons m p ih =>
    unfold extract at ih ⊢
    rw [List.map_cons, denote_cons, ih, denote_cons, map_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, separate_term, coeff_monomial, Data.exponentList_length, counts_eq]
    simp only [Data.key_injective.eq_iff, hi.eq_iff]
    split <;> simp [term]

end HeineShephard.Curvature.Checker
