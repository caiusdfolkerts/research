module

public import HeineShephard.Curvature.CompilerDet
public import HeineShephard.Curvature.CompilerDerivative
public import HeineShephard.Curvature.CompilerLinear

/-!
# Compiling the curvature matrix and its determinant integral

The sparse programs below implement the ambient matrix A and the
rank-one correction, before substituting a probe or computing the
rational spherical average.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MvPolynomial MixedVolume.Represented

variable {d : ℕ}

def outer (i j : ℕ) := times (atom i) (atom j)

def proj (i j : ℕ) := minus (const (if i = j then 1 else 0)) (outer i j)

def euler (d : ℕ) (p : Poly) := total (List.range d) fun i => times (atom i) (diff i p)

def firstProduct (d : ℕ) (p : Poly) (i j : ℕ) : Poly :=
  total (List.range d) fun k => times (proj i k) (diff k (diff j p))

def entry (d : ℕ) (p : Poly) (i j : ℕ) : Poly :=
  (total (List.range d) fun k => times (firstProduct d p i k) (proj k j)) ++
    times (minus p (euler d p)) (proj i j)

def detMean (d : ℕ) (p : Poly) : Poly :=
  integrate d (times p (det d fun i j => entry d p i j ++ outer i j))

def probeMinor (d j : ℕ) (p : Poly) (w : Word) : Poly :=
  minor w fun i k => atPoint d j (entry d p i k)

theorem separate_outer (i j : Fin d) :
    separate d (denote (outer i.val j.val)) = radial d Ring i j := by
  rw [outer, denote_times, denote_atom, denote_atom, map_mul, separate_X, separate_X]
  rfl

theorem separate_proj (i j : Fin d) :
    separate d (denote (proj i.val j.val)) = (1 - radial d Ring) i j := by
  simp only [proj, denote_minus, map_sub, separate_outer, denote_const, Matrix.sub_apply,
    Matrix.one_apply, Fin.val_inj]
  split <;> simp

theorem separate_euler (d : ℕ) (p : Poly) :
    separate d (denote (euler d p)) = radialDeriv (separate d (denote p)) := by
  simp only [euler, denote_sum, map_sum, denote_times, map_mul, denote_atom, separate_X,
    separate_diff, radialDeriv]

theorem separate_firstProduct (p : Poly) (i j : Fin d) :
    separate d (denote (firstProduct d p i.val j.val)) =
      ((1 - radial d Ring) * hessian (separate d (denote p))) i j := by
  simp only [firstProduct, denote_sum, map_sum, denote_times, map_mul, separate_proj,
    separate_diff, Matrix.mul_apply, hessian, Matrix.of_apply]

theorem separate_entry (p : Poly) (i j : Fin d) :
    separate d (denote (entry d p i.val j.val)) = curvature (separate d (denote p)) i j := by
  simp only [entry, denote_append, map_add, denote_sum, map_sum, denote_times, map_mul,
    separate_firstProduct, separate_proj, denote_minus, map_sub, separate_euler,
    curvature, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply]

theorem denote_detMean (d : ℕ) (p : Poly) :
    denote (detMean d p) = determinantIntegral (separate d (denote p)) := by
  rw [detMean, denote_integrate, denote_times, map_mul, denote_det, determinantIntegral]
  have hm (M : Matrix (Fin d) (Fin d) Ring) :
      separate d M.det = ((separate d).toRingHom.mapMatrix M).det :=
    (separate d).toRingHom.map_det M
  rw [hm]
  congr 3
  ext i j : 2
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, denote_append, map_add, separate_entry, separate_outer, Matrix.add_apply]

theorem denote_probeMinor {k : ℕ} (j : ℕ) (p : Poly) (v : Fin k → Fin d)
    (hv : Function.Injective v) :
    denote (probeMinor d j p (Data.pack v)) =
      principalMinor (curvatureAt (separate d (denote p)) ((Data.tables d).point Ring j))
        (Finset.univ.image v) := by
  rw [probeMinor, denote_minor v hv]
  congr 1
  ext i l : 2
  simp only [Matrix.of_apply, denote_atPoint, separate_entry, curvatureAt, RingHom.mapMatrix_apply,
    Matrix.map_apply]

section Programs

variable {α : Type} [Representation α] {d i j : α → ℕ} {p : α → Poly}

@[fun_prop] theorem effective_outer (hi : Effective i) (hj : Effective j) :
    Effective (fun x => outer (i x) (j x)) := by unfold outer; fun_prop

@[fun_prop] theorem effective_proj (hi : Effective i) (hj : Effective j) :
    Effective (fun x => proj (i x) (j x)) := by
  have h : Primitive (fun z : ℕ × ℕ => if z.1 = z.2 then (1 : ℚ) else 0) := by fun_prop
  exact effective_minus (effective_const (h.effective.comp (hi.pair hj))) (effective_outer hi hj)

@[fun_prop] theorem effective_euler (hd : Effective d) (hp : Effective p) :
    Effective (fun x => euler (d x) (p x)) := by unfold euler; fun_prop

@[fun_prop] theorem effective_firstProduct (hd : Effective d) (hp : Effective p)
    (hi : Effective i) (hj : Effective j) :
    Effective (fun x => firstProduct (d x) (p x) (i x) (j x)) := by unfold firstProduct; fun_prop

@[fun_prop] theorem effective_entry (hd : Effective d) (hp : Effective p)
    (hi : Effective i) (hj : Effective j) :
    Effective (fun x => entry (d x) (p x) (i x) (j x)) := by unfold entry; fun_prop

@[fun_prop] theorem effective_detMean (hd : Effective d) (hp : Effective p) :
    Effective (fun x => detMean (d x) (p x)) := by unfold detMean; fun_prop

@[fun_prop] theorem effective_probeMinor {w : α → Word} (hd : Effective d) (hj : Effective j)
    (hp : Effective p) (hw : Effective w) :
    Effective (fun x => probeMinor (d x) (j x) (p x) (w x)) := by unfold probeMinor; fun_prop

end Programs

end HeineShephard.Curvature.Checker
