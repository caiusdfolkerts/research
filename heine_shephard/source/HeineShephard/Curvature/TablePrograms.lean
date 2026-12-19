module

public import HeineShephard.Curvature.BasisSearch
public import HeineShephard.Curvature.ColumnWords
public import HeineShephard.Curvature.UniformProbes
public import HeineShephard.Curvature.Validity

/-!
# Uniform computability in Lemma 4.1

One program accepts the dimension, the smoothing index and the harmonic
degree. The rational output is proved equal to the real scalar action of
the average. The basis lists, Haar masses and probe coordinates are also
computed with no fixed dimension bound.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open Matrix.OrthogonalGroup MixedVolume.Represented HeineShephard.Uniform MeasureTheory VolumePolynomials MvPolynomial

variable {d l : ℕ}

def scaleTerm (d l : ℕ) (c : List ℚ) : ℚ :=
  axisData d l c / pairingData d l c c

def multiplierData (d k l : ℕ) : ℚ :=
  (massData d k)⁻¹ *
    ((List.range (count d l)).map fun b =>
      scaleTerm d l (row d l b) * columnData d k l (row d l b)).sum / count d l

theorem scaleTerm_eq (hd : 0 < d) (l : ℕ) (c : List ℚ) :
    (scaleTerm d l c : ℝ) =
      value (polynomial d l c) (pole hd) / (energy (polynomial d l c) : ℝ) := by
  rw [scaleTerm, Rat.cast_div, axisData_eq hd, pairingData_eq, energy, sq]

theorem multiplierData_eq (hd : 0 < d) (k l : ℕ) :
    (multiplierData d k l : ℝ) = multiplier d k l := by
  let F := fun b => polynomial d l (row d l b)
  have h (U : Rotation d) :
      peak U ^ k * zonal l (pole hd) (actSphere U (pole hd)) =
        ∑ b : Fin (count d l), (scaleTerm d l (row d l b) : ℝ) *
          (peak U ^ k * value (F b) (actSphere U (pole hd))) := by
    rw [(basis_correct d l).zonal_eq_sum hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [scaleTerm_eq hd, mul_left_comm]
  rw [multiplier_eq hd, average, multiplierData, range_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_inv, massData_eq, massQ_eq, Rat.cast_sum, Rat.cast_natCast]
  simp_rw [h]
  rw [integral_finsetSum _ (fun _ _ => integrable_haar (by fun_prop))]
  simp only [F, integral_const_mul, columnData_eq, Rat.cast_mul, count_eq]

theorem multiplierData_eqQ (hd : 0 < d) (k l : ℕ) :
    multiplierData d k l =
      multiplierQ d k l (count d l) (fun b => polynomial d l (row d l b)) := by
  apply Rat.cast_injective (α := ℝ)
  rw [multiplierData_eq hd, (basis_correct d l).multiplierQ_eq hd]

def normData (d l : ℕ) (c : List ℚ) : ℚ :=
  ((indices d l).map fun w => |coordinate l c w|).sum

theorem normData_eq (d l : ℕ) (c : List ℚ) :
    normData d l c = coeffNorm (polynomial d l c) := by
  let p := polynomial d l c
  have h : p.support ⊆ Finset.univ.image (@exponent d l) := by
    intro m hm
    have hdeg : m.degree = l := by
      rw [Finsupp.degree_eq_weight_one]
      exact homogeneous_polynomial d l c (mem_support_iff.mp hm)
    exact Finset.mem_image.mpr ⟨multiIndexOfDegree m hdeg, Finset.mem_univ _, by simp⟩
  rw [normData, sum_indices, coeffNorm,
    Finset.sum_subset h (fun m _ hm => by rw [notMem_support_iff.mp hm, abs_zero]),
    Finset.sum_image (exponent_injective.injOn)]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_polynomial]

def radiusData (d : ℕ) : ℚ := 4 * d ^ 2

def boundData (d l b : ℕ) : ℚ :=
  ((d : ℚ) - 1) * radiusData d * normData d l (row d l b)

def errorData (d k : ℕ) : ℚ := 2 * d * (2 - massData d (k + 1) / massData d k)

def traceData (d l : ℕ) : ℚ := (d : ℚ) - 1 - l * ((l : ℚ) + d - 2)

def weightData (d k l b : ℕ) : ℚ :=
  multiplierData d k l / (pairingData d l (row d l b) (row d l b) * traceData d l)

/-- Mathematical interpretation of the computed data. -/
noncomputable def tables (d : ℕ) : Tables d :=
  ⟨count d, fun l b => polynomial d l (row d l b), massData d, multiplierData d,
    fun j i => probeCoordinate d j i⟩

theorem tables_valid (hd : 2 ≤ d) : (tables d).Valid := by
  have hp : 0 < d := by omega
  exact ⟨hd, basis_correct d, funext (massData_eq d), multiplierData_eqQ hp,
    fun h => funext fun j => funext fun i => probeCoordinate_eq h j i⟩

theorem boundData_eq (a : (tables d).Mode) :
    boundData d a.val.1 a.val.2 = (tables d).bound a := by
  rw [boundData, normData_eq]
  rfl

theorem errorData_eq (d k : ℕ) : errorData d k = (tables d).errorSq k := rfl

theorem weightData_eq (k : ℕ) (a : (tables d).Mode) :
    weightData d k a.val.1 a.val.2 = (tables d).weight k a := by
  rw [weightData, pairingData_eq, ← sq]
  rfl

variable {α : Type} [Representation α]

@[fun_prop] theorem effective_scaleTerm {d l : α → ℕ} {c : α → List ℚ}
    (hd : Effective d) (hl : Effective l) (hc : Effective c) :
    Effective (fun x => scaleTerm (d x) (l x) (c x)) := by
  unfold scaleTerm
  fun_prop

@[fun_prop] theorem effective_multiplierData {d k l : α → ℕ}
    (hd : Effective d) (hk : Effective k) (hl : Effective l) :
    Effective (fun x => multiplierData (d x) (k x) (l x)) := by
  unfold multiplierData
  fun_prop

@[fun_prop] theorem effective_normData {d l : α → ℕ} {c : α → List ℚ}
    (hd : Effective d) (hl : Effective l) (hc : Effective c) :
    Effective (fun x => normData (d x) (l x) (c x)) := by
  unfold normData
  fun_prop

@[fun_prop] theorem effective_boundData {d l b : α → ℕ}
    (hd : Effective d) (hl : Effective l) (hb : Effective b) :
    Effective (fun x => boundData (d x) (l x) (b x)) := by
  unfold boundData radiusData
  fun_prop

@[fun_prop] theorem effective_errorData {d k : α → ℕ} (hd : Effective d) (hk : Effective k) :
    Effective (fun x => errorData (d x) (k x)) := by
  unfold errorData
  fun_prop

@[fun_prop] theorem effective_weightData {d k l b : α → ℕ}
    (hd : Effective d) (hk : Effective k) (hl : Effective l) (hb : Effective b) :
    Effective (fun x => weightData (d x) (k x) (l x) (b x)) := by
  unfold weightData traceData
  fun_prop

end HeineShephard.Curvature.Data
