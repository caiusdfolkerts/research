module

public import HeineShephard.Uniform.Sample
public import HeineShephard.Certificates.BallTest

/-! # The full test on words

Every step, including construction of the net and evaluation of both
strict inequalities, is now uniform in n, d, the ball and the scale.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Uniform

open MixedVolume Represented UniformInterpolation VolumePolynomials
open RationalHulls RationalCoefficientNets

abbrev Tuple := List (List (List ℚ))

def entry (n d k : ℕ) (L : Tuple) (a : ℕ) : ℚ :=
  ((List.range (interpolationSize n d)).map fun j =>
    extractionWeight (interpolationSize n d) j a * sample d (weighted n d j L) k).sum

theorem entry_eq {n d : ℕ} (k : ℕ) (L : Fin n → List (Fin d → ℚ)) (a : MultiIndex n d) :
    entry n d k (pack L) (coefficientCode a) =
      approximateCoefficients L (samplingTolerance k) (samplingTolerance_pos k) a := by
  rw [entry, range_sum]
  simp only [extractionWeight_eq, weighted_eq, sample_ofFn, approximateCoefficients]

def Pass (n d : ℕ) (l : List ℚ) (r : ℚ) (k : ℕ) (L : Tuple) : Prop :=
  let ε := netError n d d k
  let q := entry n d k L
  (r + ε) ^ 2 < ((codes n d).map (fun a => (l.getD a 0 - q a) ^ 2)).sum ∨
    (Fintype.card (MultiIndex n d) : ℚ) * ε < |((codes n d).map q).sum - 1|

theorem pass_iff {n d : ℕ} (l : List ℚ) (r : ℚ) (k : ℕ) (L : Fin n → List (Fin d → ℚ)) :
    Pass n d l r k (pack L) ↔ MissesSlice (coefficients n d l) r (netError n d d k)
      (approximateCoefficients L (samplingTolerance k) (samplingTolerance_pos k)) := by
  simp only [Pass, sum_codes, entry_eq, coefficients, MissesSlice]

def FiniteTest (n d : ℕ) (l : List ℚ) (r : ℚ) (k : ℕ) : Prop :=
  AllMem (tuples n d d (resolution n d k)) (Pass n d l r k)

theorem test_iff (n d : ℕ) (l : List ℚ) (r : ℚ) (k : ℕ) :
    FiniteTest n d l r k ↔
      ∀ q ∈ coefficientNet n d d k, MissesSlice (coefficients n d l) r (netError n d d k) q := by
  simp only [FiniteTest, AllMem, tuples_eq, List.forall_mem_map, pass_iff, coefficientNet,
    List.mem_toFinset]

variable {α : Type} [Representation α] {n d k : α → ℕ}

@[fun_prop] theorem effective_size (hn : Effective n) (hd : Effective d) :
    Effective (fun x => interpolationSize (n x) (d x)) :=
  (primitive_size Primitive.fst Primitive.snd).effective.comp (hn.pair hd)

@[fun_prop] theorem effective_weight {N j a : α → ℕ} (hN : Effective N)
    (hj : Effective j) (ha : Effective a) :
    Effective (fun x => extractionWeight (N x) (j x) (a x)) :=
  (extractionWeight_primitive Primitive.fst (Primitive.fst.comp Primitive.snd)
    (Primitive.snd.comp Primitive.snd)).effective.comp (hN.pair (hj.pair ha))

@[fun_prop] theorem effective_weighted {j : α → ℕ} {L : α → Tuple} (hn : Effective n)
    (hd : Effective d) (hj : Effective j) (hL : Effective L) :
    Effective (fun x => weighted (n x) (d x) (j x) (L x)) := by
  have h : Primitive (fun p : ℕ × ℕ × ℕ × Tuple =>
      weighted p.1 p.2.1 p.2.2.1 p.2.2.2) := by fun_prop
  exact h.effective.comp (hn.pair (hd.pair (hj.pair hL)))

@[fun_prop] theorem effective_entry {a : α → ℕ} {L : α → Tuple}
    (hn : Effective n) (hd : Effective d) (hk : Effective k) (hL : Effective L)
    (ha : Effective a) : Effective (fun x => entry (n x) (d x) (k x) (L x) (a x)) := by
  unfold entry
  fun_prop

theorem effective_error (hn : Effective n) (hd : Effective d) (hk : Effective k) :
    Effective (fun x => netError (n x) (d x) (d x) (k x)) := by
  have h : Primitive (fun p : ℕ × ℕ × ℕ => netError p.1 p.2.1 p.2.1 p.2.2) :=
    primitive_error Primitive.fst (Primitive.fst.comp Primitive.snd) (Primitive.snd.comp Primitive.snd)
  have he := h.effective.comp (hn.pair (hd.pair hk))
  exact he

@[fun_prop] theorem effective_card (hn : Effective n) (hd : Effective d) :
    Effective (fun x => Fintype.card (MultiIndex (n x) (d x))) :=
  (primitive_card Primitive.fst Primitive.snd).effective.comp (hn.pair hd)

@[fun_prop] theorem effective_codes (hn : Effective n) (hd : Effective d) :
    Effective (fun x => codes (n x) (d x)) :=
  (primitive_codes Primitive.fst Primitive.snd).effective.comp (hn.pair hd)

@[fun_prop] theorem effective_pass {l : α → List ℚ} {r : α → ℚ} {L : α → Tuple}
    (hn : Effective n) (hd : Effective d) (hl : Effective l) (hr : Effective r)
    (hk : Effective k) (hL : Effective L) :
    EffectivePred (fun x => Pass (n x) (d x) (l x) (r x) (k x) (L x)) := by
  have he := effective_error hn hd hk
  have hq : Effective (fun p : α × ℕ => entry (n p.1) (d p.1) (k p.1) (L p.1) p.2) :=
    effective_entry (hn.comp Effective.fst) (hd.comp Effective.fst) (hk.comp Effective.fst)
      (hL.comp Effective.fst) Effective.snd
  have hs := effective_codes hn hd
  simp only [Pass]
  refine EffectivePred.or (EffectivePred.lt ((hr.add he).pow_nat (Effective.const 2)) ?_)
    (EffectivePred.lt ((effective_card hn hd).nat.mul he) ?_)
  · exact (Effective.list_map hs (((Effective.list_getD 0 (hl.comp Effective.fst)
      Effective.snd).sub hq).pow_nat (Effective.const 2))).list_sum
  · exact effective_abs ((Effective.list_map hs hq).list_sum.sub (Effective.const 1))

theorem effective_net (hn : Effective n) (hd : Effective d) (hk : Effective k) :
    Effective (fun x => tuples (n x) (d x) (d x) (resolution (n x) (d x) (k x))) := by
  have ht : Primitive (fun p : ℕ × ℕ × ℕ => tuples p.1 p.2.1 p.2.1 p.2.2) :=
    primitive_tuples Primitive.fst (Primitive.fst.comp Primitive.snd)
      (Primitive.fst.comp Primitive.snd) (Primitive.snd.comp Primitive.snd)
  have hr : Effective (fun p : ℕ × ℕ × ℕ => resolution p.1 p.2.1 p.2.2) :=
    effective_resolution Primitive.fst (Primitive.fst.comp Primitive.snd)
      (Primitive.snd.comp Primitive.snd)
  have hj := hr.comp (hn.pair (hd.pair hk))
  have he := ht.effective.comp (hn.pair (hd.pair hj))
  exact he

@[fun_prop] theorem effective_test {l : α → List ℚ} {r : α → ℚ}
    (hn : Effective n) (hd : Effective d) (hl : Effective l) (hr : Effective r)
    (hk : Effective k) :
    EffectivePred (fun x => FiniteTest (n x) (d x) (l x) (r x) (k x)) := by
  exact effective_allMem (p := fun x => Pass (n x) (d x) (l x) (r x) (k x))
    (effective_net hn hd hk)
    (effective_pass (hn.comp Effective.fst) (hd.comp Effective.fst) (hl.comp Effective.fst)
      (hr.comp Effective.fst) (hk.comp Effective.fst) Effective.snd)

end HeineShephard.Uniform
