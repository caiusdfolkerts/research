module

public import HeineShephard.Curvature.CompilerModes
public import HeineShephard.Curvature.CompilerCurvature

/-!
# Compiling (4.6) and the mixed coefficients of (4.8)

A basis element is expanded from its rational table row. Auxiliary
variables are separated twice for the mixed coefficients, first for
the sphere and then for the formal Minkowski parameters.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MvPolynomial MixedVolume.Represented VolumePolynomials

variable {n d : ℕ}

def byPowers (d : ℕ) (w : Word) : Poly :=
  product (List.range d) fun i => power (atom i) (w.getD i 0)

def harmonic (d l b : ℕ) : Poly :=
  total (Data.indices d l) fun w =>
    times (const (Data.coordinate l (Data.row d l b) w)) (byPowers d w)

def sample (d k i offset : ℕ) : Poly :=
  total (modes d k) fun a =>
    times (shiftUp d (times (const (Data.weightData d k a.1 a.2))
      (atom (offset + momentName i a)))) (harmonic d a.1 a.2)

def mixture (d n k : ℕ) : Poly :=
  total (List.range n) fun i => times (atom (d + i)) (sample d k i n)

def prediction (d n k : ℕ) (w : Word) : Poly :=
  extract w (detMean d (mixture d n k))

theorem separate_byPowers (a : Fin d →₀ ℕ) :
    separate d (denote (byPowers d (Data.exponentList a))) =
      a.prod (fun i e => (X i : MvPolynomial (Fin d) Ring) ^ e) := by
  simp only [byPowers, denote_prod, map_prod, denote_power, map_pow, denote_atom, separate_X,
    Data.exponentList_getD, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem separate_harmonic (d l b : ℕ) :
    separate d (denote (harmonic d l b)) =
      MvPolynomial.map (algebraMap ℚ Ring) ((Data.tables d).H l b) := by
  change _ = MvPolynomial.map _ (Data.polynomial d l (Data.row d l b))
  rw [harmonic, denote_total, Data.sum_indices, map_sum, Data.polynomial, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [denote_times, map_mul, denote_const, separate_C, ← Data.exponentList_exponent,
    separate_byPowers, map_monomial, monomial_eq]
  rfl

noncomputable def coeffVar (a : MultiIndex n d) : Ring := X (cLabel a)

noncomputable def momentVar (i : ℕ) (a : (Data.tables d).Mode) : Ring := X (momentName i a.val)

theorem separate_sample (d k i offset : ℕ) :
    separate d (denote (sample d k i offset)) =
      (Data.tables d).candidate (fun a => (X (offset + momentName i a.val) : Ring)) k := by
  rw [sample, denote_total, sum_modes, map_sum, Tables.candidate]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [denote_times, map_mul, separate_shiftUp, separate_harmonic, denote_times,
    denote_const, denote_atom, Data.weightData_eq]
  rfl

theorem separate_sample_zero (d k i : ℕ) :
    separate d (denote (sample d k i 0)) =
      (Data.tables d).candidate (momentVar i) k := by
  simp only [separate_sample, zero_add]
  rfl

theorem separate_mixture (d n k : ℕ) :
    MvPolynomial.map (separate n).toRingHom (separate d (denote (mixture d n k))) =
      combine (fun i : Fin n => (Data.tables d).candidate (momentVar i.val) k) := by
  rw [mixture, denote_sum, map_sum, map_sum, combine]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [denote_times, map_mul, map_mul, denote_atom, separate_X_add, map_C, separate_sample,
    Tables.map_candidate, Tables.map_candidate]
  have he : (separate n).toRingHom ∘ (fun a : (Data.tables d).Mode =>
      X (n + momentName i.val a.val)) = C ∘ momentVar i.val := by
    funext a
    exact separate_X_add n _
  rw [he]
  exact congrArg (fun x => C x * _) (separate_X i)

theorem denote_prediction (k : ℕ) (a : MultiIndex n d) :
    denote (prediction d n k (Data.multi a)) =
      predicted (fun i : Fin n => (Data.tables d).candidate (momentVar i.val) k)
        (exponent a) := by
  rw [prediction, ← Data.exponentList_exponent, denote_extract, denote_detMean]
  have he (P : MvPolynomial (Fin d) Ring) :
      separate n (determinantIntegral P) =
        determinantIntegral (MvPolynomial.map (separate n).toRingHom P) :=
    map_determinantIntegral (separate n).toRingHom P
  rw [he, separate_mixture]
  rfl

section Programs

variable {α : Type} [Representation α] {d n k i l b : α → ℕ} {w : α → Word}

@[fun_prop] theorem effective_byPowers (hd : Effective d) (hw : Effective w) :
    Effective (fun x => byPowers (d x) (w x)) := by unfold byPowers; fun_prop

@[fun_prop] theorem effective_harmonic (hd : Effective d) (hl : Effective l) (hb : Effective b) :
    Effective (fun x => harmonic (d x) (l x) (b x)) := by unfold harmonic; fun_prop

@[fun_prop] theorem effective_sample (hd : Effective d) (hk : Effective k) (hi : Effective i)
    (hn : Effective n) :
    Effective (fun x => sample (d x) (k x) (i x) (n x)) := by unfold sample; fun_prop

@[fun_prop] theorem effective_mixture (hd : Effective d) (hn : Effective n) (hk : Effective k) :
    Effective (fun x => mixture (d x) (n x) (k x)) := by unfold mixture; fun_prop

@[fun_prop] theorem effective_prediction (hd : Effective d) (hn : Effective n) (hk : Effective k)
    (hw : Effective w) :
    Effective (fun x => prediction (d x) (n x) (k x) (w x)) := by unfold prediction; fun_prop

end Programs

end HeineShephard.Curvature.Checker
