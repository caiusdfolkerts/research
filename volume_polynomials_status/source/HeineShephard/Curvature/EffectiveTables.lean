module

public import HeineShephard.Curvature.TablePrograms
public import HeineShephard.Curvature.CurvatureCompletion

/-!
# The computed hierarchy

A single total query supplies all the data in the tables. The input
(d,k,l,b) requests the dimension of the degree-l space, the coefficient
list of the b-th basis polynomial, the Haar mass, the multiplier, the
b-th coordinate of probe k, the squared smoothing error, the moment bound
and the weight in (4.6). Entries outside their intended ranges are ignored.
No complexity bound is claimed for the terminating searches.
-/

@[expose] public section

namespace HeineShephard.Curvature.Data

open MixedVolume.Represented VolumePolynomials

abbrev Request := ℕ × ℕ × ℕ × ℕ
abbrev Response := ℕ × List ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ

def query (x : Request) : Response :=
  let d := x.1
  let k := x.2.1
  let l := x.2.2.1
  let b := x.2.2.2
  (count d l, row d l b, massData d k, multiplierData d k l, probeCoordinate d k b,
    errorData d k, boundData d l b, weightData d k l b)

theorem query_effective : Effective query := by
  have h : Effective (fun x : Request => probeCoordinate x.1 x.2.1 x.2.2.2) :=
    (show Primitive (fun x : Request => probeCoordinate x.1 x.2.1 x.2.2.2) from by fun_prop).effective
  unfold query
  dsimp only
  fun_prop

theorem query_computable :
    ∃ program : Request → Code Response, Computable program ∧
      ∀ x : Request, decode (program x) = query x := query_effective

theorem query_spec (d k l b : ℕ) :
    query (d,k,l,b) =
      ((tables d).count l, row d l b, (tables d).mass k, (tables d).multiplier k l,
        probeCoordinate d k b, (tables d).errorSq k,
        ((d : ℚ) - 1) * radius d * coeffNorm ((tables d).H l b),
        (tables d).multiplier k l / (energy ((tables d).H l b) * traceFactor d l)) ∧
    polynomial d l (row d l b) = (tables d).H l b ∧
    ∀ hb : b < d, probeCoordinate d k b = (tables d).probe k ⟨b,hb⟩ := by
  refine ⟨?_, rfl, fun _ => rfl⟩
  simp only [query, weightData, boundData, pairingData_eq, normData_eq, energy, sq]
  rfl

/-- The precise computability assertion in Lemma 4.1, directly in terms
of the standard computable-function predicate on integer tuples. -/
theorem multiplier_computable :
    ∃ f : ℕ × ℕ × ℕ → MixedVolume.RationalCode.Code, Computable f ∧
      ∀ d k l : ℕ, 0 < d →
        (MixedVolume.RationalCode.eval (f (d,k,l)) : ℝ) = multiplier d k l := by
  have h : Effective (fun x : ℕ × ℕ × ℕ => multiplierData x.1 x.2.1 x.2.2) := by fun_prop
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf, fun d k l hd => ?_⟩
  have hq : MixedVolume.RationalCode.eval (f (d,k,l)) = multiplierData d k l := he (d,k,l)
  rw [hq, multiplierData_eq hd]

/-- Theorem 4.2 for the specific rational hierarchy computed by the query. -/
theorem effective_curvature_completion {d n : ℕ} (hd : 2 ≤ d) (c : Coefficients n d) :
    ((∀ s, (tables d).Feasible c s) ↔ InSimplex c ∧ c ∈ VolumeLocus n d) ∧
    ((∀ s, (tables d).Feasible c s) ↔ ∃ y, (tables d).Compatible c y) ∧
    ∀ y, (tables d).Compatible c y ↔
      InSimplex c ∧ ∃! K, (tables d).RealizesMoments c y K :=
  ⟨(tables_valid hd).all_feasible_iff c, (tables d).all_feasible_iff_compatible c,
    fun _ => (tables_valid hd).compatible_iff⟩

end HeineShephard.Curvature.Data
