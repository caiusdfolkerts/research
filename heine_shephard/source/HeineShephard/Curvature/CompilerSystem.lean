module

public import HeineShephard.Curvature.CompilerCoverage

/-!
# The uniform compiler for the curvature generators

The input triple is (dimension, number of sets, level). The output
contains the simplex generators, the moment bounds, every probe and
principal minor, all coefficient tolerances, and the redundant ball.
The range is precisely the range of the mathematical system, after
the injective relabelling of variables.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MvPolynomial MixedVolume.Represented VolumePolynomials

def simplex (d n : ℕ) : List Poly :=
  minus (sumCoeff d n) (const 1) :: minus (const 1) (sumCoeff d n) ::
    (Data.indices n d).map fun a => atom (coeffName a)

def bounds (d n s : ℕ) : List Poly :=
  (List.range n).flatMap fun i => (modes d s).flatMap fun a =>
    [const (Data.boundData d a.1 a.2) ++ atom (momentName i a),
      minus (const (Data.boundData d a.1 a.2)) (atom (momentName i a))]

def probes (d n s : ℕ) : List Poly :=
  (List.range n).flatMap fun i => (List.range s).flatMap fun k =>
    (List.range s).flatMap fun j =>
      let p := sample d (k+1) i 0
      let z := atPoint d (j+1) p
      z :: minus (const (radius d)) z :: minors d (j+1) p

def tolerances (d n s : ℕ) : List Poly :=
  (List.range s).flatMap fun k => (Data.indices n d).map fun a =>
    minus (const (tolerance d ^ 2 * Data.errorData d (k+1)))
      (square (minus (atom (coeffName a)) (prediction d n (k+1) a)))

def generators (d n s : ℕ) : List Poly :=
  ballGenerator d n s :: (simplex d n ++ (bounds d n s ++ (probes d n s ++ tolerances d n s)))

variable {d n s : ℕ}

theorem renamed_generator (r : (Data.tables d).Test n s) :
    rename (label d n s) ((Data.tables d).generator r) =
      (Data.tables d).test coeffVar (fun i => momentVar i.val) r := by
  rw [Tables.generator]
  change (rename (label d n s)).toRingHom _ = _
  rw [Tables.map_test]
  have he : (rename (label d n s)).toRingHom ∘
      (fun a => (X (Sum.inl a) : MvPolynomial ((Data.tables d).Var n s) ℚ)) = coeffVar := by
    funext a
    exact rename_X _ _
  rw [he]
  apply Tables.test_congr
  intro i a ha
  simp only [Function.comp_apply, dite_eq_left ha, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, rename_X]
  rfl

theorem has_generators (d n s : ℕ) (q : Ring) :
    Has (generators d n s) q ↔
      ∃ r, rename (label d n s) ((Data.tables d).system n s r) = q := by
  simp only [generators, simplex, bounds, probes, tolerances, has_cons, has_append, has_range,
    has_indices, has_modes, has_minors, has_nil, or_false, denote_ballGenerator, denote_minus,
    denote_const, map_one, denote_sumCoeff, denote_atom, denote_append, Data.boundData_eq,
    denote_atPoint, separate_sample_zero, denote_square, Data.errorData_eq, denote_prediction]
  constructor
  · rintro (h | (h | h | ⟨a,h⟩) | ⟨i,a,h | h⟩ | ⟨i,k,j,h | h | ⟨S,h⟩⟩ | ⟨k,a,h⟩)
    · exact ⟨none,h⟩
    · exact ⟨some .sumLow, (renamed_generator _).trans h⟩
    · exact ⟨some .sumHigh, (renamed_generator _).trans h⟩
    · exact ⟨some (.coeff a), (renamed_generator _).trans h⟩
    · exact ⟨some (.momentLow i a), (renamed_generator _).trans h⟩
    · exact ⟨some (.momentHigh i a), (renamed_generator _).trans h⟩
    · exact ⟨some (.supportLow i k j), (renamed_generator _).trans h⟩
    · exact ⟨some (.supportHigh i k j), (renamed_generator _).trans h⟩
    · exact ⟨some (.minor i k j S), (renamed_generator _).trans h⟩
    · exact ⟨some (.volume k a), (renamed_generator _).trans h⟩
  · rintro ⟨_ | r, rfl⟩
    · exact Or.inl rfl
    right
    rw [Tables.system, renamed_generator]
    cases r with
    | coeff a => exact Or.inl (Or.inr (Or.inr ⟨a,rfl⟩))
    | sumLow => exact Or.inl (Or.inl rfl)
    | sumHigh => exact Or.inl (Or.inr (Or.inl rfl))
    | momentLow i a => exact Or.inr (Or.inl ⟨i,a,Or.inl rfl⟩)
    | momentHigh i a => exact Or.inr (Or.inl ⟨i,a,Or.inr rfl⟩)
    | supportLow i k j => exact Or.inr (Or.inr (Or.inl ⟨i,k,j,Or.inl rfl⟩))
    | supportHigh i k j => exact Or.inr (Or.inr (Or.inl ⟨i,k,j,Or.inr (Or.inl rfl)⟩))
    | minor i k j S => exact Or.inr (Or.inr (Or.inl ⟨i,k,j,Or.inr (Or.inr ⟨S,rfl⟩)⟩))
    | volume k a => exact Or.inr (Or.inr (Or.inr ⟨k,a,rfl⟩))

section Programs

variable {α : Type} [Representation α] {d n s : α → ℕ}

@[fun_prop] theorem effective_simplex (hd : Effective d) (hn : Effective n) :
    Effective (fun x => simplex (d x) (n x)) := by unfold simplex; fun_prop

@[fun_prop] theorem effective_bounds (hd : Effective d) (hn : Effective n) (hs : Effective s) :
    Effective (fun x => bounds (d x) (n x) (s x)) := by unfold bounds; fun_prop

@[fun_prop] theorem effective_probes (hd : Effective d) (hn : Effective n) (hs : Effective s) :
    Effective (fun x => probes (d x) (n x) (s x)) := by unfold probes radius; fun_prop

@[fun_prop] theorem effective_tolerances (hd : Effective d) (hn : Effective n) (hs : Effective s) :
    Effective (fun x => tolerances (d x) (n x) (s x)) := by
  unfold tolerances tolerance radius
  fun_prop

@[fun_prop] theorem effective_generators (hd : Effective d) (hn : Effective n) (hs : Effective s) :
    Effective (fun x => generators (d x) (n x) (s x)) := by unfold generators; fun_prop

end Programs

end HeineShephard.Curvature.Checker
