module

public import HeineShephard.Curvature.CompilerCorrect

/-!
# Direct enumeration by the identities in (4.9)

Generate all inequalities of a level, then check the proposed rational
margin and the proposed lists of square factors by coefficient comparison.
All four inputs to the ball problem are variable. This proof of recursive
enumerability uses the same code convention as the independent net test.
-/

@[expose] public section

namespace HeineShephard.Curvature.Checker

open MixedVolume.Represented MvPolynomial VolumePolynomials

abbrev Trial := ℕ × Witness
abbrev Problem := ℕ × ℕ × Poly

def test (n d : ℕ) (P : Poly) (t : Trial) : Bool :=
  verify (compile n d t.1) P t.2

theorem test_effective {α : Type} [Representation α]
    {n d : α → ℕ} {P : α → Poly} {t : α → Trial}
    (hn : Effective n) (hd : Effective d) (hp : Effective P) (ht : Effective t) :
    EffectivePred (fun x => test (n x) (d x) (P x) (t x) = true) :=
  verifier_primitive.effective.comp
    (((effective_compile hn hd (Effective.fst.comp ht)).pair hp).pair (Effective.snd.comp ht))

theorem test_re : REPred (fun c : Code Problem =>
    let p := decode c
    ∃ t, test p.1 p.2.1 p.2.2 t = true) :=
  effective_exists_re (P := fun x : Problem × Trial =>
    test x.1.1 x.1.2.1 x.1.2.2 x.2 = true)
    (test_effective (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

theorem test_certificate {n d : ℕ} (hd : 0 < d) {p : MvPolynomial (MultiIndex n d) ℚ}
    {P : Poly} (hp : denote P = rename cLabel p) :
    (∃ t, test n d P t = true) ↔ CurvatureCertificate p := by
  rw [← compiled_certificate_iff hd hp]
  exact ⟨fun ⟨t,h⟩ => ⟨t.1,t.2,h⟩, fun ⟨s,w,h⟩ => ⟨(s,w),h⟩⟩

theorem test_positivity {n d : ℕ} (hd : 0 < d) {p : MvPolynomial (MultiIndex n d) ℚ}
    {P : Poly} (hp : denote P = rename cLabel p) :
    (∃ t, test n d P t = true) ↔
      ∀ c ∈ Normalized n d, 0 < eval₂ (algebraMap ℚ ℝ) c p :=
  (test_certificate hd hp).trans (curvature_certificate_iff hd p)

def ballTarget (n d : ℕ) (a : List ℚ) (r : ℚ) : Poly :=
  minus (total (Data.indices n d) fun w =>
    square (minus (atom (coeffName w)) (const (Data.coordinate d a w)))) (const (r ^ 2))

@[fun_prop] theorem effective_ballTarget {α : Type} [Representation α]
    {n d : α → ℕ} {a : α → List ℚ} {r : α → ℚ}
    (hn : Effective n) (hd : Effective d) (ha : Effective a) (hr : Effective r) :
    Effective (fun x => ballTarget (n x) (d x) (a x) (r x)) := by unfold ballTarget; fun_prop

theorem denote_ballTarget (n d : ℕ) (a : List ℚ) (r : ℚ) :
    denote (ballTarget n d a r) = rename cLabel (ballPolynomial (Uniform.coefficients n d a) r) := by
  simp only [ballTarget, denote_minus, denote_total, Data.sum_indices, denote_square, denote_const,
    denote_atom, Data.coordinate_multi, ballPolynomial, map_sub, map_sum, map_pow, rename_X, rename_C]
  rfl

def CheckBall (x : Uniform.Datum × Trial) : Prop :=
  0 < x.1.1 ∧ 0 < x.1.2.1 ∧ 0 < x.1.2.2.2 ∧
    test x.1.1 x.1.2.1 (ballTarget x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) x.2 = true

instance : DecidablePred CheckBall := by intro x; unfold CheckBall; infer_instance

theorem checkBall_effective : EffectivePred CheckBall := by
  have hn : PrimitivePred (fun p : Uniform.Datum × Trial => 0 < p.1.1) := by fun_prop
  have hd : PrimitivePred (fun p : Uniform.Datum × Trial => 0 < p.1.2.1) := by fun_prop
  have hr : PrimitivePred (fun p : Uniform.Datum × Trial => 0 < p.1.2.2.2) := by fun_prop
  exact hn.effective.and (hd.effective.and (hr.effective.and
    (test_effective (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))))

theorem checkBall_iff (n d : ℕ) (a : List ℚ) (r : ℚ) :
    (∃ t, CheckBall ((n,d,a,r),t)) ↔
      0 < n ∧ 0 < d ∧ ExteriorBall (Uniform.coefficients n d a) r := by
  by_cases hd : 0 < d
  · simp only [CheckBall, exists_and_left, test_certificate hd (denote_ballTarget n d a r),
      certified_ball_iff hd]
  · simp [CheckBall, hd]

/-- Theorem 3. Enumerate levels, margins and rational sums of squares
directly, verifying (4.9) by comparing coefficients. -/
theorem exterior_balls_re : REPred Uniform.InFamily := by
  have h : REPred (fun c : Uniform.BallCode => ∃ t,
      CheckBall (decode (α := Uniform.Datum) c,t)) := effective_exists_re checkBall_effective
  apply h.of_eq
  rintro ⟨n, d, l, t⟩
  exact checkBall_iff n d _ _

end HeineShephard.Curvature.Checker
