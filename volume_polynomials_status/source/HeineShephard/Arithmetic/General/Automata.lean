module

public import HeineShephard.Arithmetic.General.Procedure

/-!
# The general reduction in §6.1

For any fixed alphabet of s ≥ 3 symbols and m ≥ 2 states, the cubic in
2m+s+1 variables is a primitive recursive function of the rational input.
The same holds in all higher dimensions and with extra variables. We include
the translation between raw rational data and the code-level convention.
-/

@[expose] public section
noncomputable section

open Matrix MatrixMortality VolumePolynomials MixedVolume MixedVolume.CoefficientCoding
open MixedVolume.RationalPrimrec

namespace HeineShephard.Arithmetic.General.Printed

variable {s m n d : ℕ}

def higher (b k : ℕ) (e : Program s m) : RationalArray (size s m + b) (3+k) :=
  pad b (shifted ((coordinates (s := s) (m := m)).symm .I) k (algorithm e))

theorem higher_primrec (b k : ℕ) (β : MultiIndex (size s m + b) (3+k)) :
    RationalPrimrec (fun e : Program s m => higher b k e β) :=
  pad_primrec (shifted_primrec algorithm_primrec
    ((coordinates (s := s) (m := m)).symm .I) k) b β

theorem higher_iff (b k : ℕ) (e : Program s m) (h : Stochastic e) (hp : Promise e) :
    realArray (higher b k e) ∈ VolumeLocus (size s m+b) (3+k) ↔ Empty e := by
  have hf : SquarefreeAt ((coordinates (s := s) (m := m)).symm .I)
      (realArray (algorithm e)) :=
    result_squarefree _ (ready_stochastic h) ((ready_promise h).mpr hp)
  rw [higher,pad_cast,shifted_cast,section_iff b k (by norm_num) _ hf]
  exact algorithm_iff e h hp

theorem higher_emission (b k : ℕ) :
    ∃ emit : Program s m → ArrayCode (size s m+b) (3+k), Primrec emit ∧
      (∀ e, rationalDecode (emit e) = higher b k e) ∧
      ∀ e, Stochastic e → Promise e → (Realizable (emit e) ↔ Empty e) := by
  obtain ⟨emit,he,hc⟩ := output_program (higher_primrec (s := s) (m := m) b k)
  refine ⟨emit,he,hc,?_⟩
  intro e h hp
  change realArray (rationalDecode (emit e)) ∈ _ ↔ _
  rw [hc]
  exact higher_iff b k e h hp

/-- Direct emission of the exact unpadded cubic from (6.3) and (6.4). -/
theorem cubic_reduction (hs : 3 ≤ s) (hm : 2 ≤ m) :
    ∃ emit : Input s m → ArrayCode (2*m+s+1) 3, Primrec emit ∧
      ∀ e, Stochastic e → Promise e → (Realizable (emit e) ↔ Empty e) := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at ha hv
  subst s m
  obtain ⟨emit,he,_,hc⟩ := emission (s := a) (m := v)
  exact ⟨emit,he,hc⟩

theorem reduction (hs : 3 ≤ s) (hm : 2 ≤ m)
    (hn : 2*m+s+1 ≤ n) (hd : 3 ≤ d) :
    ∃ emit : Input s m → ArrayCode n d, Primrec emit ∧
      ∀ e, Stochastic e → Promise e → (Realizable (emit e) ↔ Empty e) := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at ha hv
  subst s m
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨emit,he,_,hc⟩ := higher_emission (s := a) (m := v) b k
  exact ⟨emit,he,hc⟩

/-- Expanded mathematical statement, with code coverage and correctness
for every encoding of the same rational data. The second letter is indexed
by 1 because the alphabet starts at 0. No bounds on f or θ are needed. -/
theorem rational_automata (hs : 3 ≤ s) (hm : 2 ≤ m)
    (hn : 2*m+s+1 ≤ n) (hd : 3 ≤ d) :
    ∃ emit : Input s m → ArrayCode n d, Primrec emit ∧
      ∀ (P : Fin s → Matrix (Fin m) (Fin m) ℚ) (p f : Fin m → ℚ) (θ : ℚ),
      (∀ a i j, 0 < P a i j) → (∀ a i, ∑ j, P a i j = 1) →
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      ((∃ w, θ < (p ᵥ* wordProduct P w) ⬝ᵥ f) →
        θ < p ⬝ᵥ f ∨ ∃ (a : Fin s) (w : List (Fin s)), a.val ≠ 1 ∧ θ < (p ᵥ* wordProduct P (a :: w)) ⬝ᵥ f) →
      (∃ e : Input s m, transition e = P ∧ initial e = p ∧ terminal e = f ∧ cut e = θ) ∧
      (∀ e : Input s m, transition e = P → initial e = p → terminal e = f → cut e = θ →
        (Realizable (emit e) ↔ ∀ w, (p ᵥ* wordProduct P w) ⬝ᵥ f ≤ θ)) := by
  obtain ⟨emit,he,hc⟩ := reduction hs hm hn hd
  refine ⟨emit,he,?_⟩
  intro P p f θ h1 h2 h3 h4 hp
  refine ⟨coverage _ _ _ _,?_⟩
  intro e hP hi hf hθ
  subst P p f θ
  apply hc _ ⟨h1,h2,h3,h4⟩
  simpa [Promise,Accept,value] using hp

end HeineShephard.Arithmetic.General.Printed
