module

public import HeineShephard.Sign.Weighted

/-!
# Splitting the signed double series by the first input symbols

The map recording the two optional heads and the two suffixes is injective.
Outside its range one of the padding flags forces the weight to vanish. This
gives an exact decomposition, including the pair of empty words once.
-/

@[expose] public section
noncomputable section
open HeineShephard.Arithmetic.General

namespace HeineShephard.Sign

variable {s : ℕ}

abbrev Pair (s : ℕ) := Word s × Word s
abbrev Label (s : ℕ) := Tape s × Tape s

def address (p : Pair s) : Label s × Pair s :=
  ((p.1.head?,p.2.head?),p.1.tail,p.2.tail)

def restore (c : Label s) (p : Pair s) : Pair s := (push c.1 p.1,push c.2 p.2)

theorem address_inj : Function.Injective (address (s := s)) := by
  apply Function.LeftInverse.injective (g := fun c => restore c.1 c.2)
  rintro ⟨_ | ⟨a,u⟩, _ | ⟨b,v⟩⟩ <;> rfl

theorem address_restore (c : Label s) (p : Pair s)
    (h : c.1 = none → p.1 = []) (k : c.2 = none → p.2 = []) :
    address (restore c p) = (c,p) := by
  rcases c with ⟨_ | a,_ | b⟩ <;> rcases p with ⟨u,v⟩ <;>
    simp_all [address,restore,push]

variable {ι κ : Type} [Fintype ι] [Fintype κ] (B C : ℤ)

abbrev Control := Bool × Bool × Register B C
abbrev Index (ι κ : Type) := (ι × κ) × Control B C

def next (x : Control B C) (c : Label s) : Control B C :=
  (c.1.isSome, c.2.isSome, advance B C x.2.2 c.1 c.2)

variable (U : Weights s ι) (V : Weights s κ)

def term (z : Index B C ι κ) (p : Pair s) : ℝ :=
  (sign (query B C z.2.2.2 p.1 p.2) : ℝ) *
    (U.read z.2.1 z.1.1 p.1 * V.read z.2.2.1 z.1.2 p.2)

def value (z : Index B C ι κ) := ∑' p, term B C U V z p

theorem has_value (z : Index B C ι κ) : HasSum (term B C U V z) (value B C U V z) := by
  apply Summable.hasSum
  refine ((U.summable z.2.1 z.1.1).norm.mul_norm
    (V.summable z.2.2.1 z.1.2).norm).of_norm_bounded ?_
  intro p
  simp only [term, Real.norm_eq_abs, abs_mul, sign_abs, one_mul, le_refl]

variable [DecidableEq ι] [DecidableEq κ]

def branch (z : Index B C ι κ) (c : Label s) (p : Pair s) : ℝ :=
  (sign (query B C (next B C z.2 c).2.2 p.1 p.2) : ℝ) *
    (U.shifted z.2.1 z.1.1 c.1 p.1 * V.shifted z.2.2.1 z.1.2 c.2 p.2)

theorem branch_ok (z : Index B C ι κ) (c : Label s) (p : Pair s)
    (hu : c.1 = none → p.1 = []) (hv : c.2 = none → p.2 = []) :
    branch B C U V z c p = term B C U V z (restore c p) := by
  unfold term branch
  rw [U.shifted_push _ _ _ _ hu, V.shifted_push _ _ _ _ hv]
  simp only [next, restore, advance_correct B C _ _ _ _ _ hu hv]

theorem split_series (z : Index B C ι κ) :
    value B C U V z = ∑ c, ∑' p, branch B C U V z c p := by
  let f := fun x : Label s × Pair s => branch B C U V z x.1 x.2
  have hf : ∀ x ∉ Set.range (address (s := s)), f x = 0 := by
    rintro ⟨c,p⟩ h
    by_contra hn
    apply h
    have hh := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
      (show branch B C U V z c p ≠ 0 from hn)).2)
    exact ⟨restore c p, address_restore c p (U.shifted_nonzero _ _ _ _ hh.1)
      (V.shifted_nonzero _ _ _ _ hh.2)⟩
  have ht : f ∘ address = term B C U V z := by
    funext p
    change branch B C U V z (address p).1 (address p).2 = _
    rw [branch_ok]
    · rcases p with ⟨_ | ⟨a,u⟩, _ | ⟨b,v⟩⟩ <;> rfl
    · simp [address]
      exact fun h => by simp [h]
    · simp [address]
      exact fun h => by simp [h]
  have hs : HasSum f (value B C U V z) :=
    (address_inj.hasSum_iff hf).mp (by rw [ht]; exact has_value B C U V z)
  rw [← hs.tsum_eq,hs.summable.tsum_prod,tsum_fintype]

end HeineShephard.Sign
