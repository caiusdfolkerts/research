module

public import HeineShephard.Arithmetic.CubicBodies
public import HeineShephard.Arithmetic.Projection

/-!
# The reference-segment cubic table

The two planar groups have one variable each per state. A reference
variable with numerical label a is intended to be the segment in
direction (-a,-q,1), while I is in direction (0,-1,1). The entire
construction also covers the four-variable section with q equal to one.
-/

@[expose] public section
noncomputable section

namespace HeineShephard.Arithmetic

inductive Label (σ τ : Type)
  | B : σ → Label σ τ
  | C : σ → Label σ τ
  | S : τ → Label σ τ
  | I : Label σ τ
  deriving DecidableEq

namespace Label

variable {σ τ : Type}

def split : Label σ τ ≃ (σ ⊕ σ ⊕ Option τ) where
  toFun
    | .B i => .inl i
    | .C i => .inr (.inl i)
    | .S a => .inr (.inr (some a))
    | .I => .inr (.inr none)
  invFun
    | .inl i => .B i
    | .inr (.inl i) => .C i
    | .inr (.inr (some a)) => .S a
    | .inr (.inr none) => .I
  left_inv x := by cases x <;> rfl
  right_inv := by rintro (i|i|(_|a)) <;> rfl

instance [Fintype σ] [Fintype τ] : Fintype (Label σ τ) :=
  Fintype.ofEquiv _ split.symm

theorem card [Fintype σ] [Fintype τ] :
    Fintype.card (Label σ τ) = 2 * Fintype.card σ + Fintype.card τ + 1 := by
  rw [Fintype.card_congr split, Fintype.card_sum, Fintype.card_sum, Fintype.card_option]
  omega

end Label

structure Diagram (σ τ R : Type) where
  q : R
  label : τ → R
  height : σ → R
  mix : σ → σ → R
  breadth : τ → σ → R
  cross : σ → τ → σ → R

namespace Diagram

variable {σ τ R : Type} [Field R] [LinearOrder R]

/-- The entries are six times the ordinary three-dimensional mixed
volumes, so an entry with two equal labels contributes half its value to
the corresponding monomial. -/
def table (D : Diagram σ τ R) : Table (Label σ τ) R
  | .B _, .B _, .B _ => 0
  | .B i, .B j, .C k => D.mix i j * D.height k
  | .B i, .B j, .S _ => D.q * D.mix i j
  | .B i, .B j, .I => D.mix i j
  | .B i, .C k, .B j => D.mix i j * D.height k
  | .B i, .C j, .C k => D.mix j k * D.height i
  | .B i, .C j, .S a => D.cross j a i
  | .B i, .C j, .I => D.mix i j
  | .B i, .S _, .B j => D.q * D.mix i j
  | .B i, .S a, .C j => D.cross j a i
  | .B i, .S a, .S b => |D.label a - D.label b| * (D.q * D.height i)
  | .B i, .S a, .I => D.breadth a i
  | .B i, .I, .B j => D.mix i j
  | .B i, .I, .C j => D.mix i j
  | .B i, .I, .S a => D.breadth a i
  | .B _, .I, .I => 0
  | .C k, .B i, .B j => D.mix i j * D.height k
  | .C j, .B i, .C k => D.mix j k * D.height i
  | .C j, .B i, .S a => D.cross j a i
  | .C j, .B i, .I => D.mix i j
  | .C j, .C k, .B i => D.mix j k * D.height i
  | .C _, .C _, .C _ => 0
  | .C i, .C j, .S _ => D.mix i j
  | .C i, .C j, .I => D.mix i j
  | .C j, .S a, .B i => D.cross j a i
  | .C i, .S _, .C j => D.mix i j
  | .C i, .S a, .S b => |D.label a - D.label b| * D.height i
  | .C i, .S a, .I => D.breadth a i
  | .C j, .I, .B i => D.mix i j
  | .C i, .I, .C j => D.mix i j
  | .C i, .I, .S a => D.breadth a i
  | .C _, .I, .I => 0
  | .S _, .B i, .B j => D.q * D.mix i j
  | .S a, .B i, .C j => D.cross j a i
  | .S a, .B i, .S b => |D.label a - D.label b| * (D.q * D.height i)
  | .S a, .B i, .I => D.breadth a i
  | .S a, .C j, .B i => D.cross j a i
  | .S _, .C i, .C j => D.mix i j
  | .S a, .C i, .S b => |D.label a - D.label b| * D.height i
  | .S a, .C i, .I => D.breadth a i
  | .S a, .S b, .B i => |D.label a - D.label b| * (D.q * D.height i)
  | .S a, .S b, .C i => |D.label a - D.label b| * D.height i
  | .S _, .S _, .S _ => 0
  | .S a, .S b, .I => (D.q - 1) * |D.label a - D.label b|
  | .S a, .I, .B i => D.breadth a i
  | .S a, .I, .C i => D.breadth a i
  | .S a, .I, .S b => (D.q - 1) * |D.label a - D.label b|
  | .S _, .I, .I => 0
  | .I, .B i, .B j => D.mix i j
  | .I, .B i, .C j => D.mix i j
  | .I, .B i, .S a => D.breadth a i
  | .I, .B _, .I => 0
  | .I, .C j, .B i => D.mix i j
  | .I, .C i, .C j => D.mix i j
  | .I, .C i, .S a => D.breadth a i
  | .I, .C _, .I => 0
  | .I, .S a, .B i => D.breadth a i
  | .I, .S a, .C i => D.breadth a i
  | .I, .S a, .S b => (D.q - 1) * |D.label a - D.label b|
  | .I, .S _, .I => 0
  | .I, .I, .B _ => 0
  | .I, .I, .C _ => 0
  | .I, .I, .S _ => 0
  | .I, .I, .I => 0

theorem symmetric {D : Diagram σ τ R} (hm : ∀ i j, D.mix i j = D.mix j i) :
    TableSymm D.table := by
  constructor <;> intro i j k <;> cases i <;> cases j <;> cases k <;>
    simp only [table,hm,abs_sub_comm]

theorem repeated_I (D : Diagram σ τ R) (j : Label σ τ) : D.table .I .I j = 0 := by
  cases j <;> rfl



theorem repeated_S [IsStrictOrderedRing R] (D : Diagram σ τ R) (a : τ) (j : Label σ τ) :
    D.table (.S a) (.S a) j = 0 := by
  cases j <;> simp [table]

theorem squarefree {D : Diagram σ τ R} (hm : ∀ i j, D.mix i j = D.mix j i)
    {n : ℕ} (u : Fin n ≃ Label σ τ) :
    SquarefreeAt (u.symm .I) (cubic u D.table) :=
  cubic_squarefree (symmetric hm) D.repeated_I

end Diagram

end HeineShephard.Arithmetic
