module
public import Rigidity.Pencil

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.Homogeneous
open Module
variable {E V F : Type*} [AddCommGroup E] [Module ℝ E] [Fintype V] [Fintype F]
variable (x : V → E) (edge : V → V → Prop) (incident : F → V → Prop)
variable (normal : F → Dual ℝ E)
variable (η : ∀ f, dependencies (K := ℝ) x incident f)

/-- Corner arrays act as linear functionals on the output of the pencil. -/
def test : Dual ℝ (∀ f, Dual ℝ (dependencies (K := ℝ) x incident f)) where
  toFun d := ∑ f, d f (η f)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum]

/-- Exact first variation on a rank-one direction, regrouped by vertex. -/
theorem cornerPair (v : E) (a : bars (K := ℝ) x edge) :
    test x incident η (rows x edge incident normal (rankOne v) a) =
      ∑ i, a.val i v * ∑ f, (η f).val i * normal f v := by
  change (∑ f, ∑ i, (η f).val i * normal f (a.val i v • v)) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finset.mul_sum,mul_left_comm]

/-- Vertex balance of the corners puts their test in the full left kernel at
the rank-one limit, for every bar motion. -/
theorem cornerAnnihilates (q : E) (hn : ∀ f, normal f q = -1)
    (balance : ∀ i, ∑ f, (η f).val i = 0) (a : bars (K := ℝ) x edge) :
    test x incident η (rows x edge incident normal (rankOne q) a) = 0 := by
  rw [cornerPair]
  simp [hn,Finset.sum_neg_distrib,balance]

/-- With a negative compressed value, the derivative at this representative
cannot lie in the image of the limiting operator. -/
theorem cornerObstruction (q v w : E) (hn : ∀ f, normal f q = -1)
    (balance : ∀ i, ∑ f, (η f).val i = 0) (a : bars (K := ℝ) x edge)
    (negative : (∑ i, a.val i v * ∑ f, (η f).val i * normal f v) +
      (∑ i, a.val i w * ∑ f, (η f).val i * normal f w) < 0) :
    rows x edge incident normal (rankOne v) a + rows x edge incident normal (rankOne w) a
      ∉ LinearMap.range (rows x edge incident normal (rankOne q)) := by
  rintro ⟨b,hb⟩
  have hz := cornerAnnihilates x edge incident normal η q hn balance b
  rw [hb,map_add,cornerPair,cornerPair] at hz
  exact negative.ne hz

end ProjectiveRigidity.Homogeneous
