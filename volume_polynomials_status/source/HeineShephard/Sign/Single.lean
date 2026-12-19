module

public import HeineShephard.Sign.Rational

/-! # One-word determinants via the empty second tape

The empty word has weight one on the auxiliary tape. This reduces a
single sum to the same nonsingular finite system, without dividing by
a mass that could vanish.
-/

@[expose] public section
noncomputable section
open HeineShephard.Arithmetic.General

namespace HeineShephard.Sign

def emptyTape (s : ℕ) : Weights s Unit where
  weight := fun _ w => if w = [] then 1 else 0
  endVec := fun _ => 1
  step := fun _ => 0
  base := by simp
  recur := by simp
  finite := by
    intro _
    simpa [eq_comm] using (hasSum_ite_eq ([] : Word s) (1 : ℝ)).summable
  budget := by intros; norm_num

namespace Source

variable {s m : ℕ} (D : Source s m)

theorem single_signed (A B : ℤ) (i : State m × Bool) :
    HasSum (fun w : Word s => (sign ((A : ℝ) + B * slope w) : ℝ) * D.vector i w)
      (evaluate B 0 D.model (emptyTape s) A i () : ℝ) := by
  rw [evaluate_eq]
  let z : Index B 0 (State m × Bool) Unit := ((i,()),true,true,clip B 0 A)
  let f := term B 0 D.model (emptyTape s) z
  let embed := fun u : Word s => (u, ([] : Word s))
  have hi : Function.Injective embed := fun _ _ h => congrArg Prod.fst h
  have hf : ∀ p ∉ Set.range embed, f p = 0 := by
    rintro ⟨u,v⟩ hn
    have hv : v ≠ [] := fun he => hn ⟨u, by simp [embed,he]⟩
    simp [f,term,z,emptyTape,hv]
  have hs : HasSum f (value B 0 D.model (emptyTape s) z) :=
    has_value B 0 D.model (emptyTape s) z
  have h := (hi.hasSum_iff hf).mpr hs
  simp only [f,Function.comp_def,embed,term,z,value,Weights.read_true,clip_correct] at h
  simpa [query,model,emptyTape] using h

/-- The rational coefficient for a determinant with one free word. -/
def single (A B : ℤ) (i : State m) : ℚ :=
  A * evaluate B 0 D.model (emptyTape s) A (i,false) () +
  B * evaluate B 0 D.model (emptyTape s) A (i,true) ()

theorem single_abs (A B : ℤ) (i : State m) :
    HasSum (fun w : Word s => |(A : ℝ) + B * slope w| * D.mass i w)
      (D.single A B i : ℝ) := by
  have h := ((D.single_signed A B (i,false)).mul_left (A : ℝ)).add
    ((D.single_signed A B (i,true)).mul_left (B : ℝ))
  simp only [single,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]
  apply h.congr_fun
  intro w
  simp only [vector,ite_true,Bool.false_eq_true,ite_false]
  rw [← sign_times]
  ring

theorem rational_single (A B : ℚ) (i : State m) :
    ∃ z : ℚ, HasSum (fun w : Word s => |(A : ℝ) + B * slope w| * D.mass i w) (z : ℝ) := by
  obtain ⟨k,a,b,c,hk,ha,hb,_⟩ := clear A B 0
  refine ⟨D.single a b i / k, ?_⟩
  rw [Rat.cast_div,Rat.cast_natCast]
  apply ((D.single_abs a b i).div_const (k : ℝ)).congr_fun
  intro w
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [ha,hb, show (k : ℝ) * A + k * B * slope w = k * ((A : ℝ) + B * slope w)
    by ring, abs_mul, abs_of_pos hk']
  field_simp

theorem rational_mass (i : State m) :
    ∃ z : ℚ, HasSum (D.mass i) (z : ℝ) := by
  exact ⟨D.single 1 0 i, by simpa using D.single_abs 1 0 i⟩

end Source

end HeineShephard.Sign

