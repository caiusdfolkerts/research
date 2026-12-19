module

public import HeineShephard.Planar.RationalProjection

/-! # Polynomial predicates and coordinate projection

This is a small interface to the rational-coefficient projection theorem.
It allows the matrix and vector quantifiers below to be kept in the same
order as in the geometric statement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MvPolynomial HeineShephard.Planar.RationalSigns
namespace HeineShephard.Planar.Projection

variable {σ τ ι : Type}

/-- A predicate cuts out a semialgebraic set. -/
def SA (P : (σ → ℝ) → Prop) : Prop := Controlled P

/-- A function is polynomial in the coordinates. -/
def PF (f : (σ → ℝ) → ℝ) : Prop := ∃ p : MvPolynomial σ ℚ, f = fun x => ev x p

theorem PF.coord (i : σ) : PF (fun x => x i) := ⟨X i, by simp [ev]⟩
theorem PF.zero : PF (fun _ : σ → ℝ => 0) := ⟨0, by simp⟩
theorem PF.one : PF (fun _ : σ → ℝ => 1) := ⟨1, by simp⟩
theorem PF.four : PF (fun _ : σ → ℝ => 4) := ⟨4, by simp⟩

variable {f g : (σ → ℝ) → ℝ}

theorem PF.neg (hf : PF f) : PF (fun x => -f x) := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨-p, by simp only [map_neg]⟩

theorem PF.mul (hf : PF f) (hg : PF g) : PF (fun x => f x * g x) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  exact ⟨p * q, by simp⟩

theorem PF.sub (hf : PF f) (hg : PF g) : PF (fun x => f x - g x) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  exact ⟨p - q, by simp only [map_sub]⟩

theorem PF.pow (hf : PF f) (k : ℕ) : PF (fun x => f x ^ k) := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p ^ k, by simp⟩

theorem PF.sum [Fintype ι] {u : (σ → ℝ) → ι → ℝ}
    (h : ∀ i, PF fun x => u x i) : PF (fun x => ∑ i, u x i) := by
  unfold PF at h
  choose p hp using h
  refine ⟨∑ i, p i, funext fun x => ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (hp i) x

theorem PF.prod [Fintype ι] {u : (σ → ℝ) → ι → ℝ}
    (h : ∀ i, PF fun x => u x i) : PF (fun x => ∏ i, u x i) := by
  unfold PF at h
  choose p hp using h
  refine ⟨∏ i, p i, funext fun x => ?_⟩
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => congrFun (hp i) x

theorem PF.eq (hf : PF f) (hg : PF g) : SA (fun x => f x = g x) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  apply (Controlled.zero (p-q)).map
  simp only [map_sub, sub_eq_zero]
  exact fun _ _ h => h

theorem PF.le (hf : PF f) (hg : PF g) : SA (fun x => f x ≤ g x) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  apply (Controlled.nonneg (q-p)).map
  simp only [map_sub, sub_nonneg]
  exact fun _ _ h => h

variable {P Q : (σ → ℝ) → Prop}

theorem SA.and (hp : SA P) (hq : SA Q) : SA (fun x => P x ∧ Q x) :=
  Controlled.join hp hq fun _ _ he hf => by rw [he, hf]

theorem SA.not (hp : SA P) : SA (fun x => ¬ P x) := Controlled.map hp fun _ _ he => congrArg Not he

theorem SA.const (p : Prop) : SA (fun _ : σ → ℝ => p) := Controlled.const p

theorem SA.imp (hp : SA P) (hq : SA Q) : SA (fun x => P x → Q x) := by
  simpa only [not_and, not_not] using (hp.and hq.not).not

theorem SA.all [Finite ι] {p : (σ → ℝ) → ι → Prop}
    (h : ∀ i, SA fun x => p x i) : SA (fun x => ∀ i, p x i) := by
  exact (Controlled.finite h).map fun _ _ he => congrArg (fun f : ι → Prop => ∀ i, f i) he

theorem SA.some [Finite ι] {p : (σ → ℝ) → ι → Prop}
    (h : ∀ i, SA fun x => p x i) : SA (fun x => ∃ i, p x i) := by
  exact (Controlled.finite h).map fun _ _ he => congrArg (fun f : ι → Prop => ∃ i, f i) he

variable [Finite σ]

theorem SA.existsVec [Finite τ] {p : (σ → ℝ) → (τ → ℝ) → Prop}
    (h : SA fun z : σ ⊕ τ → ℝ => p (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    SA (fun x => ∃ y, p x y) := by
  exact Controlled.project (P := p) h

theorem SA.forallVec [Finite τ] {p : (σ → ℝ) → (τ → ℝ) → Prop}
    (h : SA fun z : σ ⊕ τ → ℝ => p (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    SA (fun x => ∀ y, p x y) := by
  simpa only [not_exists, not_not] using
    (SA.existsVec (p := fun x y => ¬ p x y) h.not).not

theorem SA.existsReal {p : (σ → ℝ) → ℝ → Prop}
    (h : SA fun z : σ ⊕ Unit → ℝ => p (z ∘ Sum.inl) (z (.inr ()))) :
    SA (fun x => ∃ y, p x y) := by
  have he := SA.existsVec (p := fun x y => p x (y ())) h
  convert he using 1
  funext x
  exact propext ⟨fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩, fun ⟨y, hy⟩ => ⟨y (), hy⟩⟩

theorem SA.existsRows [Finite ι] [Finite τ] {p : (σ → ℝ) → (ι → τ → ℝ) → Prop}
    (h : SA fun z : σ ⊕ (ι × τ) → ℝ =>
      p (z ∘ Sum.inl) (fun i j => z (.inr (i, j)))) :
    SA (fun x => ∃ y, p x y) := by
  have he := SA.existsVec (p := fun x y => p x (Function.curry y)) h
  convert he using 1
  funext x
  exact propext ⟨fun ⟨y, hy⟩ => ⟨Function.uncurry y, hy⟩,
    fun ⟨y, hy⟩ => ⟨Function.curry y, hy⟩⟩

theorem SA.existsMat [Finite ι] [Finite τ] {p : (σ → ℝ) → Matrix ι τ ℝ → Prop}
    (h : SA fun z : σ ⊕ (ι × τ) → ℝ =>
      p (z ∘ Sum.inl) (Matrix.of fun i j => z (.inr (i, j)))) :
    SA (fun x => ∃ y, p x y) := by
  have he := SA.existsRows (p := fun x y => p x (Matrix.of y)) h
  convert he using 1
  funext x
  exact propext ⟨fun ⟨y, hy⟩ => ⟨(fun i j => y i j), hy⟩,
    fun ⟨y, hy⟩ => ⟨Matrix.of y, hy⟩⟩

end HeineShephard.Planar.Projection
