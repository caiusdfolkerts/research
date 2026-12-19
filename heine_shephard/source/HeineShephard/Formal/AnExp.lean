module

public import HeineShephard.Formal.Languages
public import HeineShephard.Foundations.Classification
public import PaperLib.Analysis.AnalyticOMinimality.ExponentialElimination

/-!
# Expansions by restricted analytic functions

The DeepMind language names every real constant. Thus even its empty-set
definability is already definability with real parameters. We use it only
for the o-minimal conclusion. The signature used to define the integers
without parameters is the smaller one in `Formal.Languages`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace HeineShephard

instance realExpansionField (F : Real.FunctionFamily) (A : Set ℝ) :
    FieldDefs (realExpansion F) A where
  zero := (Set.DefinableFun.fun_symbol (L := realExpansion F) (.constSym 0)).of_empty
  one := (Set.DefinableFun.fun_symbol (L := realExpansion F) (.constSym 1)).of_empty
  add := (Set.DefinableFun.fun_symbol (L := realExpansion F) .addSym).of_empty
  mul := (Set.DefinableFun.fun_symbol (L := realExpansion F) .mulSym).of_empty
  le := (relation_definable (L := realExpansion F) .leSym).mono (Set.empty_subset _)

/-- An expansion of the ordered field in which every restricted analytic
function, in every arity, is definable with parameters. -/
def DefinesAn (L : Language) [L.Structure ℝ] : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), f ∈ Real.restrictedAnalyticFamily n →
    (Set.univ : Set ℝ).DefinableFun L f

theorem anExp_definesAn : DefinesAn (realExpansion Real.anExpFamily) := by
  intro n f hf
  exact (Set.DefinableFun.fun_symbol (L := realExpansion Real.anExpFamily)
    (.familySym f (Or.inl hf))).of_empty

theorem anExp_ominimal : (realExpansion Real.anExpFamily).IsOMinimal ℝ :=
  Real.isOMinimal_anExpFamily

variable {ι : Type} {L : Language} [L.Structure ℝ]
  [FieldDefs L Set.univ]

theorem polynomial_definable (p : MvPolynomial ι ℝ) :
    (Set.univ : Set ℝ).DefinableFun L (fun x => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using L.definableFun_const ι (Set.mem_univ c)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi : (Set.univ : Set ℝ).DefinableFun L (fun x : ι → ℝ => x i) :=
      Set.DefinableFun.proj L
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hi

theorem semialgebraic_definable {s : Set (ι → ℝ)} (hs : TauCeti.IsSemialgebraic s) :
    (Set.univ : Set ℝ).Definable L s := by
  exact TauCeti.IsSemialgebraic.induction
    (motive := fun t => (Set.univ : Set ℝ).Definable L t)
    (fun p => (polynomial_definable p).ofPred_eq Set.DefinableFun.zero)
    (fun p => Set.DefinableFun.zero.lt (polynomial_definable p))
    (fun _ _ ih => ih.compl) (fun _ _ _ _ ih jh => ih.union jh) hs

theorem anExp_small {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (h : min n d ≤ 2) :
    (Set.univ : Set ℝ).Definable (realExpansion Real.anExpFamily)
      (VolumePolynomials.VolumeLocus n d) :=
  semialgebraic_definable ((semialgebraic_iff hn hd).mpr h)

end HeineShephard
