module
public import Rigidity.PolarCriterion

@[expose] public section
noncomputable section
namespace ProjectiveRigidity.PolarCertificate
open scoped RealInnerProductSpace
variable {d : ℕ} {V I F : Type*} [Fintype V] [Fintype I]
  {p : I → Space d} {a : F → Space d} {edge : I → I → Prop} {inc : F → I → Prop}
  (C : PolarCertificate p a edge inc) (e : V ≃ I)

def pull (i j : V) := C.M (e i) (e j)

theorem pull_action (u : V → Space d) (i : V) :
    stressAction (C.pull e) u i = stressAction C.M (u ∘ e.symm) (e i) := by
  unfold stressAction pull
  rw [← e.sum_comp (fun j => C.M (e i) j • (u ∘ e.symm) j)]
  simp

theorem pull_balance (z : V → ℝ) :
    balanced (C.pull e) z ↔ balanced C.M (z ∘ e.symm) := by
  unfold balanced pull
  rw [← e.sum_comp (fun i => (∑ j, C.M i j) * (z ∘ e.symm) i)]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,e.sum_comp]

theorem pull_energy (z : V → ℝ) :
    energy (C.pull e) z = energy C.M (z ∘ e.symm) := by
  unfold energy pull
  rw [← e.sum_comp (fun i => (∑ j, C.M i j * (z ∘ e.symm) j) * (z ∘ e.symm) i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp (fun j => C.M (e i) j * (z ∘ e.symm) j)]
  simp

/-- Transport the certificate along a vertex relabelling. Additional
bar equations on the target can only restrict the tested motions. -/
def reindex (p' : V → Space d) (edge' : V → V → Prop) (inc' : F → V → Prop)
    (hp : ∀ i, p (e i) = p' i) (he : ∀ i j, edge (e i) (e j) → edge' i j)
    (hi : ∀ f i, inc f (e i) ↔ inc' f i) :
    PolarCertificate p' a edge' inc' := by
  have rep (i : I) : p' (e.symm i) = p i := by rw [← hp,e.apply_symm_apply]
  have lift (u : V → Space d) (h : BarField p' u edge') : BarField p (u ∘ e.symm) edge := by
    intro i j hij
    have eij := he (e.symm i) (e.symm j) (by simpa using hij)
    simpa only [rep,Function.comp_apply] using h _ _ eij
  have linear (z : F → V → ℝ) (hz : FacetLinear p' inc' z) :
      FacetLinear p inc (fun f i => z f (e.symm i)) := by
    intro f
    obtain ⟨y,hy⟩ := hz f
    exact ⟨y,fun i h => by dsimp only; rw [hy (e.symm i) ((hi f (e.symm i)).mp (by simpa using h)),rep]⟩
  refine ⟨C.pull e,(fun i j => C.symm _ _),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j h
    exact (C.support _ _ h).imp (fun eq => e.injective eq) (he _ _)
  · intro i
    rw [pull_action,show p' ∘ e.symm = p from funext rep,C.equilibrium]
  · intro z hz
    rw [pull_energy]
    exact C.nonpositive _ ((C.pull_balance e z).mp hz)
  · intro z hz eq
    rw [pull_energy] at eq
    obtain ⟨t,ht⟩ := C.radical _ ((C.pull_balance e z).mp hz) eq
    exact ⟨t,fun i => by simpa [hp] using ht (e i)⟩
  · intro i x hx
    apply C.star_span (e i)
    intro j hj
    obtain ⟨k,rfl⟩ := e.surjective j
    rw [hp]
    exact hx k (hj.imp (fun eq => e.injective eq) (he _ _))
  · intro f i h
    rw [← hp]
    exact C.plane _ _ ((hi _ _).mpr h)
  · intro u hu hz
    rw [pull_energy,show (fun i => ⟪p' i,u i⟫) ∘ e.symm =
      (fun i => ⟪p i,(u ∘ e.symm) i⟫) by funext i; simp only [Function.comp_apply,rep]]
    apply C.radial _ (lift u hu)
    simpa only [rep,Function.comp_apply] using linear _ hz
  · intro u hu q β hz
    have cone : ConeField p (u ∘ e.symm) edge := ⟨lift u hu.1,fun i => by
      simpa only [rep,Function.comp_apply] using hu.2 (e.symm i)⟩
    have work := C.angular _ cone (q ∘ e.symm) (β ∘ e.symm) (linear _ hz)
    rw [← e.sum_comp (fun i => ⟪stressAction C.M (u ∘ e.symm) i,(q ∘ e.symm) i⟫)] at work
    simpa only [pull_action,Function.comp_apply,Equiv.symm_apply_apply] using work

end ProjectiveRigidity.PolarCertificate
