module

public import HeineShephard.Planar.Conic
public import HeineShephard.Planar.Radical
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The rank-sensitive compression in (3.5)

Keep the polarized energy on every unordered pair of basis forms and the
class of the mean in the quotient by the width. These coordinates live in a
space of dimension exactly binomial(r+1,2)+r−1. Extend the compressed
identity from basis forms to all linear forms by bilinearity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Module
namespace HeineShephard.Planar

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}

private def polar (m x : E) (f g : Module.Dual ℝ E) : ℝ :=
  f x * (g m - g x) + g x * (f m - f x)

private theorem polar_symm (m x : E) (f g : Module.Dual ℝ E) :
    polar m x f g = polar m x g f := add_comm _ _

private def aggregate (m : E) (z : Fin k → E) (w : Vec k) (f : Module.Dual ℝ E) :
    Module.Dual ℝ (Module.Dual ℝ E) :=
  ∑ u, w u • (f (z u) • (Module.Dual.eval ℝ E m - Module.Dual.eval ℝ E (z u)) +
    (f m - f (z u)) • Module.Dual.eval ℝ E (z u))

private theorem aggregate_apply (m : E) (z : Fin k → E) (w : Vec k)
    (f g : Module.Dual ℝ E) :
    aggregate m z w f g = ∑ u, w u * polar m (z u) f g := by
  simp only [aggregate, polar, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, Module.Dual.eval_apply]
  apply sum_congr rfl
  intro u _
  ring

private theorem aggregate_comm (m : E) (z : Fin k → E) (w : Vec k)
    (f g : Module.Dual ℝ E) :
    aggregate m z w f g = aggregate m z w g f := by
  rw [aggregate_apply, aggregate_apply]
  simp_rw [polar_symm m _ f g]

private theorem aggregate_ext {ι : Type*} (m : E) (z : Fin k → E) (w v : Vec k)
    (b : Basis ι ℝ (Module.Dual ℝ E))
    (h : ∀ i j, (∑ u, w u * polar m (z u) (b i) (b j)) =
      ∑ u, v u * polar m (z u) (b i) (b j)) (f g : Module.Dual ℝ E) :
    (∑ u, w u * polar m (z u) f g) = ∑ u, v u * polar m (z u) f g := by
  have hb (i : ι) : aggregate m z w (b i) = aggregate m z v (b i) := by
    apply b.ext
    intro j
    rw [aggregate_apply, aggregate_apply, h]
  have hf : aggregate m z w f = aggregate m z v f := by
    apply b.ext
    intro i
    rw [aggregate_comm m z w, hb, aggregate_comm m z v]
  rw [← aggregate_apply, ← aggregate_apply, hf]

private theorem compress_weights [FiniteDimensional ℝ E]
    (m : E) (z : Fin k → E) (w : Vec k) (c : ℝ) (hm : m ≠ 0) (hw : ∀ u, 0 ≤ w u)
    (hmean : ∑ u, w u • z u = c • m) :
    ∃ v : Vec k, ∃ a : ℝ, (∀ u, 0 ≤ v u) ∧
      (univ.filter (fun u => 0 < v u)).card ≤ N (finrank ℝ E) ∧
      (∑ u, v u • z u) = a • m ∧
      ∀ f g : Module.Dual ℝ E, (∑ u, w u * polar m (z u) f g) =
        ∑ u, v u * polar m (z u) f g := by
  classical
  let d := finrank ℝ (Module.Dual ℝ E)
  let b := Module.finBasis ℝ (Module.Dual ℝ E)
  let L := Submodule.span ℝ ({m} : Set E)
  let atom (u : Fin k) : (Sym2 (Fin d) → ℝ) × (E ⧸ L) :=
    (Sym2.lift ⟨fun i j => polar m (z u) (b i) (b j),
      fun i j => polar_symm m (z u) (b i) (b j)⟩, L.mkQ (z u))
  have hdim : finrank ℝ ((Sym2 (Fin d) → ℝ) × (E ⧸ L)) = N (finrank ℝ E) := by
    have hd : d = finrank ℝ E := Subspace.dual_finrank_eq
    have hl : finrank ℝ L = 1 := finrank_span_singleton hm
    have he := L.finrank_quotient_add_finrank
    rw [hl] at he
    rw [finrank_prod, finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, hd]
    unfold N
    omega
  obtain ⟨v, hv, hvcard, hvsum⟩ := conic_reduce atom w hw
  rw [hdim] at hvcard
  have hvmean : ∑ u, v u • z u ∈ L := by
    have hx := congrArg Prod.snd hvsum
    simp only [Prod.snd_sum, Prod.smul_snd, atom] at hx
    have hwzero : L.mkQ (∑ u, w u • z u) = 0 := by
      rw [hmean, map_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton m)),
        smul_zero]
    rw [← Submodule.Quotient.mk_eq_zero L, ← Submodule.mkQ_apply]
    simp only [map_sum, map_smul] at hwzero ⊢
    exact hx.trans hwzero
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hvmean
  refine ⟨v, a, hv, hvcard, ha.symm, aggregate_ext m z w v b ?_⟩
  intro i j
  have h := congrFun (congrArg Prod.fst hvsum.symm) s(i,j)
  simpa only [Prod.fst_sum, Prod.smul_fst, atom, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Sym2.lift_mk] using h

end

variable {n k : ℕ} {B : Mat n}

theorem States.compress (D : States B k) (hne : B ≠ 0) :
    ∃ l ≤ N B.rank, Nonempty (States B l) := by
  let m : imageSpace B := ⟨D.m, D.width_mem hne⟩
  let z (u : Fin k) : imageSpace B := ⟨D.z u, D.state_mem hne u⟩
  have hm : m ≠ 0 := by
    obtain ⟨i, hi⟩ := D.exists_width hne
    intro he
    exact hi.ne' (congrFun (congrArg Subtype.val he) i)
  have hmean : ∑ u, D.w u • z u = D.c • m := by
    apply Subtype.ext
    funext i
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, m, z] using D.mean i
  obtain ⟨v, a, hv, hvcard, hav, he⟩ := compress_weights m z D.w D.c hm
    (fun u => (D.pos u).le) hmean
  rw [finrank_imageSpace] at hvcard
  refine ⟨_, hvcard, states_of_nonnegative D.m D.z v a D.split D.nonneg hv
    (fun u _ => D.box u) (fun u t _ _ => D.inc u t) ?_ ?_⟩
  · intro i
    have h := congrFun (congrArg Subtype.val hav) i
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, m, z] using h
  · intro i j
    let e (i : Fin n) : Module.Dual ℝ (imageSpace B) :=
      (LinearMap.proj i : Form n).comp (imageSpace B).subtype
    exact (D.energy i j).trans (he (e i) (e j))

theorem States.toGram (D : States B k) (hn : 0 < n) : OrderedGram B := by
  by_cases h : B = 0
  · rw [h]
    exact orderedGram_zero hn
  obtain ⟨l, hl, ⟨D'⟩⟩ := D.compress h
  exact D'.orderedGram hn (hl.trans (N_mono (by simpa using B.rank_le_card_width)))

end HeineShephard.Planar
