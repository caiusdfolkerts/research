module

public import HeineShephard.Planar.SharedSigns
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Stack.RootCount

/-! # Cylindrical decomposition with rational defining polynomials

We refine the Tau Ceti CAD existence theorem. Collins projection and
delineability already work with a coefficient homomorphism into ℝ.
The extra invariant here is that each cell and its projection have
rational sign descriptions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MvPolynomial TauCeti Set
namespace HeineShephard.Planar.RationalSigns

variable {n : ℕ}

theorem Controlled.stack {F : Finset (Family (Fin n))} {C : Set (Fin n → ℝ)}
    (hC : Controlled (fun x => x ∈ C))
    (D : Delineation fun (p : F) (x : C) => p.val.map (ev x.val))
    {E : Set (Fin (n+1) → ℝ)} (hE : E ∈ stackCells C D.root) :
    Controlled (fun y => y ∈ E) := by
  classical
  have hroots (x : C) : jointRoots F x.val = Finset.univ.image (fun i => D.root i x) := by
    ext a
    simp only [jointRoots, Finset.mem_biUnion, Multiset.mem_toFinset, Polynomial.mem_roots',
      Finset.mem_image, Finset.mem_univ, true_and]
    simpa only [Set.mem_range, Set.mem_ofPred_eq, Subtype.exists, exists_prop] using
      (Set.ext_iff.mp (D.range_root x) a).symm
  have tag : ∃ P : Prop × ℕ → Prop, ∀ y, y ∈ E ↔ Fin.tail y ∈ C ∧
      P (status (y 0) (jointRoots F (Fin.tail y))) := by
    rcases mem_stackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨fun s => s.1 ∧ s.2 = i.val, fun y => ?_⟩
      rw [mem_image_cylinder]
      by_cases hy : Fin.tail y ∈ C
      · simp only [hy, true_and, exists_true_left]
        rw [hroots ⟨Fin.tail y, hy⟩]
        exact mem_sectionSet_iff_mem_image_card_lt i _ (D.strictMono_root _)
      · simp [hy]
    · refine ⟨fun s => ¬s.1 ∧ s.2 = j.val, fun y => ?_⟩
      rw [mem_image_cylinder]
      by_cases hy : Fin.tail y ∈ C
      · simp only [hy, true_and, exists_true_left]
        rw [hroots ⟨Fin.tail y, hy⟩]
        exact mem_sectorSet_iff_notMem_image_card_lt j _ (D.strictMono_root _)
      · simp [hy]
  obtain ⟨P, hP⟩ := tag
  apply (hC.reindex Fin.succ).join (Controlled.cylinder F)
  intro x y hxy ht
  change (Fin.tail x ∈ C) = (Fin.tail y ∈ C) at hxy
  rw [hP, hP, hxy, ht]

/-- Lift one cylindrical decomposition and retain rational descriptions of
all cells, including their projections. -/
theorem lift_CAD (F : Finset (MvPolynomial (Fin (n+1)) ℚ))
    {D : Set (Set (Fin n → ℝ))} (hd : IsCAD n D)
    (hr : ∀ C ∈ D, Controlled (fun x => x ∈ C))
    (hi : ∀ p ∈ (F.image (finSuccEquiv ℚ n)).collinsProjection, ∀ C ∈ D,
      SignInvariant (fun x => eval₂ (algebraMap ℚ ℝ) x p) C) :
    ∃ K, IsCAD (n+1) K ∧ Set.image Fin.tail '' K = D ∧
      ∀ E ∈ K, Controlled (fun x => x ∈ E) ∧
        ∀ p ∈ F, SignInvariant (fun x => eval₂ (algebraMap ℚ ℝ) x p) E := by
  classical
  apply hd.exists_succ_of_forall_exists_stack
  intro C hC
  obtain ⟨A⟩ := nonempty_delineation_of_signInvariant_collinsProjection
    (F := F.image (finSuccEquiv ℚ n)) (φ := algebraMap ℚ ℝ) (hd.isConnected hC).isPreconnected
    fun p hp => hi p hp C hC
  exact ⟨A.count, A.root, A.isSemialgebraicStack (hd.isSemialgebraic hC),
    fun E hE => ⟨(hr C hC).stack A hE, fun p hp =>
      A.signInvariant_eval₂_of_mem_stackCells (Finset.mem_image_of_mem _ hp) hE⟩⟩

theorem rational_CAD (F : Finset (MvPolynomial (Fin n) ℚ)) :
    ∃ K, IsCAD n K ∧ (∀ E ∈ K, Controlled (fun x => x ∈ E)) ∧
      ∀ p ∈ F, ∀ E ∈ K, SignInvariant (fun x => eval₂ (algebraMap ℚ ℝ) x p) E := by
  classical
  induction n with
  | zero =>
    refine ⟨{univ}, .zero, ?_, ?_⟩
    · rintro E (rfl : E = univ)
      exact Controlled.const True
    · intro p hp E hE
      apply signInvariant_def.mpr
      intro x hx y hy
      rw [Subsingleton.elim x y]
  | succ n ih =>
    obtain ⟨D, hd, hr, hi⟩ := ih (F.image (finSuccEquiv ℚ n)).collinsProjection
    obtain ⟨K, hk, _, h⟩ := lift_CAD F hd hr hi
    exact ⟨K, hk, fun E hE => (h E hE).1, fun p hp E hE => (h E hE).2 p hp⟩

/-- Projection onto the last `n` coordinates preserves rational sign tests. -/
theorem Controlled.tail {s : Set (Fin (n+1) → ℝ)} (hs : Controlled (fun x => x ∈ s)) :
    Controlled (fun y => y ∈ Fin.tail '' s) := by
  classical
  obtain ⟨F, hF⟩ := hs
  obtain ⟨D, hd, hr, hi⟩ := rational_CAD (F.image (finSuccEquiv ℚ n)).collinsProjection
  obtain ⟨K, hk, hD, h⟩ := lift_CAD F hd hr hi
  let := hk.finite.fintype
  apply Controlled.map (Controlled.finite (u := fun x (E : K) => x ∈ Fin.tail '' E.val)
    fun E => hr _ (hD ▸ mem_image_of_mem _ E.property))
  have go (x y : Fin n → ℝ)
      (he : (fun E : K => x ∈ Fin.tail '' E.val) = fun E : K => y ∈ Fin.tail '' E.val)
      (hx : x ∈ Fin.tail '' s) : y ∈ Fin.tail '' s := by
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨E, ⟨hE, huE⟩, _⟩ := hk.isPartition.2 u
    obtain ⟨v, hvE, rfl⟩ := (congrFun he ⟨E, hE⟩).mp (mem_image_of_mem _ huE)
    exact ⟨v, (hF u v fun p hp => signInvariant_def.mp ((h E hE).2 p hp) u huE v hvE).mp hu, rfl⟩
  exact fun x y he => propext ⟨go x y he, go y x he.symm⟩

end HeineShephard.Planar.RationalSigns
