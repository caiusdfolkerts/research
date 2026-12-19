module

public import HeineShephard.Planar.Products

/-! # Closedness and index-preserving scalar perturbations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter Topology
namespace HeineShephard.Planar

variable {n : ℕ} {B : Mat n}

theorem Realized.of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {A : α → Mat n}
    (hlim : Tendsto A l (𝓝 B)) (ha : ∀ᶠ x in l, Realized (A x)) : Realized B := by
  have h : ∀ᶠ x in l, ∃ s t, Nonempty (Boundary (A x) s t) := by
    filter_upwards [ha] with x hx
    obtain ⟨K,hK⟩ := hx
    rw [← hK]
    exact mixedMatrix_boundary K
  obtain ⟨_, _, ⟨P⟩⟩ := boundary_of_tendsto hlim h
  obtain ⟨K, _, hK⟩ := P.realize
  exact ⟨K,hK⟩

theorem IndexOne.shift (hb : B.IsHermitian) (hi : IndexOne B) {s : ℝ}
    (hs : ∀ i, hb.eigenvalues i + s ≠ 0 ∧ (0 < hb.eigenvalues i + s → 0 < hb.eigenvalues i)) :
    IndexOne (B + s • 1) ∧ (B + s • 1).det ≠ 0 := by
  let U : Mat n := hb.eigenvectorUnitary
  let d : Vec n := fun i => hb.eigenvalues i + s
  have hu : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, U] using Unitary.coe_mul_star_self hb.eigenvectorUnitary
  have hspec : U * Matrix.diagonal hb.eigenvalues * Uᵀ = B := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U] using
      hb.spectral_theorem.symm
  have hdiag : Matrix.diagonal d = Matrix.diagonal hb.eigenvalues + s • (1 : Mat n) := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [d]
    · simp [he]
  have he : U * Matrix.diagonal d * Uᵀ = B + s • 1 := by
    rw [hdiag, mul_add, add_mul, hspec, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu]
  have hd : IndexOne (Matrix.diagonal d) := by
    rw [IndexOne.diagonal]
    refine le_trans (card_le_card ?_) ((IndexOne.iff_eigenvalues hb).mp hi)
    intro i h
    exact mem_filter.mpr ⟨mem_univ _, (hs i).2 (mem_filter.mp h).2⟩
  constructor
  · have hh := hd.congr Uᵀ
    rwa [transpose_transpose, he] at hh
  · have hu' : U.det * Uᵀ.det = 1 := by rw [← det_mul, hu, det_one]
    rw [← he, det_mul, det_mul, mul_right_comm, hu', one_mul, det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => (hs i).1

theorem eventually_indexOne_shift (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : B.det = 0 → ∀ i, 0 < B i i) :
    ∃ c : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), let A := B + (c*ε) • 1
      A.IsSymm ∧ Nonnegative A ∧ IndexOne A ∧ A.det ≠ 0 ∧ ∀ i, 0 < A i i := by
  classical
  let c : ℝ := if B.det = 0 then -1 else 1
  let h := Matrix.isHermitian_iff_isSymm.mpr hb
  have he (i) : ∀ᶠ ε in 𝓝[>] (0:ℝ), h.eigenvalues i + c*ε ≠ 0 ∧
      (0 < h.eigenvalues i + c*ε → 0 < h.eigenvalues i) := by
    rcases lt_trichotomy (h.eigenvalues i) 0 with hneg | hz | hpos
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr hneg)),
        self_mem_nhdsWithin] with ε hε hε'
      change ε < -h.eigenvalues i at hε
      change 0 < ε at hε'
      have hh : h.eigenvalues i + c*ε < 0 := by unfold c; split <;> linarith
      exact ⟨hh.ne, fun hh' => False.elim (hh'.not_ge hh.le)⟩
    · have hd : B.det = 0 := by rw [← eigen_prod h]; exact prod_eq_zero (mem_univ _) hz
      filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      simp [c, hd, hz, hε.ne', hε.not_gt]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos),
        self_mem_nhdsWithin] with ε hε hε'
      change ε < h.eigenvalues i at hε
      change 0 < ε at hε'
      have hh : 0 < h.eigenvalues i + c*ε := by unfold c; split <;> linarith
      exact ⟨hh.ne', fun _ => hpos⟩
  have hdiag (i) : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < (B + (c*ε) • 1) i i := by
    by_cases hd : B.det = 0
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hp hd i))] with ε hε
      change ε < B i i at hε
      simp [c, hd]
      linarith
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      simpa [c, hd] using add_pos_of_nonneg_of_pos (hn i i) hε
  refine ⟨c, ?_⟩
  filter_upwards [eventually_all.mpr he, eventually_all.mpr hdiag] with ε hs hd
  obtain ⟨hi', hne⟩ := hi.shift h hs
  refine ⟨?_, ?_, hi', hne, hd⟩
  · simp [Matrix.IsSymm, hb.eq]
  · intro i j
    by_cases hij : i = j
    · subst j
      exact (hd i).le
    · simpa [Matrix.one_apply, hij] using hn i j

end HeineShephard.Planar
