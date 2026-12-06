module

public import Diagonal.Geometry.Mesh
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! # Finite precision on the simplex of mixed entries -/

open Set Filter VolumePolynomials
open scoped BigOperators Topology

noncomputable section

namespace Diagonal.Geometry.FinitePrecision

variable {ι : Type*} [Fintype ι]

/-- Positive integer counts of total `k + card ι`. Their normalized vectors
are exactly the positive rational probability vectors at this denominator. -/
abbrev Counts (ι : Type*) [Fintype ι] (k : ℕ) :=
  {a : ι → Fin (k + Fintype.card ι + 1) //
    (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) = k + Fintype.card ι}

def centerRat {k : ℕ} (a : Counts ι k) (i : ι) : ℚ :=
  (a.val i : ℚ) / (k + Fintype.card ι)

def center {k : ℕ} (a : Counts ι k) (i : ι) : ℝ := (centerRat a i : ℝ)

theorem center_eq {k : ℕ} (a : Counts ι k) (i : ι) :
    center a i = (a.val i : ℝ) / (k + Fintype.card ι) := by
  simp [center, centerRat]

theorem center_pos {k : ℕ} (hk : 0 < k) (a : Counts ι k) (i : ι) :
    0 < center a i := by
  rw [center_eq]
  have hi : (0 : ℝ) < (a.val i : ℕ) := by exact_mod_cast a.property.1 i
  positivity

theorem center_sum {k : ℕ} (hk : 0 < k) (a : Counts ι k) :
    ∑ i, center a i = 1 := by
  have he : (∑ i, (a.val i : ℝ)) = (k : ℝ) + Fintype.card ι := by
    exact_mod_cast a.property.2
  simp only [center_eq, ← Finset.sum_div, he, div_self (by positivity : (k : ℝ) + Fintype.card ι ≠ 0)]

/-- Round each coordinate down, add one, and put the remaining integer
mass on any one coordinate. The guarantee is one-sided even at zero. -/
theorem exists_counts [Nonempty ι] {k : ℕ} (hk : 0 < k) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1) :
    ∃ a : Counts ι k, ∀ i, (k : ℝ) * u i ≤
      ((k : ℝ) + Fintype.card ι) * center a i := by
  classical
  let N := Fintype.card ι
  let f (i : ι) := ⌊(k : ℝ) * u i⌋₊
  let b (i : ι) := f i + 1
  have hfR : (∑ i, (f i : ℝ)) ≤ k := by
    calc _ ≤ ∑ i, (k : ℝ) * u i :=
           Finset.sum_le_sum (fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hu i)))
         _ = _ := by rw [← Finset.mul_sum, hs, mul_one]
  have hf : ∑ i, f i ≤ k := by exact_mod_cast hfR
  have hb : ∑ i, b i ≤ k + N := by
    simpa [b, Finset.sum_add_distrib, N] using Nat.add_le_add_right hf N
  let j := Classical.arbitrary ι
  let c (i : ι) := b i + if j = i then k+N-∑ s, b s else 0
  have hc : ∑ i, c i = k+N := by
    simp [c, Finset.sum_add_distrib, Nat.add_sub_of_le hb]
  have hcb (i) : b i ≤ c i := Nat.le_add_right _ _
  have hD (i) : c i ≤ k+N := by
    rw [← hc]
    exact Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  let a : Counts ι k := ⟨fun i => ⟨c i, Nat.lt_succ_of_le (hD i)⟩,
    fun i => (Nat.succ_pos (f i)).trans_le (hcb i), hc⟩
  refine ⟨a, fun i => ?_⟩
  rw [center_eq, mul_div_cancel₀ _ (by positivity : (k : ℝ) + Fintype.card ι ≠ 0)]
  have hi := (Nat.lt_floor_add_one ((k : ℝ) * u i)).le
  have hbc : (b i : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hcb i
  exact (by simpa [b, f] using hi : (k : ℝ) * u i ≤ b i).trans hbc

def quadratic (r x : ι → ℝ) : ℝ := ∑ i, (x i)^2 / r i

def distance (x y : ι → ℝ) : ℝ := ∑ i, |x i - y i|

private theorem rounded_energy {k : ℕ} (hk : 0 < k) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1) (a : Counts ι k)
    (ha : ∀ i, (k : ℝ)*u i ≤ ((k : ℝ)+Fintype.card ι) * center a i) :
    quadratic (center a) u ≤ 1 + (Fintype.card ι : ℝ)/k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let t := ((k : ℝ) + Fintype.card ι)/k
  have ht (i) : u i ≤ t * center a i := by
    dsimp [t]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk', mul_comm (u i)]
    exact ha i
  calc quadratic (center a) u ≤ ∑ i, t * u i := by
         apply Finset.sum_le_sum
         intro i _
         apply (div_le_iff₀ (center_pos hk a i)).2
         nlinarith [mul_le_mul_of_nonneg_right (ht i) (hu i)]
       _ = t := by rw [← Finset.mul_sum, hs, mul_one]
       _ = _ := by dsimp [t]; field_simp

private theorem distance_le_sqrt {r z : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hrs : ∑ i, r i = 1) (hzs : ∑ i, z i = 1) {δ : ℝ}
    (he : quadratic r z ≤ 1 + δ) : distance z r ≤ Real.sqrt δ := by
  have hchi : (∑ i, (z i-r i)^2/r i) = quadratic r z - 1 := by
    calc _ = ∑ i, ((z i)^2/r i - 2*z i + r i) := by
           apply Finset.sum_congr rfl
           intro i _
           field_simp [(hr i).ne']
           ring
         _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                          ← Finset.mul_sum, hzs, hrs]; unfold quadratic; ring
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun i => |z i - r i|) (f := r) (g := fun i => (z i-r i)^2/r i) Finset.univ
    (fun i _ => (hr i).le) (fun i _ => div_nonneg (sq_nonneg _) (hr i).le)
    (fun i _ => by rw [sq_abs, mul_div_cancel₀ _ (hr i).ne'])
  apply Real.le_sqrt_of_sq_le
  change (∑ i, |z i-r i|)^2 ≤ δ
  rw [hrs, one_mul, hchi] at hcs
  linarith

private theorem triangle (x r z : ι → ℝ) : distance x z ≤ distance x r + distance z r := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (abs_sub_le (x i) (r i) (z i)).trans_eq
    (by rw [abs_sub_comm (r i) (z i)])

/-- Finite sharp tests imply proximity to a point of the tested locus. -/
theorem sharp_precision [Nonempty ι] {k : ℕ} (hk : 0 < k) {S : Set (ι → ℝ)}
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (hsS : ∀ z ∈ S, ∑ i, z i = 1)
    (hpass : ∀ a : Counts ι k, ∃ z ∈ S, quadratic (center a) z ≤ quadratic (center a) u) :
    ∃ z ∈ S, distance u z ≤ 2 * Real.sqrt ((Fintype.card ι : ℝ)/k) := by
  obtain ⟨a, ha⟩ := exists_counts hk u hu hs
  obtain ⟨z, hz, he⟩ := hpass a
  have heU := rounded_energy hk hu hs a ha
  have dU := distance_le_sqrt (center_pos hk a) (center_sum hk a) hs heU
  have dZ := distance_le_sqrt (center_pos hk a) (center_sum hk a) (hsS z hz) (he.trans heU)
  exact ⟨z, hz, (triangle u (center a) z).trans (by linarith)⟩

/-- Finite mesh tests allowing the indicated multiplicative slack produce the
stated proximity bound with a point of the finite grid itself. -/
theorem mesh_precision [Nonempty ι] {k : ℕ} (hk : 0 < k) (hkN : Fintype.card ι ≤ k)
    {G : Set (ι → ℝ)} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (hsG : ∀ z ∈ G, ∑ i, z i = 1)
    (hpass : ∀ a : Counts ι k, ∃ z ∈ G, quadratic (center a) z ≤
      (1 + (Fintype.card ι : ℝ) / k) * quadratic (center a) u) :
    ∃ z ∈ G, distance u z ≤ (1 + Real.sqrt 3) * Real.sqrt ((Fintype.card ι : ℝ)/k) := by
  let δ := (Fintype.card ι : ℝ)/k
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ1 : δ ≤ 1 := (div_le_one hk').mpr (by exact_mod_cast hkN)
  obtain ⟨a, ha⟩ := exists_counts hk u hu hs
  obtain ⟨z, hz, he⟩ := hpass a
  have heU := rounded_energy hk hu hs a ha
  have heZ : quadratic (center a) z ≤ 1 + 3*δ := by
    calc quadratic (center a) z ≤ (1+δ) * (1+δ) :=
           he.trans (mul_le_mul_of_nonneg_left heU (by positivity))
         _ ≤ _ := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ1)]
  have dU := distance_le_sqrt (center_pos hk a) (center_sum hk a) hs heU
  have dZ := distance_le_sqrt (center_pos hk a) (center_sum hk a) (hsG z hz) heZ
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at dZ
  change distance u (center a) ≤ Real.sqrt δ at dU
  refine ⟨z, hz, (triangle u (center a) z).trans ?_⟩
  change _ ≤ (1 + Real.sqrt 3) * Real.sqrt δ
  linarith

/-- Actual positive rational weights entering each finite family. -/
def weights {k : ℕ} (a : Counts ι k) (i : ι) : ℚ := (centerRat a i)⁻¹

def realWeights {k : ℕ} (a : Counts ι k) (i : ι) : ℝ := (weights a i : ℝ)

theorem realWeights_pos {k : ℕ} (hk : 0 < k) (a : Counts ι k) (i : ι) :
    0 < realWeights a i := by
  simpa [realWeights, weights, center] using inv_pos.mpr (center_pos hk a i)

theorem quadratic_eq_energy {k : ℕ} (a : Counts ι k) (z : ι → ℝ) :
    quadratic (center a) z = Separation.energy (realWeights a) z := by
  simp [quadratic, Separation.energy, center, realWeights, weights, div_eq_inv_mul]

/-- Passing just the finite set of full-numerator sharp inequalities forces
the asserted distance to a normalized array of actual mixed volumes. -/
theorem geometric_sharp_precision {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 0 < k)
    {u : Coefficients n d} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (htest : ∀ a : Counts (MultiIndex n d) k,
      1 ≤ sharpConstant n d Finset.univ (realWeights a) * Separation.energy (realWeights a) u) :
    ∃ z ∈ mixedSlice n d, distance u z ≤ 2 * Real.sqrt ((Fintype.card (MultiIndex n d) : ℝ)/k) := by
  let _ := positive_labels_index_nonempty n d hn
  apply sharp_precision hk hu hs (fun _ hz => mixedSlice_sum hz)
  intro a
  obtain ⟨z, hz, hval, _⟩ := sharpConstant_attained n d hn hd Finset.univ (realWeights_pos hk a)
  have he := htest a
  rw [hval, ratio, mixedSlice_sum hz, one_pow, one_div_mul_eq_div] at he
  refine ⟨z, hz, ?_⟩
  rw [quadratic_eq_energy, quadratic_eq_energy]
  exact (one_le_div (energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one (mixedSlice_sum hz)))).mp he

/-- Grid arrays in *raw* coordinates (renormalized to sum to one), retaining the
link to a tuple of hulls of vertices from the specified grid. -/
def rawGridSlice (n d m : ℕ) : Set (Coefficients n d) :=
  {z | ∃ p ∈ ordinaryGridSlice n d m,
    z = (∑ i, fromOrdinary p i)⁻¹ • fromOrdinary p}

private theorem normalize_grid {n d m : ℕ} (hd : 0 < d) {p : Coefficients n d}
    (hp : p ∈ ordinaryGridSlice n d m) :
    0 < ∑ i, fromOrdinary p i := by
  have hp' := ordinaryGridSlice_subset n d m hd hp
  have hv : fromOrdinary p ∈ mixedLocus n d := by
    change ordinary (fromOrdinary p) ∈ VolumeLocus n d
    rw [ordinary_fromOrdinary]
    exact hp'.1
  apply sum_pos_of_nonzero (mixedLocus_nonneg hv)
  intro hz
  have h := ordinary_fromOrdinary p
  rw [hz, ordinary_zero] at h
  exact ne_zero_of_sum_one hp'.2 h.symm

theorem rawGridSlice_sum {n d m : ℕ} (hd : 0 < d) {z : Coefficients n d}
    (hz : z ∈ rawGridSlice n d m) : ∑ i, z i = 1 := by
  obtain ⟨p,hp,rfl⟩ := hz
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    inv_mul_cancel₀ (normalize_grid hd hp).ne']

private theorem grid_attains_raw {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (w : Coefficients n d) (hw : ∀ i, 0 < w i) :
    ∃ z ∈ rawGridSlice n d m, gridConstant n d m Finset.univ w = ratio Finset.univ w z := by
  obtain ⟨p, hp⟩ := ordinarySlice_nonempty n d hn
  obtain ⟨q, hq, _⟩ := ordinary_grid_round hn hd hm hp
  obtain ⟨x, hx, hmax⟩ := (GridBounds.best_isGreatest (ℓ := meshNumerator Finset.univ)
    (finite_ordinaryGridSlice n d m).isCompact ⟨q, hq⟩ (meshWeight_pos hw)
    (fun _ hy => (ordinaryGridSlice_subset n d m hd hy).2)).1
  refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
  rw [ratio_smul _ _ _ (inv_ne_zero (normalize_grid hd hx).ne')]
  rw [← ratio_ordinary, ordinary_fromOrdinary]
  exact hmax.symm

theorem geometric_mesh_precision {n d m k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hm : 0 < m) (hk : 0 < k) (hkN : Fintype.card (MultiIndex n d) ≤ k)
    {u : Coefficients n d} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (hmesh : ∀ a : Counts (MultiIndex n d) k,
      upperGridConstant hn m Finset.univ (realWeights a) ≤ (1+(Fintype.card (MultiIndex n d) : ℝ)/k) *
        gridConstant n d m Finset.univ (realWeights a))
    (htest : ∀ a : Counts (MultiIndex n d) k,
      1 ≤ upperGridConstant hn m Finset.univ (realWeights a) * Separation.energy (realWeights a) u) :
    ∃ z ∈ rawGridSlice n d m, distance u z ≤
      (1+Real.sqrt 3) * Real.sqrt ((Fintype.card (MultiIndex n d) : ℝ)/k) := by
  let _ := positive_labels_index_nonempty n d hn
  apply mesh_precision hk hkN hu hs (fun _ hz => rawGridSlice_sum hd hz)
  intro a
  obtain ⟨z, hz, hval⟩ := grid_attains_raw hn hd hm (realWeights a) (realWeights_pos hk a)
  let δ := (Fintype.card (MultiIndex n d) : ℝ)/k
  have hEU := energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one hs)
  have hEZ := energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one (rawGridSlice_sum hd hz))
  have h1 := (htest a).trans (mul_le_mul_of_nonneg_right (hmesh a) hEU.le)
  rw [hval, ratio, rawGridSlice_sum hd hz, one_pow] at h1
  have h2 : (1:ℝ) ≤ ((1+δ) * Separation.energy (realWeights a) u)/Separation.energy (realWeights a) z := by
    convert h1 using 1
    dsimp [δ]
    ring
  exact ⟨z, hz, by simpa only [quadratic_eq_energy] using (one_le_div hEZ).mp h2⟩

/-- A single mesh eventually satisfies the requisite relative precision for
every positive denominator count vector, by finiteness of the count grid. -/
theorem eventually_precision_mesh {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∀ a : Counts (MultiIndex n d) k,
      upperGridConstant hn (m+1) Finset.univ (realWeights a) ≤
        (1 + (Fintype.card (MultiIndex n d) : ℝ)/k) * gridConstant n d (m+1) Finset.univ (realWeights a) := by
  classical
  let _ := positive_labels_index_nonempty n d hn
  let δ := (Fintype.card (MultiIndex n d) : ℝ)/k
  have hδ : 0 < δ := by dsimp [δ]; positivity
  apply Filter.eventually_all.mpr
  intro a
  let H : ℝ := GridBounds.errorCoefficient (meshWeight (realWeights a))
  have hρ : Tendsto (fun m => meshRho n d (m+1)) atTop (𝓝 1) := by
    have heq : (fun m => meshRho n d (m+1)) = GridBounds.meshInflation n d := by
      funext m
      simp [meshRho, GridBounds.meshInflation]
    rw [heq]
    exact GridBounds.tendsto_meshInflation n d
  have hlim : Tendsto (fun m => (1 + H*(meshRho n d (m+1)-1))^2) atTop (𝓝 1) := by
    have Hlim : Tendsto (fun _ : ℕ => H) atTop (𝓝 H) := tendsto_const_nhds
    have oneLim : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (oneLim.add (Hlim.mul (hρ.sub oneLim))).pow 2
  filter_upwards [hlim.eventually_lt_const (show 1 < 1+δ by linarith)] with m hfac
  obtain ⟨z,hz,hval⟩ := grid_attains_raw hn hd (Nat.succ_pos m) (realWeights a) (realWeights_pos hk a)
  have hpos : 0 ≤ gridConstant n d (m+1) Finset.univ (realWeights a) := by
    rw [hval, ratio]
    exact div_nonneg (sq_nonneg _) (energy_pos (realWeights_pos hk a) (ne_zero_of_sum_one (rawGridSlice_sum hd hz))).le
  exact mul_le_mul_of_nonneg_right hfac.le hpos

end Diagonal.Geometry.FinitePrecision
