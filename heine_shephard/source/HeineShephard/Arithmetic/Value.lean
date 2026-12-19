module

public import HeineShephard.Arithmetic.Transitions

/-! The height-one geometric problem has an actual minimum at each
positive price. We identify the minimizing part of the cubic section
and bound the area of every minimizer on the relevant interval. -/

@[expose] public section
noncomputable section
open Set

namespace HeineShephard.Arithmetic.Shear

variable {m k n : ℕ} {l A V : ℝ} {u : Vertices} {K : K2}

theorem exists_optimal (hl : 0 < l) : ∃ n u, Optimal n l u := by
  rcases le_total l 1 with hu|hu
  · obtain ⟨n,hn,h₁,h₂⟩ := select_phase hl hu
    exact ⟨_,_,phase_optimal hn h₁.le h₂⟩
  · have hp := profile_path (show 0 < 1 by decide) (angle_pos (by decide : 0 < 1)) le_rfl
    exact ⟨_,_,singleton_optimal hp hu⟩

theorem g_minimum (hl : 0 < l) :
    IsLeast (cost l '' {K | ht K = 1}) (g l) := by
  obtain ⟨n,u,ho⟩ := exists_optimal hl
  obtain ⟨P,hp,ha,hv⟩ := ho.toPath.zonogon
  rw [ho.value hl]
  refine ⟨⟨P,hp,?_⟩,?_⟩
  · rw [cost,ha,hv,score]
    ring
  · rintro _ ⟨Q,hq,rfl⟩
    exact ho.body_bound hl hq

theorem g_le_cost (hl : 0 < l) (hh : ht K = 1) : g l ≤ cost l K :=
  (g_minimum hl).2 (mem_image_of_mem _ hh)

theorem g_concave : ConcaveOn ℝ (Ioi 0) g := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb he
  have hp : 0 < a*x+b*y := (convex_Ioi (𝕜 := ℝ) 0) hx hy ha hb he
  obtain ⟨P,hP,heq⟩ := (g_minimum hp).1
  have hu := mul_le_mul_of_nonneg_left (g_le_cost (mem_Ioi.mp hx) hP) ha
  have hv := mul_le_mul_of_nonneg_left (g_le_cost (mem_Ioi.mp hy) hP) hb
  simp only [smul_eq_mul,← heq]
  unfold cost at *
  linarith only [hu,hv,congrArg (fun t => t*(mixed P - Arithmetic.area P)) he]

theorem all_minimizer_areas (hl : 0 < l) (hu : l < 1/4) (hh : ht K = 1)
    (he : cost l K = g l) : 19/36 ≤ Arithmetic.area K := by
  have h₁ := g_le_cost (by norm_num : (0:ℝ)<1/4) hh
  rw [baseline_optimal.value (by norm_num)] at h₁
  obtain ⟨n,u,ho⟩ := exists_optimal hl
  have h₂ := ho.lower 4 baseline baseline_path
  rw [← ho.value hl,← he] at h₂
  rw [score,baseline_area,cost] at h₁
  rw [score,baseline_area,cost] at h₂
  by_contra! h
  linarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr h)]

theorem g_attained (hl : 0 < l) (hu : l < 1/4) (m k : ℕ) :
    ∃ A V, attains m k l A V ∧ V - A + l*A = g l := by
  obtain ⟨n,u,ho⟩ := exists_optimal hl
  obtain ⟨V,hv,he⟩ := ho.attain hl hu m k
  exact ⟨_,V,hv,he.trans (ho.value hl).symm⟩

theorem attains_g (hl : 0 < l) (hu : l < 1/4) (h : attains m k l A V) :
    V - A + l*A = g l := by
  obtain ⟨n,u,ho⟩ := exists_optimal hl
  exact (attained_value h ho hl hu).trans (ho.value hl).symm

theorem g_section (hl : 0 < l) (hu : l < 1/4) (m k : ℕ) :
    IsLeast {t : ℝ | ∃ A V, eligible m k A V ∧ t = V - A + l*A} (g l) := by
  obtain ⟨A,V,hv,he⟩ := g_attained hl hu m k
  refine ⟨⟨A,V,hv.1,he.symm⟩,?_⟩
  rintro _ ⟨B,W,hw,rfl⟩
  exact he.symm.trans_le (hv.2 _ _ hw)

theorem nondifferentiable_optima (hl : 0 < l) (hu : l < 1/4) (m k : ℕ) :
    ¬ DifferentiableAt ℝ g l ↔
      ∃ A V B W, attains m k l A V ∧ attains m k l B W ∧ A ≠ B := by
  constructor
  · intro hc
    obtain ⟨n,hn,rfl⟩ := (nondifferentiable_iff hl).mp hc
    have ho := profile_optimal hn (angle_lt (by omega : 0 < n) (Nat.lt_succ_self n)).le le_rfl
    obtain ⟨x,hx,hne⟩ := two_optimal hn
    obtain ⟨V,hv,-⟩ := ho.attain hl hu m k
    obtain ⟨W,hw,-⟩ := hx.attain hl hu m k
    exact ⟨_,V,_,W,hv,hw,hne.symm⟩
  · rintro ⟨A,V,B,W,ha,hb,hne⟩
    obtain ⟨n,hn,θ,ht,hv,rfl⟩ := find_phase hl hu
    have hn' : 2 ≤ n := by omega
    rcases hv.eq_or_lt with rfl|hv
    · exact g_corner hn'
    exact False.elim (hne ((unique_open hn' ht hv hu ha).symm.trans (unique_open hn' ht hv hu hb)))

end HeineShephard.Arithmetic.Shear
