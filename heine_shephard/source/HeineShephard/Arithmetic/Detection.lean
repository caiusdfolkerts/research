module

public import HeineShephard.Arithmetic.Attainment

/-! The image of the transitions is exactly the natural numbers
from five onward. Its difference set is the integer lattice. -/

@[expose] public section
noncomputable section

namespace HeineShephard.Arithmetic.Shear

theorem detected_iff (m k : ℕ) (x : ℝ) :
    detected m k x ↔ ∃ n : ℕ, 5 ≤ n ∧ x = n := by
  constructor
  · rintro ⟨l,A,V,B,W,hl,hl',ha,hb,hne,hx⟩
    obtain ⟨n,hn,θ,ht,hu,rfl⟩ := find_phase hl hl'
    have hn' : 2 ≤ n := by omega
    rcases hu.eq_or_lt with rfl|hu
    · have ho := profile_optimal hn' ht.le le_rfl
      have h := attained_value ha ho hl hl'
      change _ = score n (cut n) _ at h
      rw [cut_value hn'] at h
      refine ⟨n,small_cut_index (by omega) hl',?_⟩
      apply mul_left_cancel₀ hl.ne'
      unfold cut at h
      linarith
    · exact (hne ((unique_open hn' ht hu hl' ha).symm.trans
        (unique_open hn' ht hu hl' hb))).elim
  · rintro ⟨n,hn,rfl⟩
    have hn' : 2 ≤ n := by omega
    have hpos : 0 < n := by omega
    have hl := cut_pos hpos
    have hl' := cut_small hn
    have ho := profile_optimal hn' (angle_lt hpos (Nat.lt_succ_self n)).le le_rfl
    obtain ⟨u,hu,hne⟩ := two_optimal hn'
    obtain ⟨V,hv,he⟩ := ho.attain hl hl' m k
    obtain ⟨W,hw,-⟩ := hu.attain hl hl' m k
    refine ⟨cut n,_,V,_,W,hl,hl',hv,hw,hne.symm,?_⟩
    change _ = score n (cut n) _ at he
    rw [cut_value hn'] at he
    change _ = 4 * (V - _ + rate (angle n) * _)
    rw [he]
    ring

theorem integers_iff (m k : ℕ) (x : ℝ) :
    x ∈ Set.range ((↑) : ℤ → ℝ) ↔ ∃ a b : ℝ, detected m k a ∧ detected m k b ∧ x = a-b := by
  simp only [detected_iff]
  constructor
  · rintro ⟨z,rfl⟩
    let a := 5 + z.toNat
    let b := 5 + (-z).toNat
    refine ⟨a,b,⟨a,by unfold a; omega,rfl⟩,⟨b,by unfold b;omega,rfl⟩,?_⟩
    have h : z = (a:ℤ) - b := by unfold a b; omega
    exact_mod_cast h
  · rintro ⟨a,b,⟨i,-,rfl⟩,⟨j,-,rfl⟩,rfl⟩
    exact ⟨(i:ℤ)-j,by push_cast; rfl⟩

end HeineShephard.Arithmetic.Shear
