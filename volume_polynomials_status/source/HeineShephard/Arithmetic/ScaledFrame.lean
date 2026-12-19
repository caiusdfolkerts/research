module

public import HeineShephard.Arithmetic.Adjustment

/-! The centered cubic realization in the common-line frame, with
the Haar factor kept explicit. -/

@[expose] public section
noncomputable section

open VolumePolynomials MeasureTheory

namespace HeineShephard.Arithmetic

variable {σ τ : Type}

def layout (B C : σ → K2) (w : τ → P3) (v : P3) : Label σ τ → K3
  | .B i => Bplane (B i)
  | .C i => Cplane (C i)
  | .S a => spoke (w a)
  | .I => spoke v

theorem triple_of_translated {ι : Type*} {K L : ι → K3}
    (h : ∀ i, ∃ v, K i = translateBody v (L i)) (i j k : ι) :
    triple (K i) (K j) (K k) = triple (L i) (L j) (L k) := by
  obtain ⟨u,hu⟩ := h i
  obtain ⟨v,hv⟩ := h j
  obtain ⟨w,hw⟩ := h k
  rw [hu,hv,hw,triple_translations]

namespace Diagram

variable {D : Diagram σ τ ℝ}

theorem scaled_frame [Fintype σ] {n : ℕ} (u : Fin n ≃ Label σ τ)
    (hm : ∀ i j, D.mix i j = D.mix j i) {r : σ} (hp : 0 < D.mix r r)
    (hh : 0 < D.height r) (h : cubic u D.table ∈ VolumeLocus n 3) :
    ∃ J : ℝ, 0 < J ∧ ∃ (B C : σ → K2) (w : τ → P3) (v : P3), ∀ i j k,
      J * triple (layout B C w v i) (layout B C w v j) (layout B C w v k) = D.table i j k := by
  have hv : 0 < D.table (.B r) (.B r) (.C r) := mul_pos hp hh
  obtain ⟨K,h₀,hT,hs⟩ := centered_cubic u (symmetric hm) hv h
  have hB (i j k : σ) : triple (K (.B i)) (K (.B j)) (K (.B k)) = 0 :=
    hT _ _ _
  have hC (i j k : σ) : triple (K (.C i)) (K (.C j)) (K (.C k)) = 0 :=
    hT _ _ _
  have hBC : 0 < triple (K (.B r)) (K (.B r)) (K (.C r)) := by rw [hT]; exact hv
  obtain ⟨T,hTB,hTC⟩ := group_frame (B := fun i => K (.B i)) (C := fun i => K (.C i))
    (fun _ => h₀ _) (fun _ => h₀ _) hB hC hBC
  let L := fun i => mapBody T.toContinuousLinearMap (K i)
  have hb (i : σ) : ∃ B, L (.B i) = Bplane B := by
    apply Bplane_of_range
    rintro _ ⟨x,hx,rfl⟩
    exact hTB _ _ hx
  have hc (i : σ) : ∃ C, L (.C i) = Cplane C := by
    apply Cplane_of_range
    rintro _ ⟨x,hx,rfl⟩
    exact hTC _ _ hx
  have href (i : Label σ τ) (hi : ∀ j, D.table i i j = 0) :
      ∃ v p, L i = translateBody p (spoke v) := by
    obtain ⟨a,b,he⟩ := hs i hi
    refine ⟨T b - T a,T a,?_⟩
    rw [show L i = mapBody T.toContinuousLinearMap (K i) from rfl, he, map_segmentBody]
    exact spoke_origin _ _
  choose B hB' using hb
  choose C hC' using hc
  choose w p hS' using fun a => href (.S a) (D.repeated_S a)
  obtain ⟨v,q,hI'⟩ := href .I D.repeated_I
  have he (i : Label σ τ) : ∃ x, L i = translateBody x (layout B C w v i) := by
    cases i with
    | B i => exact ⟨0, by rw [translateBody_zero]; exact hB' i⟩
    | C i => exact ⟨0, by rw [translateBody_zero]; exact hC' i⟩
    | S a => exact ⟨p a,hS' a⟩
    | I => exact ⟨q,hI'⟩
  refine ⟨LinearFrame.volumeFactor T, ?_, B,C,w,v,?_⟩
  · exact_mod_cast LinearFrame.volumeFactor_pos T
  intro i j k
  rw [← triple_of_translated he]
  exact (triple_frame dim3 T _ _ _).symm.trans (hT i j k)

end Diagram

end HeineShephard.Arithmetic
