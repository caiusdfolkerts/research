module

public import HeineShephard.Arithmetic.Spoke

/-! Mixed-volume coefficients with arbitrary segment vectors. These
formulas first detect the two transverse coordinates, and then recover
the mixed areas in the quotient planes. -/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.Holonomy

namespace HeineShephard.Arithmetic

def along (i : Fin 3) (p : P2) : P3 →L[ℝ] P2 := quotient (projectionFrame i p)

theorem along_apply (i : Fin 3) (p : P2) (v : P3) :
    along i p v = (v (i.succAbove 0), v (i.succAbove 1)) - v i • p := rfl

theorem along_z (p : P2) (v : P3) :
    along 2 p v = (v 0 - v 2 * p.1, v 1 - v 2 * p.2) := rfl

theorem along_y (p : P2) (v : P3) :
    along 1 p v = (v 0 - v 1 * p.1, v 2 - v 1 * p.2) := rfl

theorem triple_along (K L : K3) (i : Fin 3) (p : P2) {v : P3}
    (hv : along i p v = 0) :
    triple K L (spoke v) = |v i| * polar (mapBody (along i p) K) (mapBody (along i p) L) := by
  have hf : projectionFrame i p v = (v i,0) := Prod.ext rfl hv
  rcases le_total 0 (v i) with h|h
  · rw [abs_of_nonneg h]
    exact triple_spoke _ (projectionFrame_measurePreserving i p) hf h K L
  · have hn : projectionFrame i p (-v) = (-v i,0) := by rw [map_neg, hf]; simp
    rw [abs_of_nonpos h, ← triple_translate₃ K L (spoke v) (-v), ← spoke_neg]
    exact triple_spoke _ (projectionFrame_measurePreserving i p) hn (neg_nonneg.mpr h) K L

theorem along_z_C (p : P2) (K : K2) : mapBody (along 2 p) (Cplane K) = K := by
  have he : (along 2 p).comp embedXY = ContinuousLinearMap.id ℝ P2 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [along_z, embedXY]
  rw [Cplane, mapBody_comp, he, map_id_body]

theorem along_y_B (p : P2) (K : K2) : mapBody (along 1 p) (Bplane K) = K := by
  have he : (along 1 p).comp embedXZ = ContinuousLinearMap.id ℝ P2 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [along_y, embedXZ]
  rw [Bplane, mapBody_comp, he, map_id_body]

theorem triple_CCs (K L : K2) (v : P3) :
    triple (Cplane K) (Cplane L) (spoke v) = |v 2| * polar K L := by
  by_cases h : v 2 = 0
  · have hv : spoke v = Cplane (segmentBody 0 (v 0,v 1)) := by
      have h' : embedXY (v 0,v 1) = v := by
        ext i
        fin_cases i <;> simp [embedXY, h]
      rw [Cplane, map_segmentBody, map_zero, h', spoke]
    rw [hv, triple_CCC, h, abs_zero, zero_mul]
  · let p : P2 := (v 0 / v 2, v 1 / v 2)
    have hv : along 2 p v = 0 := by
      rw [along_z]
      ext <;> simp [p] <;> field_simp <;> ring
    rw [triple_along _ _ _ _ hv, along_z_C, along_z_C]

theorem triple_BBs (K L : K2) (v : P3) :
    triple (Bplane K) (Bplane L) (spoke v) = |v 1| * polar K L := by
  by_cases h : v 1 = 0
  · have hv : spoke v = Bplane (segmentBody 0 (v 0,v 2)) := by
      have h' : embedXZ (v 0,v 2) = v := by
        ext i
        fin_cases i <;> simp [embedXZ, h]
      rw [Bplane, map_segmentBody, map_zero, h', spoke]
    rw [hv, triple_BBB, h, abs_zero, zero_mul]
  · let p : P2 := (v 0 / v 1, v 2 / v 1)
    have hv : along 1 p v = 0 := by
      rw [along_y]
      ext <;> simp [p] <;> field_simp <;> ring
    rw [triple_along _ _ _ _ hv, along_y_B, along_y_B]

def refVec (a b : ℝ) : P3 := ![-a,-b,1]
def ref (a b : ℝ) : K3 := spoke (refVec a b)
abbrev central : K3 := ref 0 1

def proj (a b : ℝ) := along 2 (-a,-b)

@[simp] theorem proj_apply (a b : ℝ) (v : P3) :
    proj a b v = (v 0+a*v 2, v 1+b*v 2) := by
  simp [proj, along_z, mul_comm]

theorem proj_C (a b : ℝ) (K : K2) : mapBody (proj a b) (Cplane K) = K :=
  along_z_C _ _

theorem proj_B (a b : ℝ) (K : K2) :
    mapBody (proj a b) (Bplane K) = mapBody (tilt a b) K := by
  have he : (proj a b).comp embedXZ = tilt a b := by
    apply ContinuousLinearMap.ext
    intro x
    simp [embedXZ]
  rw [Bplane, mapBody_comp, he]

theorem proj_ref (a b c d : ℝ) :
    mapBody (proj a b) (ref c d) = segmentBody 0 (a-c,b-d) := by
  rw [ref, spoke, map_segmentBody, map_zero]
  simp [refVec, sub_eq_add_neg, add_comm]

theorem triple_ref (K L : K3) (a b : ℝ) :
    triple K L (ref a b) = polar (mapBody (proj a b) K) (mapBody (proj a b) L) := by
  have hv : proj a b (refVec a b) = 0 := by simp [refVec]
  have h := triple_along K L 2 (-a,-b) hv
  rwa [show refVec a b 2 = 1 from rfl, abs_one, one_mul] at h

theorem triple_BCr (K L : K2) (a b : ℝ) :
    triple (Bplane K) (Cplane L) (ref a b) = polar L (mapBody (tilt a b) K) := by
  rw [triple_ref, proj_B, proj_C, polar_comm]

theorem triple_BCI (K L : K2) :
    triple (Bplane K) (Cplane L) central = polar K L := by
  rw [central, triple_BCr, tilt_id, map_id_body, polar_comm]

theorem triple_BBr (K L : K2) (a b : ℝ) :
    triple (Bplane K) (Bplane L) (ref a b) = |b| * polar K L := by
  rw [triple_ref, proj_B, proj_B, polar_tilt]

theorem triple_CCr (K L : K2) (a b : ℝ) :
    triple (Cplane K) (Cplane L) (ref a b) = polar K L := by
  rw [triple_ref, proj_C, proj_C]

theorem triple_Crr (K : K2) (a b c d : ℝ) :
    triple (Cplane K) (ref c d) (ref a b) = breadth K (detDir (a-c,b-d)) := by
  rw [triple_ref, proj_C, proj_ref, polar_segment]

theorem triple_Brr (K : K2) (a b c d : ℝ) :
    triple (Bplane K) (ref c d) (ref a b) =
      breadth (mapBody (tilt a b) K) (detDir (a-c,b-d)) := by
  rw [triple_ref, proj_B, proj_ref, polar_segment]

theorem triple_rrr (a b c d f g : ℝ) :
    triple (ref c d) (ref f g) (ref a b) = |(a-c)*(b-g) - (b-d)*(a-f)| := by
  rw [triple_ref, proj_ref, proj_ref, polar_segments]

end HeineShephard.Arithmetic
