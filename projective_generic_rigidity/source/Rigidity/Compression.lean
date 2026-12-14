module
public import Rigidity.Rotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveRigidity

/-- Proposition 6.3 on representatives of the rotation quotient. The two
spectral hypotheses are the conclusions of Lemma 3.2 for the coordinate
columns after stress-flex orthogonality (5.6). -/
theorem compressionNegative {V : Type} (edge : V → V → Prop)
    (x y z u v w X Y : V → ℝ) (energy : (V → ℝ) → ℝ)
    (hz : ∀ i, z i ≠ 0) (hx : ∀ i, x i = z i * X i) (hy : ∀ i, y i = z i * Y i)
    (radial : ∀ i, x i*u i + y i*v i + z i*w i = 0)
    (bars : ∀ i j, edge i j → (x i-x j)*(u i-u j) +
      (y i-y j)*(v i-v j) + (z i-z j)*(w i-w j) = 0)
    (i j k l m n : V) (ij : edge i j) (kl : edge k l) (mn : edge m n)
    (d₁ : (X i-X j)*(Y k-Y l)-(Y i-Y j)*(X k-X l) ≠ 0)
    (d₂ : (X k-X l)*(Y m-Y n)-(Y k-Y l)*(X m-X n) ≠ 0)
    (d₃ : (X i-X j)*(Y m-Y n)-(Y i-Y j)*(X m-X n) ≠ 0)
    (nonpos : energy u ≤ 0 ∧ energy v ≤ 0)
    (equality : ∀ q, q = u ∨ q = v → energy q = 0 →
      ∃ a b c : ℝ, ∀ h, q h = a*x h+b*y h+c*z h)
    (nonrotation : ¬ ∃ b c f : ℝ, ∀ h,
      u h = b*y h+c*z h ∧ v h = -b*x h+f*z h ∧ w h = -c*x h-f*y h) :
    energy u + energy v < 0 := by
  by_contra! h
  obtain ⟨hu,hv⟩ := nonpos
  obtain ⟨a,b,c,hu'⟩ := equality u (Or.inl rfl) (by linarith)
  obtain ⟨d,e,f,hv'⟩ := equality v (Or.inr rfl) (by linarith)
  exact nonrotation ⟨b,c,f,twoColumnsForceRotation edge x y z u v w X Y a b c d e f
    hz hx hy hu' hv' radial bars i j k l m n ij kl mn d₁ d₂ d₃⟩

end ProjectiveRigidity
