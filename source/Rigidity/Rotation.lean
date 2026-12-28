module
public import Std

@[expose] public section
namespace ProjectiveRigidity
open Lean.Grind
variable {K : Type} [Field K]

/-- Binary quadratic evaluated on an edge direction in the projection plane. -/
def quadratic (a b c x y : K) := a*x*x + b*x*y + c*y*y

private theorem cancel {d v : K} (hd : d ≠ 0) (h : d*v = 0) : v = 0 := by
  have hi := Field.inv_mul_cancel hd
  have := congrArg (fun z => d⁻¹*z) h
  grind

/-- Three pairwise distinct projective directions determine a binary quadratic. -/
theorem threeDirections (a b c x y u v s t : K)
    (h₁ : quadratic a b c x y = 0) (h₂ : quadratic a b c u v = 0)
    (h₃ : quadratic a b c s t = 0)
    (h₁₂ : x*v-y*u ≠ 0) (h₂₃ : u*t-v*s ≠ 0) (h₁₃ : x*t-y*s ≠ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let elim (k : K) (h : (x*v-y*u)*((u*t-v*s)*((x*t-y*s)*k)) = 0) :=
    cancel h₁₃ (cancel h₂₃ (cancel h₁₂ h))
  let D := (x*v-y*u)*((u*t-v*s)*(x*t-y*s))
  have cert (k A B C : K)
      (h : D*k = A*quadratic a b c x y + B*quadratic a b c u v + C*quadratic a b c s t) :
      k = 0 := by
    apply elim
    rw [h₁, h₂, h₃] at h
    dsimp [D] at h
    grind
  refine ⟨cert a (v*t*(u*t-v*s)) (-y*t*(x*t-y*s)) (y*v*(x*v-y*u)) ?_,
    cert b (-(u*t+v*s)*(u*t-v*s)) ((x*t+y*s)*(x*t-y*s)) (-(x*v+y*u)*(x*v-y*u)) ?_,
    cert c (u*s*(u*t-v*s)) (-x*s*(x*t-y*s)) (x*u*(x*v-y*u)) ?_⟩ <;>
    unfold D quadratic <;> grind only

/-- In the central projection chart each position is (xᵢ,yᵢ,1).
The velocities here are divided by the same original vertex heights. -/
theorem projectedRotation {V : Type} (edge : V → V → Prop)
    (x y U W T : V → K) (a b c d e f : K)
    (horizontal : ∀ i, U i = a*x i+b*y i+c)
    (vertical : ∀ i, W i = d*x i+e*y i+f)
    (radial : ∀ i, x i*U i+y i*W i+T i = 0)
    (bars : ∀ i j, edge i j →
      x i*U j+y i*W j+T j+x j*U i+y j*W i+T i = 0)
    (i j k l m n : V) (ij : edge i j) (kl : edge k l) (mn : edge m n)
    (distinct₁ : (x i-x j)*(y k-y l)-(y i-y j)*(x k-x l) ≠ 0)
    (distinct₂ : (x k-x l)*(y m-y n)-(y k-y l)*(x m-x n) ≠ 0)
    (distinct₃ : (x i-x j)*(y m-y n)-(y i-y j)*(x m-x n) ≠ 0) :
    ∀ h, U h = b*y h+c ∧ W h = -b*x h+f ∧ T h = -c*x h-f*y h := by
  have vanishes (p q : V) (hpq : edge p q) :
      quadratic a (b+d) e (x p-x q) (y p-y q) = 0 := by
    have hb := bars p q hpq
    have hr := radial p
    have hs := radial q
    simp only [horizontal, vertical] at hb hr hs
    unfold quadratic
    grind
  obtain ⟨ha, hd, he⟩ := threeDirections _ _ _ _ _ _ _ _ _
    (vanishes i j ij) (vanishes k l kl) (vanishes m n mn) distinct₁ distinct₂ distinct₃
  intro h
  have hu := horizontal h
  have hw := vertical h
  have ht := radial h
  grind


/-- Lemma 6.2 for original (unnormalized) vertex positions and velocities.
X and Y are the affine coordinates after central projection. -/
theorem twoColumnsForceRotation {V : Type} (edge : V → V → Prop)
    (x y z u v w X Y : V → K) (a b c d e f : K)
    (hz : ∀ i, z i ≠ 0) (hx : ∀ i, x i = z i * X i) (hy : ∀ i, y i = z i * Y i)
    (hu : ∀ i, u i = a*x i + b*y i + c*z i)
    (hv : ∀ i, v i = d*x i + e*y i + f*z i)
    (radial : ∀ i, x i*u i + y i*v i + z i*w i = 0)
    (bars : ∀ i j, edge i j → (x i-x j)*(u i-u j) +
      (y i-y j)*(v i-v j) + (z i-z j)*(w i-w j) = 0)
    (i j k l m n : V) (ij : edge i j) (kl : edge k l) (mn : edge m n)
    (d₁ : (X i-X j)*(Y k-Y l)-(Y i-Y j)*(X k-X l) ≠ 0)
    (d₂ : (X k-X l)*(Y m-Y n)-(Y k-Y l)*(X m-X n) ≠ 0)
    (d₃ : (X i-X j)*(Y m-Y n)-(Y i-Y j)*(X m-X n) ≠ 0) :
    ∀ h, u h = b*y h+c*z h ∧ v h = -b*x h+f*z h ∧ w h = -c*x h-f*y h := by
  let U h := u h * (z h)⁻¹
  let W h := v h * (z h)⁻¹
  let T h := w h * (z h)⁻¹
  have scale (h : V) : u h = z h*U h ∧ v h = z h*W h ∧ w h = z h*T h := by
    have := Field.mul_inv_cancel (hz h)
    dsimp [U,W,T]
    grind
  have first (h : V) : U h = a*X h+b*Y h+c := by
    have := (scale h).1
    have := hu h
    have := hx h
    have := hy h
    have := Field.mul_inv_cancel (hz h)
    grind only
  have second (h : V) : W h = d*X h+e*Y h+f := by
    have := (scale h).2.1
    have := hv h
    have := hx h
    have := hy h
    have := Field.mul_inv_cancel (hz h)
    grind only
  have cone (h : V) : X h*U h+Y h*W h+T h = 0 := by
    apply cancel (hz h)
    apply cancel (hz h)
    obtain ⟨h₁,h₂,h₃⟩ := scale h
    have r := radial h
    rw [hx h, hy h, h₁,h₂,h₃] at r
    grind only
  have crossBar (p q : V) (h : edge p q) :
      X p*U q+Y p*W q+T q+X q*U p+Y q*W p+T p = 0 := by
    apply cancel (hz p)
    apply cancel (hz q)
    have cross : x p*u q+y p*v q+z p*w q+x q*u p+y q*v p+z q*w p = 0 := by
      have := radial p
      have := radial q
      have := bars p q h
      grind only
    obtain ⟨up,vp,wp⟩ := scale p
    obtain ⟨uq,vq,wq⟩ := scale q
    rw [hx p, hy p, hx q, hy q, up,vp,wp,uq,vq,wq] at cross
    grind only
  intro h
  obtain ⟨r₁,r₂,r₃⟩ := projectedRotation edge X Y U W T a b c d e f first second
    cone crossBar i j k l m n ij kl mn d₁ d₂ d₃ h
  obtain ⟨up,vp,wp⟩ := scale h
  rw [up,vp,wp,r₁,r₂,r₃,hx h,hy h]
  grind only

end ProjectiveRigidity
