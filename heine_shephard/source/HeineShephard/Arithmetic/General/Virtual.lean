module

public import HeineShephard.Arithmetic.General.Unsigned

/-!
# Extending the planar data to differences of support functions

A pair (A,B) represents h_A−h_B. The mixed-area formulas extend by
bilinearity since their signs on the two components are the same for
each ordered pair of branches. No convexity of the difference is needed.
-/

@[expose] public section
noncomputable section
open VolumePolynomials VolumePolynomials.BodySupport

namespace HeineShephard.Arithmetic.General.Virtual

structure V where
  P : K2
  N : K2

variable {s m : ℕ}

def breadth (X : V) (l : L2) := Arithmetic.breadth X.P l - Arithmetic.breadth X.N l

def ht (X : V) := breadth X yAxis
def W (X : V) (a : Letter s) := breadth X (normal a)
def M (s : ℕ) (X : V) := (W X (0 : Letter s) + ht X) / r s
def Cone (s : ℕ) (X : V) := General.Cone s X.P ∧ General.Cone s X.N

def image (a : Letter s) (X : V) : V :=
  ⟨General.image a X.P, General.image a X.N⟩

def polar (X Y : V) : ℝ :=
  (Arithmetic.polar X.P Y.P - Arithmetic.polar X.N Y.P) -
    (Arithmetic.polar X.P Y.N - Arithmetic.polar X.N Y.N)

def seed (s : ℕ) : V := ⟨General.seed s,0⟩

theorem ht_sub (X : V) : ht X = Arithmetic.ht X.P - Arithmetic.ht X.N := rfl

theorem W_sub (X : V) (a : Letter s) :
    W X a = General.W X.P a - General.W X.N a := rfl

theorem M_sub (X : V) : M s X = General.M s X.P - General.M s X.N := by
  rw [M,W_sub,ht_sub,General.M,General.M]
  ring

theorem cone_eq {X : V} (h : Cone s X) :
    W X (0 : Letter s) + W X (last s) = (r s-1) * ht X := by
  obtain ⟨hP,hN⟩ := h
  unfold General.Cone at hP hN
  rw [W_sub,W_sub,ht_sub]
  linarith

theorem breadth_map (a : Letter s) (X : V) (l : L2) :
    breadth (image a X) l = breadth X (l.comp (branch a)) := by
  simp only [breadth,image,General.image,Arithmetic.breadth_map]

theorem image_height (a : Letter s) (X : V) : ht (image a X) = q s * ht X := by
  simp only [ht_sub,image,General.ht_image,mul_sub]

theorem moment_image {X : V} (h : Cone s X) (a : Letter s) :
    M s (image a X) = M s X + digit a * ht X := by
  simp only [M_sub,ht_sub,image,General.moment_image h.1, General.moment_image h.2]
  ring

theorem W_image_eq (a : Letter s) (X : V) : W (image a X) a = W X a := by
  simp only [W_sub,image,General.W_image_eq]

theorem W_image_lt {a b : Letter s} (hab : a < b) {X : V} (h : Cone s X) :
    W (image b X) a = r s * M s X + (r s * digit b - q s * digit a) * ht X := by
  simp only [W_sub,M_sub,ht_sub,image,General.W_image_lt hab h.1, General.W_image_lt hab h.2]
  ring

theorem W_image_gt {a b : Letter s} (hab : b < a) {X : V} (h : Cone s X) :
    W (image b X) a = -r s * M s X - (r s * digit b - q s * digit a) * ht X := by
  simp only [W_sub,M_sub,ht_sub,image,General.W_image_gt hab h.1, General.W_image_gt hab h.2]
  ring

theorem seed_polar (X : V) : polar (seed s) X = W X (1 : Letter s) / r s := by
  simp only [polar,seed,General.seed_polar,polar_zero_left,sub_zero,W_sub,sub_div]

theorem seed_zero : polar (seed s) (seed s) = 0 := by
  simp [polar,seed,General.seed_zero]

theorem polar_comm (X Y : V) : polar X Y = polar Y X := by
  unfold polar
  rw [Arithmetic.polar_comm X.P Y.P, Arithmetic.polar_comm X.N Y.P,
    Arithmetic.polar_comm X.P Y.N, Arithmetic.polar_comm X.N Y.N]
  ring

theorem polar_same (a : Letter s) (X Y : V) :
    polar (image a X) (image a Y) = q s * polar X Y := by
  simp only [polar,image,General.polar_same,mul_sub]

theorem polar_ordered {a b : Letter s} (hab : a < b)
    {X Y : V} (hX : Cone s X) (hY : Cone s Y) :
    polar (image a X) (image b Y) =
      q s * ((digit b - digit a) * ht X * ht Y + ht X * M s Y - ht Y * M s X) := by
  simp only [polar,image,General.polar_ordered hab hX.1 hY.1,
    General.polar_ordered hab hX.1 hY.2, General.polar_ordered hab hX.2 hY.1,
    General.polar_ordered hab hX.2 hY.2,M_sub,ht_sub]
  ring

end HeineShephard.Arithmetic.General.Virtual
