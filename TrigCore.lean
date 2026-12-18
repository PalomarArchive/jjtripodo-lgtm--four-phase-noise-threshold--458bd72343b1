module
public import StageRange0
public import StageRange2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Tactic.FunProp
@[expose] public section
namespace EndpointRanges
noncomputable section
def poly1 (x y : ℝ) : ℝ := (8020048 : ℝ) * (x)^0 * (y)^0 + (-131225 : ℝ) * (x)^0 * (y)^2 + (-267700 : ℝ) * (x)^0 * (y)^4 + (16128 : ℝ) * (x)^0 * (y)^6 + (-2988516 : ℝ) * (x)^1 * (y)^1 + (-103572 : ℝ) * (x)^1 * (y)^3 + (-3382191 : ℝ) * (x)^2 * (y)^0 + (-1658700 : ℝ) * (x)^2 * (y)^2 + (-733472 : ℝ) * (x)^3 * (y)^1 + (-297360 : ℝ) * (x)^3 * (y)^3 + (-2668944 : ℝ) * (x)^4 * (y)^0 + (5844192 : ℝ) * (x)^4 * (y)^2 + (-1306368 : ℝ) * (x)^5 * (y)^1 + (1741824 : ℝ) * (x)^5 * (y)^3 + (2134544 : ℝ) * (x)^6 * (y)^0 + (-3896128 : ℝ) * (x)^6 * (y)^2 + (1741824 : ℝ) * (x)^7 * (y)^1 + (-2322432 : ℝ) * (x)^7 * (y)^3 + (-774144 : ℝ) * (x)^9 * (y)^1 + (1032192 : ℝ) * (x)^9 * (y)^3
def poly3 (x y : ℝ) : ℝ := (182236 : ℝ) * (x)^0 * (y)^0 + (-10877 : ℝ) * (x)^0 * (y)^2 + (125978 : ℝ) * (x)^1 * (y)^1 + (3024 : ℝ) * (x)^1 * (y)^3 + (128578 : ℝ) * (x)^2 * (y)^0 + (-95615 : ℝ) * (x)^2 * (y)^2 + (-544698 : ℝ) * (x)^3 * (y)^1 + (-4032 : ℝ) * (x)^3 * (y)^3 + (-204822 : ℝ) * (x)^4 * (y)^0 + (156492 : ℝ) * (x)^4 * (y)^2 + (1095444 : ℝ) * (x)^5 * (y)^1 + (-93240 : ℝ) * (x)^6 * (y)^0 + (-625968 : ℝ) * (x)^7 * (y)^1
end
end EndpointRanges

namespace EndpointTrig
noncomputable section
open Real
@[fun_prop] private theorem angleContinuous : Continuous Real.Angle.cos := Real.Angle.continuous_cos
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem cosStep (n x : ℝ) :
    cos ((n+2)*x) = 2*cos x*cos ((n+1)*x) - cos (n*x) := by
  have h := Real.cos_add ((n+1)*x) x
  have g := Real.cos_sub ((n+1)*x) x
  rw [show (n+1)*x+x = (n+2)*x by ring] at h
  rw [show (n+1)*x-x = n*x by ring] at g
  linarith

private theorem tc0 (x : ℝ) : cos ((0 : ℝ)*x) = (1 : ℝ)* (cos x)^0 := by
  simp
private theorem tc1 (x : ℝ) : cos ((1 : ℝ)*x) = (1 : ℝ)* (cos x)^1 := by
  simp
private theorem tc2 (x : ℝ) : cos ((2 : ℝ)*x) = (-1 : ℝ)* (cos x)^0 + (2 : ℝ)* (cos x)^2 := by
  have h := cosStep (0 : ℝ) x
  norm_num at h
  rw [h]
  ring
private theorem tc3 (x : ℝ) : cos ((3 : ℝ)*x) = (-3 : ℝ)* (cos x)^1 + (4 : ℝ)* (cos x)^3 := by
  have h := cosStep (1 : ℝ) x
  norm_num at h
  rw [h]
  rw [tc2]
  ring
private theorem tc4 (x : ℝ) : cos ((4 : ℝ)*x) = (1 : ℝ)* (cos x)^0 + (-8 : ℝ)* (cos x)^2 + (8 : ℝ)* (cos x)^4 := by
  have h := cosStep (2 : ℝ) x
  norm_num at h
  rw [h, tc3, tc2]
  ring
private theorem tc5 (x : ℝ) : cos ((5 : ℝ)*x) = (5 : ℝ)* (cos x)^1 + (-20 : ℝ)* (cos x)^3 + (16 : ℝ)* (cos x)^5 := by
  have h := cosStep (3 : ℝ) x
  norm_num at h
  rw [h, tc4, tc3]
  ring
private theorem tc6 (x : ℝ) : cos ((6 : ℝ)*x) = (-1 : ℝ)* (cos x)^0 + (18 : ℝ)* (cos x)^2 + (-48 : ℝ)* (cos x)^4 + (32 : ℝ)* (cos x)^6 := by
  have h := cosStep (4 : ℝ) x
  norm_num at h
  rw [h, tc5, tc4]
  ring
private theorem tc7 (x : ℝ) : cos ((7 : ℝ)*x) = (-7 : ℝ)* (cos x)^1 + (56 : ℝ)* (cos x)^3 + (-112 : ℝ)* (cos x)^5 + (64 : ℝ)* (cos x)^7 := by
  have h := cosStep (5 : ℝ) x
  norm_num at h
  rw [h, tc6, tc5]
  ring
private theorem tc8 (x : ℝ) : cos ((8 : ℝ)*x) = (1 : ℝ)* (cos x)^0 + (-32 : ℝ)* (cos x)^2 + (160 : ℝ)* (cos x)^4 + (-256 : ℝ)* (cos x)^6 + (128 : ℝ)* (cos x)^8 := by
  have h := cosStep (6 : ℝ) x
  norm_num at h
  rw [h, tc7, tc6]
  ring
private theorem tc9 (x : ℝ) : cos ((9 : ℝ)*x) = (9 : ℝ)* (cos x)^1 + (-120 : ℝ)* (cos x)^3 + (432 : ℝ)* (cos x)^5 + (-576 : ℝ)* (cos x)^7 + (256 : ℝ)* (cos x)^9 := by
  have h := cosStep (7 : ℝ) x
  norm_num at h
  rw [h, tc8, tc7]
  ring
private theorem mn0_0 (u v : ℝ) :
    cos ((0 : ℝ)*u + (0 : ℝ)*v) = 
      cos ((0 : ℝ)*(u/2)) * cos ((0 : ℝ)*(v-u/2)) - (0 : ℝ) * sin ((0 : ℝ)*(u/2)) * sin ((0 : ℝ)*(v-u/2)) := by
  rw [show (0 : ℝ)*u+(0 : ℝ)*v = (0 : ℝ)*(u/2)+(0 : ℝ)*(v-u/2) by ring, Real.cos_add]
  simp only [zero_mul, Real.sin_zero, mul_zero]
private theorem mn0_1 (u v : ℝ) :
    cos ((0 : ℝ)*u + (1 : ℝ)*v) = 
      cos ((1 : ℝ)*(u/2)) * cos ((1 : ℝ)*(v-u/2)) - (1 : ℝ) * sin ((1 : ℝ)*(u/2)) * sin ((1 : ℝ)*(v-u/2)) := by
  rw [show (0 : ℝ)*u+(1 : ℝ)*v = (1 : ℝ)*(u/2)+(1 : ℝ)*(v-u/2) by ring, Real.cos_add]
  ring
private theorem mn0_2 (u v : ℝ) :
    cos ((0 : ℝ)*u + (2 : ℝ)*v) = 
      cos ((2 : ℝ)*(u/2)) * cos ((2 : ℝ)*(v-u/2)) - (1 : ℝ) * sin ((2 : ℝ)*(u/2)) * sin ((2 : ℝ)*(v-u/2)) := by
  rw [show (0 : ℝ)*u+(2 : ℝ)*v = (2 : ℝ)*(u/2)+(2 : ℝ)*(v-u/2) by ring, Real.cos_add]
  ring
private theorem mn0_3 (u v : ℝ) :
    cos ((0 : ℝ)*u + (3 : ℝ)*v) = 
      cos ((3 : ℝ)*(u/2)) * cos ((3 : ℝ)*(v-u/2)) - (1 : ℝ) * sin ((3 : ℝ)*(u/2)) * sin ((3 : ℝ)*(v-u/2)) := by
  rw [show (0 : ℝ)*u+(3 : ℝ)*v = (3 : ℝ)*(u/2)+(3 : ℝ)*(v-u/2) by ring, Real.cos_add]
  ring
private theorem mn1_m2 (u v : ℝ) :
    cos ((1 : ℝ)*u + (-2 : ℝ)*v) = 
      cos ((0 : ℝ)*(u/2)) * cos ((2 : ℝ)*(v-u/2)) - (0 : ℝ) * sin ((0 : ℝ)*(u/2)) * sin ((2 : ℝ)*(v-u/2)) := by
  rw [show (1 : ℝ)*u+(-2 : ℝ)*v = (0 : ℝ)*(u/2)+(-2 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-2 : ℝ)*(v-u/2) = -((2 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  simp only [zero_mul, Real.sin_zero, mul_zero]
private theorem mn1_m1 (u v : ℝ) :
    cos ((1 : ℝ)*u + (-1 : ℝ)*v) = 
      cos ((1 : ℝ)*(u/2)) * cos ((1 : ℝ)*(v-u/2)) - (-1 : ℝ) * sin ((1 : ℝ)*(u/2)) * sin ((1 : ℝ)*(v-u/2)) := by
  rw [show (1 : ℝ)*u+(-1 : ℝ)*v = (1 : ℝ)*(u/2)+(-1 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-1 : ℝ)*(v-u/2) = -((1 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  ring
private theorem mn1_0 (u v : ℝ) :
    cos ((1 : ℝ)*u + (0 : ℝ)*v) = 
      cos ((2 : ℝ)*(u/2)) * cos ((0 : ℝ)*(v-u/2)) - (0 : ℝ) * sin ((2 : ℝ)*(u/2)) * sin ((0 : ℝ)*(v-u/2)) := by
  rw [show (1 : ℝ)*u+(0 : ℝ)*v = (2 : ℝ)*(u/2)+(0 : ℝ)*(v-u/2) by ring, Real.cos_add]
  simp only [zero_mul, Real.sin_zero, mul_zero]
private theorem mn1_1 (u v : ℝ) :
    cos ((1 : ℝ)*u + (1 : ℝ)*v) = 
      cos ((3 : ℝ)*(u/2)) * cos ((1 : ℝ)*(v-u/2)) - (1 : ℝ) * sin ((3 : ℝ)*(u/2)) * sin ((1 : ℝ)*(v-u/2)) := by
  rw [show (1 : ℝ)*u+(1 : ℝ)*v = (3 : ℝ)*(u/2)+(1 : ℝ)*(v-u/2) by ring, Real.cos_add]
  ring
private theorem mn1_2 (u v : ℝ) :
    cos ((1 : ℝ)*u + (2 : ℝ)*v) = 
      cos ((4 : ℝ)*(u/2)) * cos ((2 : ℝ)*(v-u/2)) - (1 : ℝ) * sin ((4 : ℝ)*(u/2)) * sin ((2 : ℝ)*(v-u/2)) := by
  rw [show (1 : ℝ)*u+(2 : ℝ)*v = (4 : ℝ)*(u/2)+(2 : ℝ)*(v-u/2) by ring, Real.cos_add]
  ring
private theorem mn2_m4 (u v : ℝ) :
    cos ((2 : ℝ)*u + (-4 : ℝ)*v) = 
      cos ((0 : ℝ)*(u/2)) * cos ((4 : ℝ)*(v-u/2)) - (0 : ℝ) * sin ((0 : ℝ)*(u/2)) * sin ((4 : ℝ)*(v-u/2)) := by
  rw [show (2 : ℝ)*u+(-4 : ℝ)*v = (0 : ℝ)*(u/2)+(-4 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-4 : ℝ)*(v-u/2) = -((4 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  simp only [zero_mul, Real.sin_zero, mul_zero]
private theorem mn2_m2 (u v : ℝ) :
    cos ((2 : ℝ)*u + (-2 : ℝ)*v) = 
      cos ((2 : ℝ)*(u/2)) * cos ((2 : ℝ)*(v-u/2)) - (-1 : ℝ) * sin ((2 : ℝ)*(u/2)) * sin ((2 : ℝ)*(v-u/2)) := by
  rw [show (2 : ℝ)*u+(-2 : ℝ)*v = (2 : ℝ)*(u/2)+(-2 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-2 : ℝ)*(v-u/2) = -((2 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  ring
private theorem mn2_m1 (u v : ℝ) :
    cos ((2 : ℝ)*u + (-1 : ℝ)*v) = 
      cos ((3 : ℝ)*(u/2)) * cos ((1 : ℝ)*(v-u/2)) - (-1 : ℝ) * sin ((3 : ℝ)*(u/2)) * sin ((1 : ℝ)*(v-u/2)) := by
  rw [show (2 : ℝ)*u+(-1 : ℝ)*v = (3 : ℝ)*(u/2)+(-1 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-1 : ℝ)*(v-u/2) = -((1 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  ring
private theorem mn2_0 (u v : ℝ) :
    cos ((2 : ℝ)*u + (0 : ℝ)*v) = 
      cos ((4 : ℝ)*(u/2)) * cos ((0 : ℝ)*(v-u/2)) - (0 : ℝ) * sin ((4 : ℝ)*(u/2)) * sin ((0 : ℝ)*(v-u/2)) := by
  rw [show (2 : ℝ)*u+(0 : ℝ)*v = (4 : ℝ)*(u/2)+(0 : ℝ)*(v-u/2) by ring, Real.cos_add]
  simp only [zero_mul, Real.sin_zero, mul_zero]
private theorem mn2_2 (u v : ℝ) :
    cos ((2 : ℝ)*u + (2 : ℝ)*v) = 
      cos ((6 : ℝ)*(u/2)) * cos ((2 : ℝ)*(v-u/2)) - (1 : ℝ) * sin ((6 : ℝ)*(u/2)) * sin ((2 : ℝ)*(v-u/2)) := by
  rw [show (2 : ℝ)*u+(2 : ℝ)*v = (6 : ℝ)*(u/2)+(2 : ℝ)*(v-u/2) by ring, Real.cos_add]
  ring
private theorem mn3_m6 (u v : ℝ) :
    cos ((3 : ℝ)*u + (-6 : ℝ)*v) = 
      cos ((0 : ℝ)*(u/2)) * cos ((6 : ℝ)*(v-u/2)) - (0 : ℝ) * sin ((0 : ℝ)*(u/2)) * sin ((6 : ℝ)*(v-u/2)) := by
  rw [show (3 : ℝ)*u+(-6 : ℝ)*v = (0 : ℝ)*(u/2)+(-6 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-6 : ℝ)*(v-u/2) = -((6 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  simp only [zero_mul, Real.sin_zero, mul_zero]
private theorem mn3_m3 (u v : ℝ) :
    cos ((3 : ℝ)*u + (-3 : ℝ)*v) = 
      cos ((3 : ℝ)*(u/2)) * cos ((3 : ℝ)*(v-u/2)) - (-1 : ℝ) * sin ((3 : ℝ)*(u/2)) * sin ((3 : ℝ)*(v-u/2)) := by
  rw [show (3 : ℝ)*u+(-3 : ℝ)*v = (3 : ℝ)*(u/2)+(-3 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-3 : ℝ)*(v-u/2) = -((3 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  ring
private theorem mn3_m2 (u v : ℝ) :
    cos ((3 : ℝ)*u + (-2 : ℝ)*v) = 
      cos ((4 : ℝ)*(u/2)) * cos ((2 : ℝ)*(v-u/2)) - (-1 : ℝ) * sin ((4 : ℝ)*(u/2)) * sin ((2 : ℝ)*(v-u/2)) := by
  rw [show (3 : ℝ)*u+(-2 : ℝ)*v = (4 : ℝ)*(u/2)+(-2 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-2 : ℝ)*(v-u/2) = -((2 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  ring
private theorem mn3_0 (u v : ℝ) :
    cos ((3 : ℝ)*u + (0 : ℝ)*v) = 
      cos ((6 : ℝ)*(u/2)) * cos ((0 : ℝ)*(v-u/2)) - (0 : ℝ) * sin ((6 : ℝ)*(u/2)) * sin ((0 : ℝ)*(v-u/2)) := by
  rw [show (3 : ℝ)*u+(0 : ℝ)*v = (6 : ℝ)*(u/2)+(0 : ℝ)*(v-u/2) by ring, Real.cos_add]
  simp only [zero_mul, Real.sin_zero, mul_zero]
private theorem mn3_1 (u v : ℝ) :
    cos ((3 : ℝ)*u + (1 : ℝ)*v) = 
      cos ((7 : ℝ)*(u/2)) * cos ((1 : ℝ)*(v-u/2)) - (1 : ℝ) * sin ((7 : ℝ)*(u/2)) * sin ((1 : ℝ)*(v-u/2)) := by
  rw [show (3 : ℝ)*u+(1 : ℝ)*v = (7 : ℝ)*(u/2)+(1 : ℝ)*(v-u/2) by ring, Real.cos_add]
  ring
private theorem mn3_3 (u v : ℝ) :
    cos ((3 : ℝ)*u + (3 : ℝ)*v) = 
      cos ((9 : ℝ)*(u/2)) * cos ((3 : ℝ)*(v-u/2)) - (1 : ℝ) * sin ((9 : ℝ)*(u/2)) * sin ((3 : ℝ)*(v-u/2)) := by
  rw [show (3 : ℝ)*u+(3 : ℝ)*v = (9 : ℝ)*(u/2)+(3 : ℝ)*(v-u/2) by ring, Real.cos_add]
  ring
private theorem mn4_m2 (u v : ℝ) :
    cos ((4 : ℝ)*u + (-2 : ℝ)*v) = 
      cos ((6 : ℝ)*(u/2)) * cos ((2 : ℝ)*(v-u/2)) - (-1 : ℝ) * sin ((6 : ℝ)*(u/2)) * sin ((2 : ℝ)*(v-u/2)) := by
  rw [show (4 : ℝ)*u+(-2 : ℝ)*v = (6 : ℝ)*(u/2)+(-2 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-2 : ℝ)*(v-u/2) = -((2 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  ring
private theorem mn4_m1 (u v : ℝ) :
    cos ((4 : ℝ)*u + (-1 : ℝ)*v) = 
      cos ((7 : ℝ)*(u/2)) * cos ((1 : ℝ)*(v-u/2)) - (-1 : ℝ) * sin ((7 : ℝ)*(u/2)) * sin ((1 : ℝ)*(v-u/2)) := by
  rw [show (4 : ℝ)*u+(-1 : ℝ)*v = (7 : ℝ)*(u/2)+(-1 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-1 : ℝ)*(v-u/2) = -((1 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  ring
private theorem mn6_m3 (u v : ℝ) :
    cos ((6 : ℝ)*u + (-3 : ℝ)*v) = 
      cos ((9 : ℝ)*(u/2)) * cos ((3 : ℝ)*(v-u/2)) - (-1 : ℝ) * sin ((9 : ℝ)*(u/2)) * sin ((3 : ℝ)*(v-u/2)) := by
  rw [show (6 : ℝ)*u+(-3 : ℝ)*v = (9 : ℝ)*(u/2)+(-3 : ℝ)*(v-u/2) by ring, Real.cos_add]
  rw [show (-3 : ℝ)*(v-u/2) = -((3 : ℝ)*(v-u/2)) by ring, Real.cos_neg, Real.sin_neg]
  ring
def h0 (u v : Real.Angle) : ℝ := ((128153 : ℝ) / 525000)*Real.Angle.cos ((0:ℤ) • u + (0:ℤ) • v) + ((35033 : ℝ) / 175000)*Real.Angle.cos ((0:ℤ) • u + (1:ℤ) • v) + ((-2467 : ℝ) / 350000)*Real.Angle.cos ((0:ℤ) • u + (2:ℤ) • v) + ((-37 : ℝ) / 60000)*Real.Angle.cos ((0:ℤ) • u + (3:ℤ) • v) + ((239123 : ℝ) / 18900000)*Real.Angle.cos ((1:ℤ) • u + (-2:ℤ) • v) + ((35033 : ℝ) / 175000)*Real.Angle.cos ((1:ℤ) • u + (-1:ℤ) • v) + ((35033 : ℝ) / 175000)*Real.Angle.cos ((1:ℤ) • u + (0:ℤ) • v) + ((239123 : ℝ) / 18900000)*Real.Angle.cos ((1:ℤ) • u + (1:ℤ) • v) + ((60877 : ℝ) / 18900000)*Real.Angle.cos ((2:ℤ) • u + (-4:ℤ) • v) + ((-2467 : ℝ) / 350000)*Real.Angle.cos ((2:ℤ) • u + (-2:ℤ) • v) + ((239123 : ℝ) / 18900000)*Real.Angle.cos ((2:ℤ) • u + (-1:ℤ) • v) + ((-2467 : ℝ) / 350000)*Real.Angle.cos ((2:ℤ) • u + (0:ℤ) • v) + ((60877 : ℝ) / 18900000)*Real.Angle.cos ((2:ℤ) • u + (2:ℤ) • v) + ((-1 : ℝ) / 18750)*Real.Angle.cos ((3:ℤ) • u + (-6:ℤ) • v) + ((-37 : ℝ) / 60000)*Real.Angle.cos ((3:ℤ) • u + (-3:ℤ) • v) + ((-37 : ℝ) / 60000)*Real.Angle.cos ((3:ℤ) • u + (0:ℤ) • v) + ((-1 : ℝ) / 18750)*Real.Angle.cos ((3:ℤ) • u + (3:ℤ) • v) + ((60877 : ℝ) / 18900000)*Real.Angle.cos ((4:ℤ) • u + (-2:ℤ) • v) + ((-1 : ℝ) / 18750)*Real.Angle.cos ((6:ℤ) • u + (-3:ℤ) • v)
theorem h0_continuous : Continuous (fun uv : Real.Angle × Real.Angle => h0 uv.1 uv.2) := by unfold h0; fun_prop
def hr0 (u v : ℝ) : ℝ := ((128153 : ℝ) / 525000)*cos ((0 : ℝ)*u+(0 : ℝ)*v) + ((35033 : ℝ) / 175000)*cos ((0 : ℝ)*u+(1 : ℝ)*v) + ((-2467 : ℝ) / 350000)*cos ((0 : ℝ)*u+(2 : ℝ)*v) + ((-37 : ℝ) / 60000)*cos ((0 : ℝ)*u+(3 : ℝ)*v) + ((239123 : ℝ) / 18900000)*cos ((1 : ℝ)*u+(-2 : ℝ)*v) + ((35033 : ℝ) / 175000)*cos ((1 : ℝ)*u+(-1 : ℝ)*v) + ((35033 : ℝ) / 175000)*cos ((1 : ℝ)*u+(0 : ℝ)*v) + ((239123 : ℝ) / 18900000)*cos ((1 : ℝ)*u+(1 : ℝ)*v) + ((60877 : ℝ) / 18900000)*cos ((2 : ℝ)*u+(-4 : ℝ)*v) + ((-2467 : ℝ) / 350000)*cos ((2 : ℝ)*u+(-2 : ℝ)*v) + ((239123 : ℝ) / 18900000)*cos ((2 : ℝ)*u+(-1 : ℝ)*v) + ((-2467 : ℝ) / 350000)*cos ((2 : ℝ)*u+(0 : ℝ)*v) + ((60877 : ℝ) / 18900000)*cos ((2 : ℝ)*u+(2 : ℝ)*v) + ((-1 : ℝ) / 18750)*cos ((3 : ℝ)*u+(-6 : ℝ)*v) + ((-37 : ℝ) / 60000)*cos ((3 : ℝ)*u+(-3 : ℝ)*v) + ((-37 : ℝ) / 60000)*cos ((3 : ℝ)*u+(0 : ℝ)*v) + ((-1 : ℝ) / 18750)*cos ((3 : ℝ)*u+(3 : ℝ)*v) + ((60877 : ℝ) / 18900000)*cos ((4 : ℝ)*u+(-2 : ℝ)*v) + ((-1 : ℝ) / 18750)*cos ((6 : ℝ)*u+(-3 : ℝ)*v)
theorem h0_coe (u v : ℝ) : h0 (u : Real.Angle) (v : Real.Angle) = hr0 u v := by
  unfold h0 hr0
  simp only [← Real.Angle.coe_zsmul, ← Real.Angle.coe_add, Real.Angle.cos_coe, zsmul_eq_mul, Int.cast_ofNat, Int.cast_neg]
  norm_num
theorem hr0_poly (u v : ℝ) : (18900000 : ℝ)*hr0 u v = EndpointRanges.poly0 (cos (u/2)) (cos (v-u/2)) := by
  unfold hr0 EndpointRanges.poly0
  simp only [mn0_0, mn0_1, mn0_2, mn0_3, mn1_m2, mn1_m1, mn1_0, mn1_1, mn2_m4, mn2_m2, mn2_m1, mn2_0, mn2_2, mn3_m6, mn3_m3, mn3_0, mn3_3, mn4_m2, mn6_m3]
  simp only [tc0, tc1, tc2, tc3, tc4, tc6, tc9]
  ring
theorem hr0_complement (u v : ℝ) : (9450000 : ℝ)*(((86913 : ℝ) / 100000)-hr0 u v) = EndpointRanges.poly1 (cos (u/2)) (cos (v-u/2)) := by
  have h := hr0_poly u v
  unfold EndpointRanges.poly0 at h
  unfold EndpointRanges.poly1
  linarith only [h]
def h1 (u v : Real.Angle) : ℝ := ((3121 : ℝ) / 75000)*Real.Angle.cos ((0:ℤ) • u + (0:ℤ) • v) + ((-239123 : ℝ) / 12600000)*Real.Angle.cos ((0:ℤ) • u + (1:ℤ) • v) + ((-60877 : ℝ) / 12600000)*Real.Angle.cos ((0:ℤ) • u + (2:ℤ) • v) + ((1 : ℝ) / 12500)*Real.Angle.cos ((0:ℤ) • u + (3:ℤ) • v) + ((-239123 : ℝ) / 12600000)*Real.Angle.cos ((1:ℤ) • u + (-1:ℤ) • v) + ((7401 : ℝ) / 175000)*Real.Angle.cos ((1:ℤ) • u + (0:ℤ) • v) + ((-621 : ℝ) / 200000)*Real.Angle.cos ((1:ℤ) • u + (2:ℤ) • v) + ((-60877 : ℝ) / 12600000)*Real.Angle.cos ((2:ℤ) • u + (-2:ℤ) • v) + ((7401 : ℝ) / 350000)*Real.Angle.cos ((2:ℤ) • u + (0:ℤ) • v) + ((1 : ℝ) / 12500)*Real.Angle.cos ((3:ℤ) • u + (-3:ℤ) • v) + ((-621 : ℝ) / 200000)*Real.Angle.cos ((3:ℤ) • u + (-2:ℤ) • v) + ((37 : ℝ) / 20000)*Real.Angle.cos ((3:ℤ) • u + (0:ℤ) • v) + ((621 : ℝ) / 200000)*Real.Angle.cos ((3:ℤ) • u + (1:ℤ) • v) + ((621 : ℝ) / 200000)*Real.Angle.cos ((4:ℤ) • u + (-1:ℤ) • v)
theorem h1_continuous : Continuous (fun uv : Real.Angle × Real.Angle => h1 uv.1 uv.2) := by unfold h1; fun_prop
def hr1 (u v : ℝ) : ℝ := ((3121 : ℝ) / 75000)*cos ((0 : ℝ)*u+(0 : ℝ)*v) + ((-239123 : ℝ) / 12600000)*cos ((0 : ℝ)*u+(1 : ℝ)*v) + ((-60877 : ℝ) / 12600000)*cos ((0 : ℝ)*u+(2 : ℝ)*v) + ((1 : ℝ) / 12500)*cos ((0 : ℝ)*u+(3 : ℝ)*v) + ((-239123 : ℝ) / 12600000)*cos ((1 : ℝ)*u+(-1 : ℝ)*v) + ((7401 : ℝ) / 175000)*cos ((1 : ℝ)*u+(0 : ℝ)*v) + ((-621 : ℝ) / 200000)*cos ((1 : ℝ)*u+(2 : ℝ)*v) + ((-60877 : ℝ) / 12600000)*cos ((2 : ℝ)*u+(-2 : ℝ)*v) + ((7401 : ℝ) / 350000)*cos ((2 : ℝ)*u+(0 : ℝ)*v) + ((1 : ℝ) / 12500)*cos ((3 : ℝ)*u+(-3 : ℝ)*v) + ((-621 : ℝ) / 200000)*cos ((3 : ℝ)*u+(-2 : ℝ)*v) + ((37 : ℝ) / 20000)*cos ((3 : ℝ)*u+(0 : ℝ)*v) + ((621 : ℝ) / 200000)*cos ((3 : ℝ)*u+(1 : ℝ)*v) + ((621 : ℝ) / 200000)*cos ((4 : ℝ)*u+(-1 : ℝ)*v)
theorem h1_coe (u v : ℝ) : h1 (u : Real.Angle) (v : Real.Angle) = hr1 u v := by
  unfold h1 hr1
  simp only [← Real.Angle.coe_zsmul, ← Real.Angle.coe_add, Real.Angle.cos_coe, zsmul_eq_mul, Int.cast_ofNat, Int.cast_neg]
  norm_num
theorem hr1_poly (u v : ℝ) : (6300000 : ℝ)*hr1 u v = EndpointRanges.poly2 (cos (u/2)) (cos (v-u/2)) := by
  unfold hr1 EndpointRanges.poly2
  simp only [mn0_0, mn0_1, mn0_2, mn0_3, mn1_m1, mn1_0, mn1_2, mn2_m2, mn2_0, mn3_m3, mn3_m2, mn3_0, mn3_1, mn4_m1]
  simp only [tc0, tc1, tc2, tc3, tc4, tc6, tc7]
  ring
theorem hr1_complement (u v : ℝ) : (1575000 : ℝ)*(((13087 : ℝ) / 100000)-hr1 u v) = EndpointRanges.poly3 (cos (u/2)) (cos (v-u/2)) := by
  have h := hr1_poly u v
  unfold EndpointRanges.poly2 at h
  unfold EndpointRanges.poly3
  linarith only [h]

#print axioms hr0_poly
#print axioms hr1_poly
#print axioms h0_continuous
#print axioms h1_continuous
end
end EndpointTrig
