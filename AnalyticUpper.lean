module
public import TrigCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
@[expose] public section

namespace EndpointAnalyticUpper
open EndpointTrig
noncomputable section
abbrev A := Real.Angle
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

private def loss (t : A) : ℝ := 1-t.cos

private theorem loss_nonneg (t : A) : 0 ≤ loss t := by
  unfold loss
  rw [← Real.Angle.coe_toReal t, Real.Angle.cos_coe]
  exact sub_nonneg.mpr (Real.cos_le_one _)

private theorem loss2 (t : A) : loss ((2 : ℤ) • t) ≤ 4 * loss t := by
  unfold loss
  rw [two_zsmul, Real.Angle.cos_add]
  nlinarith only [Real.Angle.cos_sq_add_sin_sq t, sq_nonneg (1-t.cos)]

private theorem loss3 (t : A) : loss ((3 : ℤ) • t) ≤ 9 * loss t := by
  unfold loss
  rw [show (3 : ℤ) • t = t+t+t by abel_nf]
  simp only [Real.Angle.cos_add, Real.Angle.sin_add]
  have h := congrArg (fun x : ℝ => t.cos * x) (Real.Angle.cos_sq_add_sin_sq t)
  have hc : -1 ≤ t.cos := by
    rw [← Real.Angle.coe_toReal t, Real.Angle.cos_coe]
    exact Real.neg_one_le_cos _
  have ht : 0 ≤ (t.cos+2) * (1-t.cos)^2 :=
    mul_nonneg (by linarith only [hc]) (sq_nonneg _)
  nlinarith only [h,ht]

private theorem aLoss (t : A) :
    0 ≤ 35033/175000 * loss t - 2467/350000 * loss ((2:ℤ) • t) -
      37/60000 * loss ((3:ℤ) • t) := by
  have h₂ := mul_le_mul_of_nonneg_left (loss2 t) (by norm_num : (0:ℝ) ≤ 2467/350000)
  have h₃ := mul_le_mul_of_nonneg_left (loss3 t) (by norm_num : (0:ℝ) ≤ 37/60000)
  linarith only [h₂,h₃,loss_nonneg t]

private theorem bLoss (t : A) :
    0 ≤ 239123/18900000 * loss t + 60877/18900000 * loss ((2:ℤ) • t) -
      1/18750 * loss ((3:ℤ) • t) := by
  have h₃ := mul_le_mul_of_nonneg_left (loss3 t) (by norm_num : (0:ℝ) ≤ 1/18750)
  linarith only [h₃,loss_nonneg t,loss_nonneg ((2:ℤ) • t)]

theorem h0_le (u v : A) : EndpointTrig.h0 u v ≤ 86913 / 100000 := by
  unfold EndpointTrig.h0
  have e0 : Real.Angle.cos ((0:ℤ) • u + (2:ℤ) • v) = Real.Angle.cos ((2:ℤ) • ((0:ℤ) • u + (1:ℤ) • v)) := by
    congr 1
    abel_nf
  have e1 : Real.Angle.cos ((0:ℤ) • u + (3:ℤ) • v) = Real.Angle.cos ((3:ℤ) • ((0:ℤ) • u + (1:ℤ) • v)) := by
    congr 1
    abel_nf
  have e2 : Real.Angle.cos ((2:ℤ) • u + (-4:ℤ) • v) = Real.Angle.cos ((2:ℤ) • ((1:ℤ) • u + (-2:ℤ) • v)) := by
    congr 1
    abel_nf
  have e3 : Real.Angle.cos ((2:ℤ) • u + (-2:ℤ) • v) = Real.Angle.cos ((2:ℤ) • ((1:ℤ) • u + (-1:ℤ) • v)) := by
    congr 1
    abel_nf
  have e4 : Real.Angle.cos ((2:ℤ) • u + (0:ℤ) • v) = Real.Angle.cos ((2:ℤ) • ((1:ℤ) • u + (0:ℤ) • v)) := by
    congr 1
    abel_nf
  have e5 : Real.Angle.cos ((2:ℤ) • u + (2:ℤ) • v) = Real.Angle.cos ((2:ℤ) • ((1:ℤ) • u + (1:ℤ) • v)) := by
    congr 1
    abel_nf
  have e6 : Real.Angle.cos ((3:ℤ) • u + (-6:ℤ) • v) = Real.Angle.cos ((3:ℤ) • ((1:ℤ) • u + (-2:ℤ) • v)) := by
    congr 1
    abel_nf
  have e7 : Real.Angle.cos ((3:ℤ) • u + (-3:ℤ) • v) = Real.Angle.cos ((3:ℤ) • ((1:ℤ) • u + (-1:ℤ) • v)) := by
    congr 1
    abel_nf
  have e8 : Real.Angle.cos ((3:ℤ) • u + (0:ℤ) • v) = Real.Angle.cos ((3:ℤ) • ((1:ℤ) • u + (0:ℤ) • v)) := by
    congr 1
    abel_nf
  have e9 : Real.Angle.cos ((3:ℤ) • u + (3:ℤ) • v) = Real.Angle.cos ((3:ℤ) • ((1:ℤ) • u + (1:ℤ) • v)) := by
    congr 1
    abel_nf
  have e10 : Real.Angle.cos ((4:ℤ) • u + (-2:ℤ) • v) = Real.Angle.cos ((2:ℤ) • ((2:ℤ) • u + (-1:ℤ) • v)) := by
    congr 1
    abel_nf
  have e11 : Real.Angle.cos ((6:ℤ) • u + (-3:ℤ) • v) = Real.Angle.cos ((3:ℤ) • ((2:ℤ) • u + (-1:ℤ) • v)) := by
    congr 1
    abel_nf
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, zero_zsmul, add_zero, zero_add, Real.Angle.cos_zero]
  have H0 := aLoss ((0:ℤ) • u + (1:ℤ) • v)
  have H1 := aLoss ((1:ℤ) • u + (-1:ℤ) • v)
  have H2 := aLoss ((1:ℤ) • u + (0:ℤ) • v)
  have H3 := bLoss ((1:ℤ) • u + (-2:ℤ) • v)
  have H4 := bLoss ((1:ℤ) • u + (1:ℤ) • v)
  have H5 := bLoss ((2:ℤ) • u + (-1:ℤ) • v)
  simp only [loss, zero_zsmul, add_zero, zero_add] at H0 H1 H2 H3 H4 H5
  simp only [one_zsmul] at *
  linarith only [H0, H1, H2, H3, H4, H5]
end
end EndpointAnalyticUpper
#print axioms EndpointAnalyticUpper.h0_le

