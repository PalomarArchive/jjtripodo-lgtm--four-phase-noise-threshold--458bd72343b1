module
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Lower
@[expose] public section

namespace EndpointLower
noncomputable section
theorem period_ne_zero : (2 * Real.pi : ℝ) ≠ 0 :=
  mul_ne_zero two_ne_zero Real.pi_ne_zero

def thirdAngles : F →+ Real.Angle :=
  (AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero period_ne_zero).toAddMonoidHom.comp
    (ZMod.toAddCircle (N := 3))

private theorem thirdAngles_one :
    thirdAngles 1 = ((2 * Real.pi / 3 : ℝ) : Real.Angle) := by
  change AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero period_ne_zero
    (ZMod.toAddCircle ((1 : ℕ) : ZMod 3)) = _
  rw [ZMod.toAddCircle_natCast, AddCircle.equivAddCircle_apply_mk]
  simp only [Nat.cast_one]
  change ((1 / 3 * ((1 : ℝ)⁻¹ * (2 * Real.pi)) : ℝ) : Real.Angle) = _
  congr 1
  ring

private theorem thirdAngles_two :
    thirdAngles 2 = ((4 * Real.pi / 3 : ℝ) : Real.Angle) := by
  change AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero period_ne_zero
    (ZMod.toAddCircle ((2 : ℕ) : ZMod 3)) = _
  rw [ZMod.toAddCircle_natCast, AddCircle.equivAddCircle_apply_mk]
  change ((2 / 3 * ((1 : ℝ)⁻¹ * (2 * Real.pi)) : ℝ) : Real.Angle) = _
  congr 1
  ring

theorem concreteCircleThreshold {t : ℝ}
    (ht : intensity Real.Angle.cos t ∈ closedConvexHull ℝ (admissible Real.Angle)) :
    1/7 ≤ t := by
  refine intensityThreshold thirdAngles Real.Angle.cos ?_ ?_ ?_ ht
  · simp
  · rw [thirdAngles_one, Real.Angle.cos_coe,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [thirdAngles_two, Real.Angle.cos_coe,
      show 4 * Real.pi / 3 = 2 * Real.pi - (Real.pi - Real.pi / 3) by ring,
      Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
end
end EndpointLower
#print axioms EndpointLower.concreteCircleThreshold
