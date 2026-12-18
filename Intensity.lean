module
public import Lower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
@[expose] public section
namespace EndpointAssembly
noncomputable section
def squaredIntensity (t : ℝ) (x : Real.Angle × Real.Angle × Real.Angle) : ℝ :=
  (1-t) * ((1 + x.1.cos + x.2.1.cos + x.2.2.cos)^2 +
    (x.1.sin + x.2.1.sin + x.2.2.sin)^2) / 16 + t/2

theorem squaredIntensity_eq (t : ℝ) : squaredIntensity t =
    EndpointLower.intensity Real.Angle.cos t := by
  funext x
  have h : (1 + x.1.cos + x.2.1.cos + x.2.2.cos)^2 +
    (x.1.sin + x.2.1.sin + x.2.2.sin)^2 =
    4 + 2*(x.1.cos+x.2.1.cos+x.2.2.cos +
      (x.1.cos*x.2.1.cos + x.1.sin*x.2.1.sin) +
      (x.1.cos*x.2.2.cos + x.1.sin*x.2.2.sin) +
      (x.2.1.cos*x.2.2.cos + x.2.1.sin*x.2.2.sin)) := by
    nlinarith only [x.1.cos_sq_add_sin_sq,x.2.1.cos_sq_add_sin_sq,x.2.2.cos_sq_add_sin_sq]
  simp only [squaredIntensity, EndpointLower.intensity,h,Real.Angle.cos_neg,
    sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.sin_neg, Real.Angle.cos_zero, Real.Angle.sin_zero]
  ring
end
end EndpointAssembly
#print axioms EndpointAssembly.squaredIntensity_eq

