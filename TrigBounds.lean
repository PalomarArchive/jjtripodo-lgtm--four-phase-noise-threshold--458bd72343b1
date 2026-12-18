module
public import TrigCore
public import AnalyticUpper
public import H1QuotUpper
@[expose] public section

namespace EndpointTrig
open Real
noncomputable section
theorem h0_bounds (u v : Real.Angle) : 0 ≤ h0 u v ∧ h0 u v ≤ ((86913 : ℝ) / 100000) := by
  refine ⟨?_, EndpointAnalyticUpper.h0_le u v⟩
  rw [← Real.Angle.coe_toReal u, ← Real.Angle.coe_toReal v, h0_coe]
  have hx : cos (u.toReal/2) ∈ Set.Icc (-1:ℝ) 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have hy : cos (v.toReal-u.toReal/2) ∈ Set.Icc (-1:ℝ) 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have hl := EndpointRanges.poly0_nonneg _ _ hx hy
  rw [← hr0_poly] at hl
  linarith
theorem h1_bounds (u v : Real.Angle) : 0 ≤ h1 u v ∧ h1 u v ≤ ((13087 : ℝ) / 100000) := by
  rw [← Real.Angle.coe_toReal u, ← Real.Angle.coe_toReal v, h1_coe]
  have hx : cos (u.toReal/2) ∈ Set.Icc (-1:ℝ) 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have hy : cos (v.toReal-u.toReal/2) ∈ Set.Icc (-1:ℝ) 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have hl := EndpointRanges.poly2_nonneg _ _ hx hy
  have hu := EndpointH1Q.poly3_nonneg _ _ hx hy
  rw [← hr1_poly] at hl
  rw [← hr1_complement] at hu
  constructor <;> linarith
#print axioms h0_bounds
#print axioms h1_bounds
end
end EndpointTrig
