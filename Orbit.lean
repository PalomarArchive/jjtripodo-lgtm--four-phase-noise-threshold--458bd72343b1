module
public import TrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Lower
@[expose] public section
namespace EndpointOrbit
open EndpointTrig
open scoped BigOperators
noncomputable section
abbrev A := Real.Angle
abbrev X := A × A × A
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 4096
set_option maxHeartbeats 0
def perm : Fin 24 → Fin 4 → Fin 4 := ![![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1], ![0,3,1,2], ![0,3,2,1], ![1,0,2,3], ![1,0,3,2], ![1,2,0,3], ![1,2,3,0], ![1,3,0,2], ![1,3,2,0], ![2,0,1,3], ![2,0,3,1], ![2,1,0,3], ![2,1,3,0], ![2,3,0,1], ![2,3,1,0], ![3,0,1,2], ![3,0,2,1], ![3,1,0,2], ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]
def phases (x : X) : Fin 4 → A := ![0,x.1,x.2.1,x.2.2]
def u (p : Fin 24) (x : X) : A := phases x (perm p 2) - phases x (perm p 3)
def v0 (p : Fin 24) (x : X) : A := phases x (perm p 1) - phases x (perm p 3)
def v1 (p : Fin 24) (x : X) : A := phases x (perm p 0) - (2 : ℤ) • phases x (perm p 1) + phases x (perm p 2)
private theorem norm_0_0 (x : X) : h0 (u 0 x) (v0 0 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
  change h0 (x.2.1 - x.2.2) (x.1 - x.2.2) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (1 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (2 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (3 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (-2 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (-1 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (1 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (-4 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (-2 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (-1 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (2 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (-6 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (-3 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (3 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - x.2.2) + (-2 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.1 - x.2.2) + (-3 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_1 (x : X) : h0 (u 1 x) (v0 1 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
  change h0 (x.2.2 - x.2.1) (x.1 - x.2.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (1 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (2 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (3 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (-2 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (-1 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (1 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (-4 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (-2 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (-1 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (2 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (-6 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (-3 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (3 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - x.2.1) + (-2 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.2 - x.2.1) + (-3 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_2 (x : X) : h0 (u 2 x) (v0 2 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
  change h0 (x.1 - x.2.2) (x.2.1 - x.2.2) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (1 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (2 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (3 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (-2 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (-1 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (1 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (-4 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (-2 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (-1 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (2 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (-6 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (-3 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (3 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.1 - x.2.2) + (-2 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.1 - x.2.2) + (-3 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_3 (x : X) : h0 (u 3 x) (v0 3 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
  change h0 (x.2.2 - x.1) (x.2.1 - x.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (1 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (2 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (3 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (-2 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (-1 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (1 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (-4 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (-2 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (-1 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (2 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (-6 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (-3 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (3 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - x.1) + (-2 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.2 - x.1) + (-3 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_4 (x : X) : h0 (u 4 x) (v0 4 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
  change h0 (x.1 - x.2.1) (x.2.2 - x.2.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (1 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (2 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (3 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (-2 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (-1 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (1 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (-4 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (-2 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (-1 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (2 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (-6 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (-3 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (3 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.1 - x.2.1) + (-2 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.1 - x.2.1) + (-3 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_5 (x : X) : h0 (u 5 x) (v0 5 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
  change h0 (x.2.1 - x.1) (x.2.2 - x.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (1 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (2 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (3 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (-2 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (-1 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (1 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (-4 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (-2 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (-1 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (2 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (-6 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (-3 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (3 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - x.1) + (-2 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.1 - x.1) + (-3 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_6 (x : X) : h0 (u 6 x) (v0 6 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
  change h0 (x.2.1 - x.2.2) ((0 : Real.Angle) - x.2.2) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (1 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (2 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (3 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (-1 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (1 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (-4 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (-1 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (2 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (-6 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (-3 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (3 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - x.2.2) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.1 - x.2.2) + (-3 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_7 (x : X) : h0 (u 7 x) (v0 7 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
  change h0 (x.2.2 - x.2.1) ((0 : Real.Angle) - x.2.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (1 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (2 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (3 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (-1 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (1 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (-4 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (-1 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (2 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (-6 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (-3 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (3 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - x.2.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.2 - x.2.1) + (-3 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_8 (x : X) : h0 (u 8 x) (v0 8 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
  change h0 ((0 : Real.Angle) - x.2.2) (x.2.1 - x.2.2) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (1 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (2 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (3 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-2 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-1 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (1 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-4 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-2 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-1 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (2 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-6 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-3 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (3 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-2 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-3 : ℤ) • (x.2.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_9 (x : X) : h0 (u 9 x) (v0 9 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
  change h0 (x.2.2 - (0 : Real.Angle)) (x.2.1 - (0 : Real.Angle)) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-4 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-6 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_10 (x : X) : h0 (u 10 x) (v0 10 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
  change h0 ((0 : Real.Angle) - x.2.1) (x.2.2 - x.2.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (1 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (2 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (3 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-2 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-1 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (1 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-4 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-2 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-1 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (2 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-6 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-3 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (3 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-2 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-3 : ℤ) • (x.2.2 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_11 (x : X) : h0 (u 11 x) (v0 11 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
  change h0 (x.2.1 - (0 : Real.Angle)) (x.2.2 - (0 : Real.Angle)) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-4 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-6 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_12 (x : X) : h0 (u 12 x) (v0 12 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
  change h0 (x.1 - x.2.2) ((0 : Real.Angle) - x.2.2) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (1 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (2 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (3 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (-1 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (1 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (-4 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (-1 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (2 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (-6 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (-3 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (3 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.1 - x.2.2) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.1 - x.2.2) + (-3 : ℤ) • ((0 : Real.Angle) - x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_13 (x : X) : h0 (u 13 x) (v0 13 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
  change h0 (x.2.2 - x.1) ((0 : Real.Angle) - x.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (1 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (2 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (3 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (-1 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (1 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (-4 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (-1 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (2 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (-6 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (-3 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (3 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - x.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.2 - x.1) + (-3 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_14 (x : X) : h0 (u 14 x) (v0 14 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
  change h0 ((0 : Real.Angle) - x.2.2) (x.1 - x.2.2) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (1 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (2 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (3 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-2 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-1 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (1 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-4 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-2 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-1 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (2 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-6 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-3 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (3 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-2 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-3 : ℤ) • (x.1 - x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_15 (x : X) : h0 (u 15 x) (v0 15 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
  change h0 (x.2.2 - (0 : Real.Angle)) (x.1 - (0 : Real.Angle)) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (1 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (2 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (3 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-2 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-1 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (1 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-4 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-2 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-1 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (2 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-6 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-3 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (3 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-2 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-3 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_16 (x : X) : h0 (u 16 x) (v0 16 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
  change h0 ((0 : Real.Angle) - x.1) (x.2.2 - x.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (1 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (2 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (3 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (-2 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (-1 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (1 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (-4 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (-2 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (-1 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (2 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (-6 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (-3 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (3 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.1) + (-2 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • ((0 : Real.Angle) - x.1) + (-3 : ℤ) • (x.2.2 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_17 (x : X) : h0 (u 17 x) (v0 17 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
  change h0 (x.1 - (0 : Real.Angle)) (x.2.2 - (0 : Real.Angle)) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (-4 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (-6 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.2 - (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_18 (x : X) : h0 (u 18 x) (v0 18 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
  change h0 (x.1 - x.2.1) ((0 : Real.Angle) - x.2.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (1 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (2 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (3 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (-1 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (1 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (-4 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (-1 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (2 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (-6 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (-3 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (3 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.1 - x.2.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.1 - x.2.1) + (-3 : ℤ) • ((0 : Real.Angle) - x.2.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_19 (x : X) : h0 (u 19 x) (v0 19 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
  change h0 (x.2.1 - x.1) ((0 : Real.Angle) - x.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (1 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (2 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (3 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (-1 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (1 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (-4 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (-1 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (2 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (-6 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (-3 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (3 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - x.1) + (-2 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.1 - x.1) + (-3 : ℤ) • ((0 : Real.Angle) - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_20 (x : X) : h0 (u 20 x) (v0 20 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
  change h0 ((0 : Real.Angle) - x.2.1) (x.1 - x.2.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (1 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (2 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (3 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-2 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-1 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (1 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-4 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-2 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-1 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (2 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-6 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-3 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (3 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-2 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-3 : ℤ) • (x.1 - x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_21 (x : X) : h0 (u 21 x) (v0 21 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
  change h0 (x.2.1 - (0 : Real.Angle)) (x.1 - (0 : Real.Angle)) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-4 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-6 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_22 (x : X) : h0 (u 22 x) (v0 22 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
  change h0 ((0 : Real.Angle) - x.1) (x.2.1 - x.1) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (1 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (2 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (3 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (-2 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (-1 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (1 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (-4 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (-2 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (-1 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (2 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (-6 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (-3 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (3 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.1) + (-2 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • ((0 : Real.Angle) - x.1) + (-3 : ℤ) • (x.2.1 - x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_0_23 (x : X) : h0 (u 23 x) (v0 23 x) = ((128153 : ℝ) / 525000) * Real.Angle.cos ((0 : Real.Angle)) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((35033 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((239123 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-2467 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-37 : ℝ) / 60000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) + ((60877 : ℝ) / 18900000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-1 : ℝ) / 18750) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
  change h0 (x.1 - (0 : Real.Angle)) (x.2.1 - (0 : Real.Angle)) = _
  unfold h0
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (-4 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (-6 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h14 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h15 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h16 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h17 : Real.Angle.cos ((4 : ℤ) • (x.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h18 : Real.Angle.cos ((6 : ℤ) • (x.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.1 - (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem norm_1_0 (x : X) : h1 (u 0 x) (v1 0 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
  change h1 (x.2.1 - x.2.2) ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (-3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - x.2.2) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_1 (x : X) : h1 (u 1 x) (v1 1 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
  change h1 (x.2.2 - x.2.1) ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (-3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - x.2.1) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_2 (x : X) : h1 (u 2 x) (v1 2 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
  change h1 (x.1 - x.2.2) ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (-3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.1 - x.2.2) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_3 (x : X) : h1 (u 3 x) (v1 3 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
  change h1 (x.2.2 - x.1) ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (-3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - x.1) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_4 (x : X) : h1 (u 4 x) (v1 4 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
  change h1 (x.1 - x.2.1) ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (-3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.1 - x.2.1) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_5 (x : X) : h1 (u 5 x) (v1 5 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
  change h1 (x.2.1 - x.1) ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (-3 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (-2 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - x.1) + (-1 : ℤ) • ((0 : Real.Angle) - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_6 (x : X) : h1 (u 6 x) (v1 6 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) := by
  change h1 (x.2.1 - x.2.2) (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (1 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (2 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.2.2) + (3 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (-1 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.2.2) + (2 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (-2 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (-3 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (-2 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (0 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.2.2) + (1 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - x.2.2) + (-1 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_7 (x : X) : h1 (u 7 x) (v1 7 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
  change h1 (x.2.2 - x.2.1) (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (1 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (2 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.2.1) + (3 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (-1 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.2.1) + (2 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (-2 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (-3 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (-2 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (0 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.2.1) + (1 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - x.2.1) + (-1 : ℤ) • (x.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_8 (x : X) : h1 (u 8 x) (v1 8 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) := by
  change h1 ((0 : Real.Angle) - x.2.2) (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle)) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (1 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (2 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (3 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-1 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (2 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-2 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-3 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-2 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (1 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-1 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_9 (x : X) : h1 (u 9 x) (v1 9 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
  change h1 (x.2.2 - (0 : Real.Angle)) (x.1 - (2 : ℤ) • x.2.1 + x.2.2) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (1 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (2 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (3 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-1 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (2 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-2 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-3 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-2 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (1 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-1 : ℤ) • (x.1 - (2 : ℤ) • x.2.1 + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_10 (x : X) : h1 (u 10 x) (v1 10 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
  change h1 ((0 : Real.Angle) - x.2.1) (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle)) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (1 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (2 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (3 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-1 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (2 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-2 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-3 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-2 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (1 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-1 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_11 (x : X) : h1 (u 11 x) (v1 11 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
  change h1 (x.2.1 - (0 : Real.Angle)) (x.1 - (2 : ℤ) • x.2.2 + x.2.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.1 - (2 : ℤ) • x.2.2 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_12 (x : X) : h1 (u 12 x) (v1 12 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
  change h1 (x.1 - x.2.2) (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.2) + (3 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.2) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (-3 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.2) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.1 - x.2.2) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_13 (x : X) : h1 (u 13 x) (v1 13 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
  change h1 (x.2.2 - x.1) (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - x.1) + (3 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - x.1) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (-3 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - x.1) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - x.1) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • (0 : Real.Angle) + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_14 (x : X) : h1 (u 14 x) (v1 14 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
  change h1 ((0 : Real.Angle) - x.2.2) (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle)) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.2) + (3 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.2) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-3 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.2) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.2.2) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_15 (x : X) : h1 (u 15 x) (v1 15 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
  change h1 (x.2.2 - (0 : Real.Angle)) (x.2.1 - (2 : ℤ) • x.1 + x.2.2) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.2 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • x.1 + x.2.2)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_16 (x : X) : h1 (u 16 x) (v1 16 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
  change h1 ((0 : Real.Angle) - x.1) (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle)) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (3 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (-3 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.1) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_17 (x : X) : h1 (u 17 x) (v1 17 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
  change h1 (x.1 - (0 : Real.Angle)) (x.2.1 - (2 : ℤ) • x.2.2 + x.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-4 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (-6 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (4 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.1 - (2 : ℤ) • x.2.2 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_18 (x : X) : h1 (u 18 x) (v1 18 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
  change h1 (x.1 - x.2.1) (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - x.2.1) + (3 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - x.2.1) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (-3 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.1 - x.2.1) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.1 - x.2.1) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_19 (x : X) : h1 (u 19 x) (v1 19 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
  change h1 (x.2.1 - x.1) (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - x.1) + (3 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - x.1) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (-3 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - x.1) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - x.1) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • (0 : Real.Angle) + x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_20 (x : X) : h1 (u 20 x) (v1 20 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
  change h1 ((0 : Real.Angle) - x.2.1) (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle)) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.2.1) + (3 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.2.1) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-3 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.2.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.2.1) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.2.1) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_21 (x : X) : h1 (u 21 x) (v1 21 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.2.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.2.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.2.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
  change h1 (x.2.1 - (0 : Real.Angle)) (x.2.2 - (2 : ℤ) • x.1 + x.2.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((1 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-3 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((6 : ℤ) • x.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (1 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((3 : ℤ) • x.2.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.2.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • x.1 + x.2.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (3 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_22 (x : X) : h1 (u 22 x) (v1 22 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
  change h1 ((0 : Real.Angle) - x.1) (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle)) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • ((0 : Real.Angle) - x.1) + (3 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • ((0 : Real.Angle) - x.1) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((2 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (-3 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • ((0 : Real.Angle) - x.1) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • ((0 : Real.Angle) - x.1) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + (0 : Real.Angle))) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    rw [← Real.Angle.cos_neg ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2)]
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem norm_1_23 (x : X) : h1 (u 23 x) (v1 23 x) = ((3121 : ℝ) / 75000) * Real.Angle.cos ((0 : Real.Angle)) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((1 : ℝ) / 12500) * Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) + ((-239123 : ℝ) / 12600000) * Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) + ((7401 : ℝ) / 175000) * Real.Angle.cos ((1 : ℤ) • x.1) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) + ((-60877 : ℝ) / 12600000) * Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((7401 : ℝ) / 350000) * Real.Angle.cos ((2 : ℤ) • x.1) + ((1 : ℝ) / 12500) * Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) + ((-621 : ℝ) / 200000) * Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) + ((37 : ℝ) / 20000) * Real.Angle.cos ((3 : ℤ) • x.1) + ((621 : ℝ) / 200000) * Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) + ((621 : ℝ) / 200000) * Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
  change h1 (x.1 - (0 : Real.Angle)) (x.2.2 - (2 : ℤ) • x.2.1 + x.1) = _
  unfold h1
  have h0 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((0 : Real.Angle)) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h1 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h2 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h3 : Real.Angle.cos ((0 : ℤ) • (x.1 - (0 : Real.Angle)) + (3 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-6 : ℤ) • x.2.1 + (3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h4 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h5 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h6 : Real.Angle.cos ((1 : ℤ) • (x.1 - (0 : Real.Angle)) + (2 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (-4 : ℤ) • x.2.1 + (2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h7 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h8 : Real.Angle.cos ((2 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((2 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h9 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (-3 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((6 : ℤ) • x.2.1 + (-3 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h10 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (-2 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((1 : ℤ) • x.1 + (4 : ℤ) • x.2.1 + (-2 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h11 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (0 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h12 : Real.Angle.cos ((3 : ℤ) • (x.1 - (0 : Real.Angle)) + (1 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((4 : ℤ) • x.1 + (-2 : ℤ) • x.2.1 + (1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  have h13 : Real.Angle.cos ((4 : ℤ) • (x.1 - (0 : Real.Angle)) + (-1 : ℤ) • (x.2.2 - (2 : ℤ) • x.2.1 + x.1)) = Real.Angle.cos ((3 : ℤ) • x.1 + (2 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) := by
    congr 1
    try simp only [zero_zsmul, zero_add, add_zero]
    all_goals abel_nf
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem expand24 (f : Fin 24 → ℝ) : (∑ i : Fin 24, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (0)))))))))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals rfl

theorem exact_average (x : X) : ((∑ i : Fin 24, h0 (u i x) (v0 i x)) + (∑ i : Fin 24, h1 (u i x) (v1 i x))) / 24 = EndpointLower.intensity Real.Angle.cos (1/7) x := by
  rw [expand24, expand24]
  simp only [norm_0_0, norm_0_1, norm_0_2, norm_0_3, norm_0_4, norm_0_5, norm_0_6, norm_0_7, norm_0_8, norm_0_9, norm_0_10, norm_0_11, norm_0_12, norm_0_13, norm_0_14, norm_0_15, norm_0_16, norm_0_17, norm_0_18, norm_0_19, norm_0_20, norm_0_21, norm_0_22, norm_0_23, norm_1_0, norm_1_1, norm_1_2, norm_1_3, norm_1_4, norm_1_5, norm_1_6, norm_1_7, norm_1_8, norm_1_9, norm_1_10, norm_1_11, norm_1_12, norm_1_13, norm_1_14, norm_1_15, norm_1_16, norm_1_17, norm_1_18, norm_1_19, norm_1_20, norm_1_21, norm_1_22, norm_1_23, Real.Angle.cos_zero]
  unfold EndpointLower.intensity
  simp only [zero_sub, Real.Angle.cos_neg]
  rw [show Real.Angle.cos (x.1 - x.2.1) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.1) from by congr 1; abel]
  rw [show Real.Angle.cos (x.1 - x.2.2) = Real.Angle.cos ((1 : ℤ) • x.1 + (-1 : ℤ) • x.2.2) from by congr 1; abel]
  rw [show Real.Angle.cos (x.2.1 - x.2.2) = Real.Angle.cos ((1 : ℤ) • x.2.1 + (-1 : ℤ) • x.2.2) from by congr 1; abel]
  rw [show Real.Angle.cos (x.1) = Real.Angle.cos ((1 : ℤ) • x.1) from by congr 1; abel]
  rw [show Real.Angle.cos (x.2.1) = Real.Angle.cos ((1 : ℤ) • x.2.1) from by congr 1; abel]
  rw [show Real.Angle.cos (x.2.2) = Real.Angle.cos ((1 : ℤ) • x.2.2) from by congr 1; abel]
  ring
end
end EndpointOrbit
#print axioms EndpointOrbit.exact_average

