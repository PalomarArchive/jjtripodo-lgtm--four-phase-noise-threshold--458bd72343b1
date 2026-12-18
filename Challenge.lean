module
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
@[expose] public section

namespace Endpoint
/-- The response atoms obtained from the allowed observations in `F` followed by
continuous [0,1]-valued decoders. -/
def boundedAtoms {X Y : Type} [TopologicalSpace Y] (F : Set (X → Y)) :
    Set (X → ℝ) :=
  {f | ∃ A ∈ F, ∃ h : Y → ℝ, Continuous h ∧
    (∀ y, h y ∈ Set.Icc (0:ℝ) 1) ∧ f = h ∘ A}


end Endpoint

namespace EndpointLower
/-- An integer character with three winding numbers, in relative-phase coordinates. -/
def obs {T : Type} [AddCommGroup T] (k : ℤ × ℤ × ℤ) (x : T × T × T) :=
  k.1 • x.1 + k.2.1 • x.2.1 + k.2.2 • x.2.2


end EndpointLower

namespace EndpointUniform
/-- Pointwise-uniform closure of the convex hull: one convex combination must
approximate all input points at each requested positive tolerance. -/
def uniformHull {X : Type*} (S : Set (X → ℝ)) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g ∈ convexHull ℝ S, ∀ x, |g x-f x| ≤ ε


end EndpointUniform

namespace EndpointAssembly
noncomputable section
/-- A single circular phase modulo 2π. -/
abbrev A := Real.Angle
/-- Four phases modulo common phase, with the first phase set to zero. -/
abbrev X := A × A × A
/-- Integer coefficients of a character in the phase-zero gauge. -/
abbrev I := ℤ × ℤ × ℤ

/-- All ordered pairs of integer characters, with no bound on coefficients. -/
def maps : Set (X → A × A) :=
  Set.range fun ab : I × I => fun x => (EndpointLower.obs ab.1 x, EndpointLower.obs ab.2 x)

/-- All bounded continuous two-character responses on the four-phase quotient. -/
abbrev atoms : Set (X → ℝ) := Endpoint.boundedAtoms maps

/-- Normalized four-phase intensity with weight `t` on the constant response 1/2. -/
def squaredIntensity (t : ℝ) (x : Real.Angle × Real.Angle × Real.Angle) : ℝ :=
  (1-t) * ((1 + x.1.cos + x.2.1.cos + x.2.2.cos)^2 +
    (x.1.sin + x.2.1.sin + x.2.2.sin)^2) / 16 + t/2


end
end EndpointAssembly

namespace EndpointTheorem
noncomputable section
/-- On the closed physical noise interval [0,1], a uniformly approximable
two-character mixture exists exactly at and above noise 1/7. -/
theorem exact_threshold {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    EndpointUniform.uniformHull EndpointAssembly.atoms (EndpointAssembly.squaredIntensity t)
      ↔ 1/7 ≤ t := by sorry
end
end EndpointTheorem
