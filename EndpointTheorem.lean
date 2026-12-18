module
public import UniformBridge
public import CircleLower
public import Assembly
public import Orbit
public import Intensity
@[expose] public section

namespace EndpointTheorem
noncomputable section

theorem upperWithRanges
  (h0_continuous : Continuous (fun uv : Real.Angle × Real.Angle => EndpointTrig.h0 uv.1 uv.2))
  (h1_continuous : Continuous (fun uv : Real.Angle × Real.Angle => EndpointTrig.h1 uv.1 uv.2))
  (h0_bounds : ∀ u v : Real.Angle, 0 ≤ EndpointTrig.h0 u v ∧ EndpointTrig.h0 u v ≤ 86913 / 100000)
  (h1_bounds : ∀ u v : Real.Angle, 0 ≤ EndpointTrig.h1 u v ∧ EndpointTrig.h1 u v ≤ 13087 / 100000) :
    EndpointLower.intensity Real.Angle.cos (1/7) ∈ convexHull ℝ EndpointAssembly.atoms :=
  EndpointAssembly.build
    (fun i x => (EndpointOrbit.u i x,EndpointOrbit.v0 i x))
    (fun i x => (EndpointOrbit.u i x,EndpointOrbit.v1 i x))
    EndpointAssembly.U_maps EndpointAssembly.V_maps
    (fun uv => EndpointTrig.h0 uv.1 uv.2) (fun uv => EndpointTrig.h1 uv.1 uv.2)
    h0_continuous h1_continuous (fun uv => h0_bounds uv.1 uv.2) (fun uv => h1_bounds uv.1 uv.2)
    EndpointOrbit.exact_average

theorem thresholdWithEndpoint
    (he : EndpointLower.intensity Real.Angle.cos (1/7) ∈ convexHull ℝ EndpointAssembly.atoms)
    {t : ℝ} (ht1 : t ≤ 1) :
    EndpointAssembly.squaredIntensity t ∈ closedConvexHull ℝ EndpointAssembly.atoms ↔ 1/7 ≤ t := by
  rw [EndpointAssembly.squaredIntensity_eq]
  exact ⟨EndpointAssembly.lower_from_concrete EndpointLower.concreteCircleThreshold,
    fun ht => convexHull_subset_closedConvexHull (EndpointAssembly.monotone_from_endpoint ht ht1 he)⟩

theorem endpoint_upper :
    EndpointLower.intensity Real.Angle.cos (1/7) ∈ convexHull ℝ EndpointAssembly.atoms :=
  upperWithRanges EndpointTrig.h0_continuous EndpointTrig.h1_continuous
    EndpointTrig.h0_bounds EndpointTrig.h1_bounds

/-- Exact four-phase threshold, in the gauge with the first phase zero.
The approximation condition is the uniform closure of the convex hull
of continuous bounded two-character decoders. -/
theorem exact_threshold {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    EndpointUniform.uniformHull EndpointAssembly.atoms (EndpointAssembly.squaredIntensity t)
      ↔ 1/7 ≤ t := by
  constructor
  · intro hf
    exact (thresholdWithEndpoint endpoint_upper ht1).mp
      (EndpointUniform.of_pointwise_closure _ hf)
  · intro ht
    apply EndpointUniform.finite_suffices
    rw [EndpointAssembly.squaredIntensity_eq]
    exact EndpointAssembly.monotone_from_endpoint ht ht1 endpoint_upper

#print axioms EndpointTheorem.exact_threshold

end
end EndpointTheorem

#print axioms EndpointTheorem.upperWithRanges
#print axioms EndpointTheorem.thresholdWithEndpoint

