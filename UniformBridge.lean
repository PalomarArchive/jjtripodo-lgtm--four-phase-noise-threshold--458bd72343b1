module
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace EndpointUniform
noncomputable section

/-- A metric-free encoding of the supremum-norm closure of the convex hull. -/
def uniformHull {X : Type*} (S : Set (X → ℝ)) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g ∈ convexHull ℝ S, ∀ x, |g x-f x| ≤ ε

theorem of_pointwise_closure {X : Type*} (S : Set (X → ℝ)) {f : X → ℝ}
    (hf : uniformHull S f) : f ∈ closedConvexHull ℝ S := by
  have hnat (n : ℕ) := hf (1 / ((n : ℝ) + 1)) (by positivity)
  choose g hg hclose using hnat
  have hconv : Filter.Tendsto g Filter.atTop (nhds f) := by
    rw [tendsto_pi_nhds]
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    apply (hclose n x).trans_lt
    have hpos : 0 < (n:ℝ)+1 := by positivity
    apply (div_lt_iff₀ hpos).mpr
    have hN' : 1 < (N:ℝ)*ε := (div_lt_iff₀ hε).mp hN
    have hle : (N:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hle hε.le]
  rw [closedConvexHull_eq_closure_convexHull]
  exact mem_closure_of_tendsto hconv (Filter.Eventually.of_forall hg)

theorem finite_suffices {X : Type*} (S : Set (X → ℝ)) {f : X → ℝ}
    (hf : f ∈ convexHull ℝ S) : uniformHull S f := by
  intro ε hε
  exact ⟨f,hf,fun x => by simpa using hε.le⟩
end
end EndpointUniform
#print axioms EndpointUniform.of_pointwise_closure
#print axioms EndpointUniform.finite_suffices
