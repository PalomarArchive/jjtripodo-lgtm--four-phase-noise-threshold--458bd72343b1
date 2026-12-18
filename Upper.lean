module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace Endpoint
open Real
noncomputable section
def shift (u v : ℝ) := (cos (u/2),cos (v-u/2))
theorem reflectedPair (u v m n : ℝ) :
    cos (m*u+n*v) + cos ((m+n)*u-n*v) =
    2*cos ((2*m+n)*(u/2))*cos (n*(v-u/2)) := by
  rw [show m*u+n*v=(2*m+n)*(u/2)+n*(v-u/2) by ring,
      show (m+n)*u-n*v=(2*m+n)*(u/2)-n*(v-u/2) by ring,
      Real.cos_add, Real.cos_sub]
  ring
theorem hessianPSD (a b c x y : ℝ)
    (ha : 0 ≤ a - b) (hb : 0 ≤ a + b)
    (hc : 0 ≤ c - b) (hd : 0 ≤ c + b) :
    0 ≤ a*x^2 + 2*b*x*y + c*y^2 := by
  rcases le_total 0 b with h|h
  · nlinarith only [mul_nonneg h (sq_nonneg (x+y)),
      mul_nonneg ha (sq_nonneg x), mul_nonneg hc (sq_nonneg y)]
  · nlinarith only [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x-y)),
      mul_nonneg hb (sq_nonneg x), mul_nonneg hd (sq_nonneg y)]

/-- The raw coefficients are attached to an exchangeable character orbit.
A indexes a pair difference, B is the orbit of (0,1,1,-2),
and Z is the orbit of (-4,-1,2,3) or its negative. -/
def avg0 (a b c d e f : ℝ) : ℝ :=
  128153/525000 + 3*(35033/175000*a -2467/350000*b -37/60000*c
    +239123/18900000*d +60877/18900000*e -1/18750*f)
def avg1 (a b c d e f z : ℝ) : ℝ :=
  3121/75000 +7401/175000*a +7401/350000*b +37/20000*c
    +2*(-239123/12600000*d -60877/12600000*e +1/12500*f)
    -2*621/200000*z +2*621/200000*z

theorem orbitIdentity (a b c d e f z : ℝ) :
    avg0 a b c d e f + avg1 a b c d e f z = 2/7 + 9/14*a := by
  unfold avg0 avg1
  ring

/-- The unnormalized Bernstein basis is nonnegative on a closed square.
The integer certificate handles expansion and signs, outside Lean. -/
def bern (m i : ℕ) (t : ℝ) := t^i * (1-t)^(m-i)
theorem bern_nonneg (m i : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ bern m i t :=
  mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _)
theorem plaque (m n : ℕ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ i ≤ m, ∀ j ≤ n, 0 ≤ c i j)
    (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
      c i j * bern m i x * bern n j y := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (mul_nonneg
    (hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) j
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (bern_nonneg m i x hx))
    (bern_nonneg n j y hy)

/-- `F` contains all admissible factor maps X → Y. For phases these
are the two-character homomorphisms to the two-torus. -/
def boundedAtoms {X Y : Type} [TopologicalSpace Y] (F : Set (X → Y)) :
    Set (X → ℝ) :=
  {f | ∃ A ∈ F, ∃ h : Y → ℝ, Continuous h ∧
    (∀ y, h y ∈ Set.Icc (0:ℝ) 1) ∧ f = h ∘ A}

theorem packet {X Y : Type} [TopologicalSpace Y]
    (F : Set (X → Y)) (A : Fin 24 → X → Y) (hA : ∀ i, A i ∈ F)
    (h : Y → ℝ) (hc : Continuous h) (w : ℝ) (hw : 0 < w)
    (hb : ∀ y, 0 ≤ h y ∧ h y ≤ w) :
    (fun x => (∑ i, h (A i x)) / (24*w)) ∈ convexHull ℝ (boundedAtoms F) := by
  let z : Fin 24 → X → ℝ := fun i x => h (A i x) / w
  have hz (i) : z i ∈ boundedAtoms F := by
    refine ⟨A i,hA i,(fun y => h y/w),hc.div_const w,?_,rfl⟩
    intro y
    exact ⟨div_nonneg (hb y).1 hw.le,(div_le_one hw).mpr (hb y).2⟩
  have hm : (∑ i : Fin 24, ((1:ℝ)/24) • z i) ∈ convexHull ℝ (boundedAtoms F) := by
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num)
      (by norm_num) (fun i _ => subset_convexHull ℝ _ (hz i))
  convert hm using 1
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,z, div_eq_mul_inv,
    ← Finset.mul_sum, ← Finset.sum_mul,mul_inv_rev]
  ring

/-- With the two range checks and the per-packet orbit evaluations
supplied, the endpoint belongs to the actual finite convex hull. -/
theorem upper {X Y : Type} [TopologicalSpace Y]
    (F : Set (X → Y)) (A B : Fin 24 → X → Y)
    (ha : ∀ i, A i ∈ F) (hb : ∀ i, B i ∈ F)
    (h g : Y → ℝ) (hc : Continuous h) (gc : Continuous g)
    (hr : ∀ y, 0 ≤ h y ∧ h y ≤ 86913/100000)
    (gr : ∀ y, 0 ≤ g y ∧ g y ≤ 13087/100000)
    (a b c d e f z : X → ℝ)
    (h0 : ∀ x, (∑ i, h (A i x)) / 24 =
      avg0 (a x) (b x) (c x) (d x) (e x) (f x))
    (h1 : ∀ x, (∑ i, g (B i x)) / 24 =
      avg1 (a x) (b x) (c x) (d x) (e x) (f x) (z x)) :
    (fun x => 2/7 + 9/14*a x) ∈ convexHull ℝ (boundedAtoms F) := by
  have hx := packet F A ha h hc _ (by norm_num : (0:ℝ) < 86913/100000) hr
  have hy := packet F B hb g gc _ (by norm_num : (0:ℝ) < 13087/100000) gr
  have hm := convex_convexHull ℝ _ hx hy
    (by norm_num : (0:ℝ) ≤ 86913/100000) (by norm_num : (0:ℝ) ≤ 13087/100000)
    (by norm_num)
  convert hm using 1
  ext x
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul]
  rw [← orbitIdentity (a x) (b x) (c x) (d x) (e x) (f x) (z x), ← h0, ← h1]
  ring

end
end Endpoint
#print axioms Endpoint.upper
#print axioms Endpoint.plaque
#print axioms Endpoint.reflectedPair
#print axioms Endpoint.hessianPSD
