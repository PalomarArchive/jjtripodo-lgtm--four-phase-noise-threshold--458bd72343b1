module
public import Lower
public import Upper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EndpointAssembly
open scoped BigOperators
noncomputable section
abbrev A := Real.Angle
abbrev X := A × A × A
abbrev I := ℤ × ℤ × ℤ

def maps : Set (X → A × A) :=
  Set.range fun ab : I × I => fun x => (EndpointLower.obs ab.1 x, EndpointLower.obs ab.2 x)

abbrev atoms : Set (X → ℝ) := Endpoint.boundedAtoms maps

def perm : Fin 24 → Fin 4 → Fin 4 := ![![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1], ![0,3,1,2], ![0,3,2,1], ![1,0,2,3], ![1,0,3,2], ![1,2,0,3], ![1,2,3,0], ![1,3,0,2], ![1,3,2,0], ![2,0,1,3], ![2,0,3,1], ![2,1,0,3], ![2,1,3,0], ![2,3,0,1], ![2,3,1,0], ![3,0,1,2], ![3,0,2,1], ![3,1,0,2], ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]
def phases (x : X) : Fin 4 → A := ![0,x.1,x.2.1,x.2.2]
def u (p : Fin 24) (x : X) : A := phases x (perm p 2) - phases x (perm p 3)
def v0 (p : Fin 24) (x : X) : A := phases x (perm p 1) - phases x (perm p 3)
def v1 (p : Fin 24) (x : X) : A := phases x (perm p 0) - (2 : ℤ) • phases x (perm p 1) + phases x (perm p 2)
def axis : Fin 4 → I := ![(0,0,0),(1,0,0),(0,1,0),(0,0,1)]

private theorem obsAxis (i : Fin 4) (x : X) :
    EndpointLower.obs (axis i) x = phases x i := by
  fin_cases i <;> simp [axis,phases,EndpointLower.obs]

private theorem obsAdd (a b : I) (x : X) :
    EndpointLower.obs (a+b) x = EndpointLower.obs a x + EndpointLower.obs b x := by
  simp [EndpointLower.obs,add_zsmul]
  abel

private theorem obsSub (a b : I) (x : X) :
    EndpointLower.obs (a-b) x = EndpointLower.obs a x - EndpointLower.obs b x := by
  simp [EndpointLower.obs,sub_zsmul]
  abel

theorem U_maps (p : Fin 24) : (fun x => (u p x,v0 p x)) ∈ maps := by
  refine ⟨(axis (perm p 2) - axis (perm p 3), axis (perm p 1) - axis (perm p 3)), ?_⟩
  funext x
  simp only [obsSub,obsAxis,u,v0]

theorem V_maps (p : Fin 24) : (fun x => (u p x,v1 p x)) ∈ maps := by
  refine ⟨(axis (perm p 2) - axis (perm p 3),
    axis (perm p 0) - (axis (perm p 1) + axis (perm p 1)) + axis (perm p 2)), ?_⟩
  funext x
  simp only [obsSub,obsAdd,obsAxis,u,v1,two_zsmul]

theorem atoms_subset : atoms ⊆ EndpointLower.admissible A := by
  rintro f ⟨A,⟨⟨a,b⟩,rfl⟩,h,hc,hr,rfl⟩
  exact ⟨fun x => hr _, a,b,h,fun x => rfl⟩

theorem lower_from_concrete {t : ℝ}
    (hl : EndpointLower.intensity Real.Angle.cos t ∈
      closedConvexHull ℝ (EndpointLower.admissible A) → 1/7 ≤ t)
    (ht : EndpointLower.intensity Real.Angle.cos t ∈ closedConvexHull ℝ atoms) :
    1/7 ≤ t := hl (closedConvexHull_min (atoms_subset.trans subset_closedConvexHull)
    convex_closedConvexHull isClosed_closedConvexHull ht)

theorem build (U V : Fin 24 → X → A × A)
    (hU : ∀ i, U i ∈ maps) (hV : ∀ i, V i ∈ maps)
    (h g : A × A → ℝ) (hc : Continuous h) (gc : Continuous g)
    (hr : ∀ y, 0 ≤ h y ∧ h y ≤ 86913/100000)
    (gr : ∀ y, 0 ≤ g y ∧ g y ≤ 13087/100000)
    (hav : ∀ x, ((∑ i, h (U i x)) + (∑ i, g (V i x))) / 24 =
      EndpointLower.intensity Real.Angle.cos (1/7) x) :
    EndpointLower.intensity Real.Angle.cos (1/7) ∈ convexHull ℝ atoms := by
  have hx := Endpoint.packet maps U hU h hc _ (by norm_num : (0:ℝ) < 86913/100000) hr
  have hy := Endpoint.packet maps V hV g gc _ (by norm_num : (0:ℝ) < 13087/100000) gr
  have hm := convex_convexHull ℝ _ hx hy
    (by norm_num : (0:ℝ) ≤ 86913/100000) (by norm_num : (0:ℝ) ≤ 13087/100000)
    (by norm_num)
  convert hm using 1
  ext x
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul]
  rw [← hav]
  ring

private theorem half_atom : (fun _ : X => (1:ℝ)/2) ∈ atoms := by
  refine ⟨fun x => (EndpointLower.obs 0 x, EndpointLower.obs 0 x), ⟨(0,0),rfl⟩,
    fun _ => 1/2, continuous_const, ?_, rfl⟩
  intro _
  constructor <;> norm_num

theorem monotone_from_endpoint {t : ℝ}
    (ht : 1/7 ≤ t) (ht1 : t ≤ 1)
    (he : EndpointLower.intensity Real.Angle.cos (1/7) ∈ convexHull ℝ atoms) :
    EndpointLower.intensity Real.Angle.cos t ∈ convexHull ℝ atoms := by
  let a : ℝ := (1-t) * 7 / 6
  let b : ℝ := 1-a
  have ha : 0 ≤ a := by
    change 0 ≤ (1-t) * 7 / 6
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (by norm_num)) (by norm_num)
  have hb : 0 ≤ b := by dsimp [b,a]; linarith
  have hab : a+b=1 := by dsimp [a,b]; ring
  have hm := convex_convexHull ℝ _ he (subset_convexHull ℝ _ half_atom) ha hb hab
  convert hm using 1
  ext x
  simp [a,b,EndpointLower.intensity]
  ring

end
end EndpointAssembly
#print axioms EndpointAssembly.build
#print axioms EndpointAssembly.monotone_from_endpoint

