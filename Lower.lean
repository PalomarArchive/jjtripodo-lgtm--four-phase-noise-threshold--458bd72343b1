module
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/- Finite Fourier obstruction for the four-phase response. No native_decide.
   Coordinates are thirds of a turn, with the first phase fixed at 0.
   Each equal pair contributes +2, each unequal pair -1 to the squared
   norm of the phase sum, yielding 4 + 3*equalPairs - 6. -/
namespace EndpointLower
abbrev F := Fin 3
abbrev G := F × F × F
abbrev H := F × F

def hit (a b : F) : Int := if a = b then 1 else 0
def pairs (x : G) : Int :=
  let (a,b,c) := x
  hit 0 a + hit 0 b + hit 0 c + hit a b + hit a c + hit b c

-- Four times the weights. All three colours occur exactly when pairs = 1.
def W (x : G) : Int := if pairs x = 6 then 4 else if pairs x = 1 then -2 else 1
def P (x : G) : Int := 3 * pairs x - 2
def orbit (v x : G) : Int := W x + W (x+v) + W (x+v+v)

private def three (f : F → Int) := f 0 + f 1 + f 2
private def total (f : G → Int) := three fun i => three fun j => three fun k => f (i,j,k)
private theorem sum_eq (f : G → Int) : (∑ x, f x) = total f := by
  simp only [G, F, Fintype.sum_prod_type, Fin.sum_univ_three, total, three]

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem mass : (∑ x, W x) = -6 := by rw [sum_eq]; decide +kernel
theorem score : (∑ x, W x * P x) = 120 := by rw [sum_eq]; decide +kernel
theorem caps (v : G) (hv : v ≠ 0) :
    (∑ x, max (orbit v x) 0) = 18 := by
  rw [sum_eq]
  revert hv v
  decide +kernel

noncomputable section
def L (f : G → ℝ) := ∑ x, (W x : ℝ) * f x
def target (t : ℝ) (x : G) := (1-t) * (P x : ℝ) / 16 + t/2

def atom : Set (G → ℝ) :=
  {f | (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
       ∃ a : G →+ H, ∃ g : H → ℝ, f = g ∘ a}

private theorem period (a : G →+ H) : ∃ v : G, v ≠ 0 ∧ a v = 0 := by
  by_contra h
  have inj : Function.Injective a := by
    intro x y hxy
    by_contra ne
    exact h ⟨x-y, sub_ne_zero.mpr ne, by rw [map_sub, hxy, sub_self]⟩
  have hh := Fintype.card_le_of_injective a inj
  simp [G,H,F] at hh

theorem bound (f : G → ℝ) (hf : f ∈ atom) : L f ≤ 6 := by
  obtain ⟨rng,a,g,rfl⟩ := hf
  obtain ⟨v,hv,h⟩ := period a
  have shift (u : G) (hu : a u = 0) :
      (∑ x, (W (x+u) : ℝ) * g (a x)) = L (g ∘ a) := by
    simpa only [Equiv.coe_addRight, Function.comp_apply, map_add, hu, add_zero, L] using
      Equiv.sum_comp (Equiv.addRight u) (fun x => (W x : ℝ) * g (a x))
  have sumcap : (∑ x, ((max (orbit v x) 0 : Int) : ℝ)) = 18 := by
    exact_mod_cast caps v hv
  have hs : (∑ x, (orbit v x : ℝ) * g (a x)) ≤ 18 := by
    rw [← sumcap]
    apply Finset.sum_le_sum
    intro x _
    have hr : 0 ≤ g (a x) ∧ g (a x) ≤ 1 := rng x
    rw [Int.cast_max, Int.cast_zero]
    rcases le_total (orbit v x : ℝ) 0 with hn|hp
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hn hr.1) (le_max_right _ _)
    · exact le_trans (mul_le_of_le_one_right hp hr.2) (le_max_left _ _)
  simp only [orbit, Int.cast_add, add_mul, Finset.sum_add_distrib, add_assoc] at hs
  rw [shift v h, shift (v+v) (by rw [map_add,h,add_zero])] at hs
  change L (g ∘ a) + (L (g ∘ a) + L (g ∘ a)) ≤ 18 at hs
  linarith

theorem threshold {t : ℝ} (ht : target t ∈ closedConvexHull ℝ atom) :
    1 / 7 ≤ t := by
  have linear : IsLinearMap ℝ L := by
    constructor
    · intro a b
      simp only [L, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · intro c a
      simp only [L, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  have cont : Continuous L := by
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have incl : atom ⊆ {f | L f ≤ 6} := fun _ hf => bound _ hf
  have h : L (target t) ≤ 6 :=
    closedConvexHull_min incl (convex_halfSpace_le linear 6)
      (isClosed_le cont continuous_const) ht
  have hm : (∑ x, (W x : ℝ)) = -6 := by exact_mod_cast mass
  have hp : (∑ x, (W x : ℝ) * (P x : ℝ)) = 120 := by exact_mod_cast score
  have iden : L (target t) =
      ((1-t)/16) * (∑ x, (W x : ℝ) * (P x : ℝ)) + (t/2) * (∑ x, (W x : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold target
    ring
  rw [iden,hp,hm] at h
  linarith

def obs {T : Type} [AddCommGroup T] (k : ℤ × ℤ × ℤ) (x : T × T × T) :=
  k.1 • x.1 + k.2.1 • x.2.1 + k.2.2 • x.2.2

def grid {T : Type} [AddCommGroup T] (i : F →+ T) (x : G) := (i x.1, i x.2.1, i x.2.2)

def admissible (T : Type) [AddCommGroup T] : Set (T × T × T → ℝ) :=
  {f | (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
       ∃ k l : ℤ × ℤ × ℤ, ∃ g : T × T → ℝ, ∀ x, f x = g (obs k x, obs l x)}

theorem torusThreshold {T : Type} [AddCommGroup T] (i : F →+ T)
    {t : ℝ} {f : T × T × T → ℝ} (grid_eq : ∀ x, f (grid i x) = target t x)
    (hf : f ∈ closedConvexHull ℝ (admissible T)) : 1/7 ≤ t := by
  let R : (T × T × T → ℝ) →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun h => h ∘ grid i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have cont : Continuous R := continuous_pi fun x => continuous_apply (grid i x)
  have inc : admissible T ⊆ R ⁻¹' (closedConvexHull ℝ atom) := by
    rintro u ⟨hu,k,l,g,hg⟩
    change R u ∈ closedConvexHull ℝ atom
    apply subset_closedConvexHull
    let a : G →+ H :=
      { toFun := fun x => (obs k x,obs l x)
        map_zero' := by simp [obs]
        map_add' := by intros; ext <;> simp [obs,smul_add] <;> abel }
    refine ⟨fun x => hu _, a, fun y => g (i y.1, i y.2), ?_⟩
    funext x
    change u (grid i x) = g (i (obs k x), i (obs l x))
    rw [hg]
    simp [grid,obs,map_zsmul]
  have h : R f ∈ closedConvexHull ℝ atom :=
    closedConvexHull_min inc (convex_closedConvexHull.linear_preimage R)
      (isClosed_closedConvexHull.preimage cont) hf
  rw [show R f = target t from funext grid_eq] at h
  exact threshold h

-- Pair expansion of the four-phase response after fixing phase zero.
def intensity {T : Type} [AddCommGroup T] (c : T → ℝ) (t : ℝ) (x : T × T × T) :=
  (1-t) * (4 + 2 * (c (0 - x.1) + c (0 - x.2.1) + c (0 - x.2.2) +
    c (x.1 - x.2.1) + c (x.1 - x.2.2) + c (x.2.1 - x.2.2))) / 16 + t/2

theorem intensityThreshold {T : Type} [AddCommGroup T] (i : F →+ T) (c : T → ℝ)
    (h0 : c 0 = 1) (h1 : c (i 1) = -1/2) (h2 : c (i 2) = -1/2)
    {t : ℝ} (hf : intensity c t ∈ closedConvexHull ℝ (admissible T)) : 1/7 ≤ t := by
  have phase (a b : F) : c (i a - i b) = (3 * (hit a b : ℝ) - 1) / 2 := by
    rw [← map_sub]
    by_cases hab : a = b
    · simp [hab, hit, h0]; norm_num
    have aux : ∀ v : F, v ≠ 0 → v = 1 ∨ v = 2 := by decide
    rcases aux (a-b) (sub_ne_zero.mpr hab) with h|h
    · rw [h,h1]; norm_num [hit,hab]
    · rw [h,h2]; norm_num [hit,hab]
  have ph0 (b : F) : c (0 - i b) = (3 * (hit 0 b : ℝ) - 1) / 2 := by
    simpa only [map_zero] using phase 0 b
  apply torusThreshold i _ hf
  intro x
  simp only [intensity,grid,ph0,phase,target,P,pairs,Int.cast_sub,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat]
  ring
end
end EndpointLower
#print axioms EndpointLower.intensityThreshold
