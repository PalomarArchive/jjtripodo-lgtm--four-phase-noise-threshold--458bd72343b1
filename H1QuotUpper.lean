module
public import TrigCore
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace EndpointH1Q
set_option maxHeartbeats 0
set_option maxRecDepth 4096
def P (x y : ℝ) : ℝ := (5732220:ℝ)*x^0*y^0 + (-30858720:ℝ)*x^2*y^0 + (49157280:ℝ)*x^4*y^0 + (22377600:ℝ)*x^6*y^0 + (-30234720:ℝ)*x^1*y^1 + (130727520:ℝ)*x^3*y^1 + (-262906560:ℝ)*x^5*y^1 + (150232320:ℝ)*x^7*y^1 + (2610480:ℝ)*x^0*y^2 + (22947600:ℝ)*x^2*y^2 + (-37558080:ℝ)*x^4*y^2 + (-725760:ℝ)*x^1*y^3 + (967680:ℝ)*x^3*y^3
def Q (x y : ℝ) : ℝ := (40676160:ℝ)*x^0*y^0 + (40676160:ℝ)*x^1*y^0 + (71534880:ℝ)*x^2*y^0 + (71534880:ℝ)*x^3*y^0 + (22377600:ℝ)*x^4*y^0 + (22377600:ℝ)*x^5*y^0 + (-12181440:ℝ)*x^0*y^1 + (18053280:ℝ)*x^1*y^1 + (18053280:ℝ)*x^2*y^1 + (-112674240:ℝ)*x^3*y^1 + (-112674240:ℝ)*x^4*y^1 + (150232320:ℝ)*x^5*y^1 + (150232320:ℝ)*x^6*y^1 + (-14610480:ℝ)*x^0*y^2 + (-14610480:ℝ)*x^1*y^2 + (-37558080:ℝ)*x^2*y^2 + (-37558080:ℝ)*x^3*y^2 + (241920:ℝ)*x^0*y^3 + (967680:ℝ)*x^1*y^3 + (967680:ℝ)*x^2*y^3
private theorem term (c u v : ℝ) (a b d e : ℕ) (hc : 0 ≤ c)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    0 ≤ c * (u^a * (1-u)^b) * (v^d * (1-v)^e) :=
  mul_nonneg (mul_nonneg hc (mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _)))
    (mul_nonneg (pow_nonneg hv.1 _) (pow_nonneg (sub_nonneg.mpr hv.2) _))
private theorem qneg (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ Q x (y + (-1:ℝ)) := by
  have h : 0 ≤ ((((((38005200:ℝ)*(x^0*(1-x)^6)*(y^0*(1-y)^3))+(((131780880:ℝ)*(x^0*(1-x)^6)*(y^1*(1-y)^2))+((134209920:ℝ)*(x^0*(1-x)^6)*(y^2*(1-y)^1))))+((((40676160:ℝ)*(x^0*(1-x)^6)*(y^3*(1-y)^0))+((235075920:ℝ)*(x^1*(1-x)^5)*(y^0*(1-y)^3)))+(((861996720:ℝ)*(x^1*(1-x)^5)*(y^1*(1-y)^2))+((909234720:ℝ)*(x^1*(1-x)^5)*(y^2*(1-y)^1)))))+((((284733120:ℝ)*(x^1*(1-x)^5)*(y^3*(1-y)^0))+(((620257440:ℝ)*(x^2*(1-x)^4)*(y^0*(1-y)^3))+((2474210400:ℝ)*(x^2*(1-x)^4)*(y^1*(1-y)^2))))+((((2729576160:ℝ)*(x^2*(1-x)^4)*(y^2*(1-y)^1))+((885058080:ℝ)*(x^2*(1-x)^4)*(y^3*(1-y)^0)))+(((1037025600:ℝ)*(x^3*(1-x)^3)*(y^0*(1-y)^3))+((4314887040:ℝ)*(x^3*(1-x)^3)*(y^1*(1-y)^2))))))+(((((4837434720:ℝ)*(x^3*(1-x)^3)*(y^2*(1-y)^1))+(((1577959200:ℝ)*(x^3*(1-x)^3)*(y^3*(1-y)^0))+((1305265200:ℝ)*(x^4*(1-x)^2)*(y^0*(1-y)^3))))+((((5035134000:ℝ)*(x^4*(1-x)^2)*(y^1*(1-y)^2))+((5393852640:ℝ)*(x^4*(1-x)^2)*(y^2*(1-y)^1)))+(((1683095520:ℝ)*(x^4*(1-x)^2)*(y^3*(1-y)^0))+((905280240:ℝ)*(x^5*(1-x)^1)*(y^0*(1-y)^3)))))+((((3269818320:ℝ)*(x^5*(1-x)^1)*(y^1*(1-y)^2))+(((3369692160:ℝ)*(x^5*(1-x)^1)*(y^2*(1-y)^1))+((1015314720:ℝ)*(x^5*(1-x)^1)*(y^3*(1-y)^0))))+((((63621600:ℝ)*(x^6*(1-x)^0)*(y^0*(1-y)^3))+((505112160:ℝ)*(x^6*(1-x)^0)*(y^1*(1-y)^2)))+(((708490560:ℝ)*(x^6*(1-x)^0)*(y^2*(1-y)^1))+((269177280:ℝ)*(x^6*(1-x)^0)*(y^3*(1-y)^0))))))) := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (term (38005200:ℝ) x y 0 6 0 3 (by norm_num) hx hy) (add_nonneg (term (131780880:ℝ) x y 0 6 1 2 (by norm_num) hx hy) (term (134209920:ℝ) x y 0 6 2 1 (by norm_num) hx hy))) (add_nonneg (add_nonneg (term (40676160:ℝ) x y 0 6 3 0 (by norm_num) hx hy) (term (235075920:ℝ) x y 1 5 0 3 (by norm_num) hx hy)) (add_nonneg (term (861996720:ℝ) x y 1 5 1 2 (by norm_num) hx hy) (term (909234720:ℝ) x y 1 5 2 1 (by norm_num) hx hy)))) (add_nonneg (add_nonneg (term (284733120:ℝ) x y 1 5 3 0 (by norm_num) hx hy) (add_nonneg (term (620257440:ℝ) x y 2 4 0 3 (by norm_num) hx hy) (term (2474210400:ℝ) x y 2 4 1 2 (by norm_num) hx hy))) (add_nonneg (add_nonneg (term (2729576160:ℝ) x y 2 4 2 1 (by norm_num) hx hy) (term (885058080:ℝ) x y 2 4 3 0 (by norm_num) hx hy)) (add_nonneg (term (1037025600:ℝ) x y 3 3 0 3 (by norm_num) hx hy) (term (4314887040:ℝ) x y 3 3 1 2 (by norm_num) hx hy))))) (add_nonneg (add_nonneg (add_nonneg (term (4837434720:ℝ) x y 3 3 2 1 (by norm_num) hx hy) (add_nonneg (term (1577959200:ℝ) x y 3 3 3 0 (by norm_num) hx hy) (term (1305265200:ℝ) x y 4 2 0 3 (by norm_num) hx hy))) (add_nonneg (add_nonneg (term (5035134000:ℝ) x y 4 2 1 2 (by norm_num) hx hy) (term (5393852640:ℝ) x y 4 2 2 1 (by norm_num) hx hy)) (add_nonneg (term (1683095520:ℝ) x y 4 2 3 0 (by norm_num) hx hy) (term (905280240:ℝ) x y 5 1 0 3 (by norm_num) hx hy)))) (add_nonneg (add_nonneg (term (3269818320:ℝ) x y 5 1 1 2 (by norm_num) hx hy) (add_nonneg (term (3369692160:ℝ) x y 5 1 2 1 (by norm_num) hx hy) (term (1015314720:ℝ) x y 5 1 3 0 (by norm_num) hx hy))) (add_nonneg (add_nonneg (term (63621600:ℝ) x y 6 0 0 3 (by norm_num) hx hy) (term (505112160:ℝ) x y 6 0 1 2 (by norm_num) hx hy)) (add_nonneg (term (708490560:ℝ) x y 6 0 2 1 (by norm_num) hx hy) (term (269177280:ℝ) x y 6 0 3 0 (by norm_num) hx hy))))))
  rw [show Q x (y + (-1:ℝ)) = ((((((38005200:ℝ)*(x^0*(1-x)^6)*(y^0*(1-y)^3))+(((131780880:ℝ)*(x^0*(1-x)^6)*(y^1*(1-y)^2))+((134209920:ℝ)*(x^0*(1-x)^6)*(y^2*(1-y)^1))))+((((40676160:ℝ)*(x^0*(1-x)^6)*(y^3*(1-y)^0))+((235075920:ℝ)*(x^1*(1-x)^5)*(y^0*(1-y)^3)))+(((861996720:ℝ)*(x^1*(1-x)^5)*(y^1*(1-y)^2))+((909234720:ℝ)*(x^1*(1-x)^5)*(y^2*(1-y)^1)))))+((((284733120:ℝ)*(x^1*(1-x)^5)*(y^3*(1-y)^0))+(((620257440:ℝ)*(x^2*(1-x)^4)*(y^0*(1-y)^3))+((2474210400:ℝ)*(x^2*(1-x)^4)*(y^1*(1-y)^2))))+((((2729576160:ℝ)*(x^2*(1-x)^4)*(y^2*(1-y)^1))+((885058080:ℝ)*(x^2*(1-x)^4)*(y^3*(1-y)^0)))+(((1037025600:ℝ)*(x^3*(1-x)^3)*(y^0*(1-y)^3))+((4314887040:ℝ)*(x^3*(1-x)^3)*(y^1*(1-y)^2))))))+(((((4837434720:ℝ)*(x^3*(1-x)^3)*(y^2*(1-y)^1))+(((1577959200:ℝ)*(x^3*(1-x)^3)*(y^3*(1-y)^0))+((1305265200:ℝ)*(x^4*(1-x)^2)*(y^0*(1-y)^3))))+((((5035134000:ℝ)*(x^4*(1-x)^2)*(y^1*(1-y)^2))+((5393852640:ℝ)*(x^4*(1-x)^2)*(y^2*(1-y)^1)))+(((1683095520:ℝ)*(x^4*(1-x)^2)*(y^3*(1-y)^0))+((905280240:ℝ)*(x^5*(1-x)^1)*(y^0*(1-y)^3)))))+((((3269818320:ℝ)*(x^5*(1-x)^1)*(y^1*(1-y)^2))+(((3369692160:ℝ)*(x^5*(1-x)^1)*(y^2*(1-y)^1))+((1015314720:ℝ)*(x^5*(1-x)^1)*(y^3*(1-y)^0))))+((((63621600:ℝ)*(x^6*(1-x)^0)*(y^0*(1-y)^3))+((505112160:ℝ)*(x^6*(1-x)^0)*(y^1*(1-y)^2)))+(((708490560:ℝ)*(x^6*(1-x)^0)*(y^2*(1-y)^1))+((269177280:ℝ)*(x^6*(1-x)^0)*(y^3*(1-y)^0))))))) by unfold Q; ring]
  exact h
private theorem qpos (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ Q x (y + (0:ℝ)) := by
  have h : 0 ≤ ((((((40676160:ℝ)*(x^0*(1-x)^6)*(y^0*(1-y)^3))+(((109847040:ℝ)*(x^0*(1-x)^6)*(y^1*(1-y)^2))+((83055120:ℝ)*(x^0*(1-x)^6)*(y^2*(1-y)^1))))+((((14126160:ℝ)*(x^0*(1-x)^6)*(y^3*(1-y)^0))+((284733120:ℝ)*(x^1*(1-x)^5)*(y^0*(1-y)^3)))+(((799164000:ℝ)*(x^1*(1-x)^5)*(y^1*(1-y)^2))+((641855280:ℝ)*(x^1*(1-x)^5)*(y^2*(1-y)^1)))))+((((129843600:ℝ)*(x^1*(1-x)^5)*(y^3*(1-y)^0))+(((885058080:ℝ)*(x^2*(1-x)^4)*(y^0*(1-y)^3))+((2580772320:ℝ)*(x^2*(1-x)^4)*(y^1*(1-y)^2))))+((((2176602720:ℝ)*(x^2*(1-x)^4)*(y^2*(1-y)^1))+((490323360:ℝ)*(x^2*(1-x)^4)*(y^3*(1-y)^0)))+(((1577959200:ℝ)*(x^3*(1-x)^3)*(y^0*(1-y)^3))+((4630320480:ℝ)*(x^3*(1-x)^3)*(y^1*(1-y)^2))))))+(((((3900658560:ℝ)*(x^3*(1-x)^3)*(y^2*(1-y)^1))+(((866683200:ℝ)*(x^3*(1-x)^3)*(y^3*(1-y)^0))+((1683095520:ℝ)*(x^4*(1-x)^2)*(y^0*(1-y)^3))))+((((4704720480:ℝ)*(x^4*(1-x)^2)*(y^1*(1-y)^2))+((3656869680:ℝ)*(x^4*(1-x)^2)*(y^2*(1-y)^1)))+(((654356400:ℝ)*(x^4*(1-x)^2)*(y^3*(1-y)^0))+((1015314720:ℝ)*(x^5*(1-x)^1)*(y^0*(1-y)^3)))))+((((2722196160:ℝ)*(x^5*(1-x)^1)*(y^1*(1-y)^2))+(((1974826320:ℝ)*(x^5*(1-x)^1)*(y^2*(1-y)^1))+((278105520:ℝ)*(x^5*(1-x)^1)*(y^3*(1-y)^0))))+((((269177280:ℝ)*(x^6*(1-x)^0)*(y^0*(1-y)^3))+((906573120:ℝ)*(x^6*(1-x)^0)*(y^1*(1-y)^2)))+(((901277280:ℝ)*(x^6*(1-x)^0)*(y^2*(1-y)^1))+((266058720:ℝ)*(x^6*(1-x)^0)*(y^3*(1-y)^0))))))) := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (term (40676160:ℝ) x y 0 6 0 3 (by norm_num) hx hy) (add_nonneg (term (109847040:ℝ) x y 0 6 1 2 (by norm_num) hx hy) (term (83055120:ℝ) x y 0 6 2 1 (by norm_num) hx hy))) (add_nonneg (add_nonneg (term (14126160:ℝ) x y 0 6 3 0 (by norm_num) hx hy) (term (284733120:ℝ) x y 1 5 0 3 (by norm_num) hx hy)) (add_nonneg (term (799164000:ℝ) x y 1 5 1 2 (by norm_num) hx hy) (term (641855280:ℝ) x y 1 5 2 1 (by norm_num) hx hy)))) (add_nonneg (add_nonneg (term (129843600:ℝ) x y 1 5 3 0 (by norm_num) hx hy) (add_nonneg (term (885058080:ℝ) x y 2 4 0 3 (by norm_num) hx hy) (term (2580772320:ℝ) x y 2 4 1 2 (by norm_num) hx hy))) (add_nonneg (add_nonneg (term (2176602720:ℝ) x y 2 4 2 1 (by norm_num) hx hy) (term (490323360:ℝ) x y 2 4 3 0 (by norm_num) hx hy)) (add_nonneg (term (1577959200:ℝ) x y 3 3 0 3 (by norm_num) hx hy) (term (4630320480:ℝ) x y 3 3 1 2 (by norm_num) hx hy))))) (add_nonneg (add_nonneg (add_nonneg (term (3900658560:ℝ) x y 3 3 2 1 (by norm_num) hx hy) (add_nonneg (term (866683200:ℝ) x y 3 3 3 0 (by norm_num) hx hy) (term (1683095520:ℝ) x y 4 2 0 3 (by norm_num) hx hy))) (add_nonneg (add_nonneg (term (4704720480:ℝ) x y 4 2 1 2 (by norm_num) hx hy) (term (3656869680:ℝ) x y 4 2 2 1 (by norm_num) hx hy)) (add_nonneg (term (654356400:ℝ) x y 4 2 3 0 (by norm_num) hx hy) (term (1015314720:ℝ) x y 5 1 0 3 (by norm_num) hx hy)))) (add_nonneg (add_nonneg (term (2722196160:ℝ) x y 5 1 1 2 (by norm_num) hx hy) (add_nonneg (term (1974826320:ℝ) x y 5 1 2 1 (by norm_num) hx hy) (term (278105520:ℝ) x y 5 1 3 0 (by norm_num) hx hy))) (add_nonneg (add_nonneg (term (269177280:ℝ) x y 6 0 0 3 (by norm_num) hx hy) (term (906573120:ℝ) x y 6 0 1 2 (by norm_num) hx hy)) (add_nonneg (term (901277280:ℝ) x y 6 0 2 1 (by norm_num) hx hy) (term (266058720:ℝ) x y 6 0 3 0 (by norm_num) hx hy))))))
  rw [show Q x (y + (0:ℝ)) = ((((((40676160:ℝ)*(x^0*(1-x)^6)*(y^0*(1-y)^3))+(((109847040:ℝ)*(x^0*(1-x)^6)*(y^1*(1-y)^2))+((83055120:ℝ)*(x^0*(1-x)^6)*(y^2*(1-y)^1))))+((((14126160:ℝ)*(x^0*(1-x)^6)*(y^3*(1-y)^0))+((284733120:ℝ)*(x^1*(1-x)^5)*(y^0*(1-y)^3)))+(((799164000:ℝ)*(x^1*(1-x)^5)*(y^1*(1-y)^2))+((641855280:ℝ)*(x^1*(1-x)^5)*(y^2*(1-y)^1)))))+((((129843600:ℝ)*(x^1*(1-x)^5)*(y^3*(1-y)^0))+(((885058080:ℝ)*(x^2*(1-x)^4)*(y^0*(1-y)^3))+((2580772320:ℝ)*(x^2*(1-x)^4)*(y^1*(1-y)^2))))+((((2176602720:ℝ)*(x^2*(1-x)^4)*(y^2*(1-y)^1))+((490323360:ℝ)*(x^2*(1-x)^4)*(y^3*(1-y)^0)))+(((1577959200:ℝ)*(x^3*(1-x)^3)*(y^0*(1-y)^3))+((4630320480:ℝ)*(x^3*(1-x)^3)*(y^1*(1-y)^2))))))+(((((3900658560:ℝ)*(x^3*(1-x)^3)*(y^2*(1-y)^1))+(((866683200:ℝ)*(x^3*(1-x)^3)*(y^3*(1-y)^0))+((1683095520:ℝ)*(x^4*(1-x)^2)*(y^0*(1-y)^3))))+((((4704720480:ℝ)*(x^4*(1-x)^2)*(y^1*(1-y)^2))+((3656869680:ℝ)*(x^4*(1-x)^2)*(y^2*(1-y)^1)))+(((654356400:ℝ)*(x^4*(1-x)^2)*(y^3*(1-y)^0))+((1015314720:ℝ)*(x^5*(1-x)^1)*(y^0*(1-y)^3)))))+((((2722196160:ℝ)*(x^5*(1-x)^1)*(y^1*(1-y)^2))+(((1974826320:ℝ)*(x^5*(1-x)^1)*(y^2*(1-y)^1))+((278105520:ℝ)*(x^5*(1-x)^1)*(y^3*(1-y)^0))))+((((269177280:ℝ)*(x^6*(1-x)^0)*(y^0*(1-y)^3))+((906573120:ℝ)*(x^6*(1-x)^0)*(y^1*(1-y)^2)))+(((901277280:ℝ)*(x^6*(1-x)^0)*(y^2*(1-y)^1))+((266058720:ℝ)*(x^6*(1-x)^0)*(y^3*(1-y)^0))))))) by unfold Q; ring]
  exact h

private theorem q_nonneg (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    0 ≤ Q x y := by
  by_cases hn : 0 ≤ y
  · simpa using qpos x y hx ⟨hn,hy.2⟩
  · have hy' : y+1 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith⟩
    convert qneg x (y+1) hx hy' using 2
    ring

theorem P_le (x y : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    P x y ≤ 49468860 := by
  have parity (a b : ℝ) : P (-a) (-b) = P a b := by unfold P; ring
  have main (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (-1:ℝ) 1) :
      P a b ≤ 49468860 := by
    have h : 49468860 - P a b = (2*b+1)^2*(3060480-60480*b) + (1-a)*Q a b := by
      unfold P Q
      ring
    apply sub_nonneg.mp
    rw [h]
    exact add_nonneg
      (mul_nonneg (sq_nonneg _) (by linarith [hb.2]))
      (mul_nonneg (sub_nonneg.mpr ha.2) (q_nonneg a b ha hb))
  by_cases h : 0 ≤ x
  · exact main x y ⟨h,hx.2⟩ hy
  · rw [← parity]
    exact main (-x) (-y) ⟨by linarith,by linarith [hx.1]⟩ ⟨by linarith [hy.2],by linarith [hy.1]⟩

end EndpointH1Q
#print axioms EndpointH1Q.P_le

namespace EndpointH1Q
 theorem poly3_nonneg (x y : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
  0 ≤ EndpointRanges.poly3 x y := by
  have hP := P_le x y hx hy
  have h : 240 * EndpointRanges.poly3 x y = 49468860 - P x y := by
    unfold EndpointRanges.poly3 P
    ring
  linarith only [h,hP]
end EndpointH1Q
#print axioms EndpointH1Q.poly3_nonneg

