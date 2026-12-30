import Lean
import P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra

namespace W20ScalarT240.Terminal57SevenElevenFourClosed
open Terminal76Boundary Terminal57SevenElevenEightClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenElevenFourFirstUpper" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
    `W20ScalarT240.Terminal57SevenElevenEightClosed.first_upper)
private abbrev first_upper := p196SevenElevenFourFirstUpper
elab "p196SevenElevenFourSecondUpper" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
    `W20ScalarT240.Terminal57SevenElevenEightClosed.second_upper)
private abbrev second_upper := p196SevenElevenFourSecondUpper
elab "p196SevenElevenFourThirdUpper" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
    `W20ScalarT240.Terminal57SevenElevenEightClosed.third_upper)
private abbrev third_upper := p196SevenElevenFourThirdUpper

private theorem fourth_four (w d : Nat) (hw : w≤10) (hd : d≤1)
    (image : next57 w d=4) : w=3 := by
  have wq : w/10=0 ∨ w/10=1 := by omega
  have cq : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  have digit : (1+(w+d)/10)%10=1+(w+d)/10 := by omega
  unfold next57 at image
  rw [digit] at image
  rcases wq with wq | wq <;> rcases cq with cq | cq <;> omega

private theorem third_three (v c : Nat) (hv : v≤14) (hc : c≤1)
    (source : (v+c)/10=1) (image : next56 v c=3) :
    v=11 ∧ c=0 := by
  have splitValue : v=9 ∨ 10≤v := by omega
  rcases splitValue with rfl | hten
  · have one : c=1 := by omega
    rw [one] at image
    change 0=3 at image
    omega
  · have left : (v+1)%10=v+1-10 := by omega
    have right : (v+c)%10=v+c-10 := by omega
    unfold next56 at image
    rw [left,right] at image
    omega

private theorem second_eleven (y b : Nat) (hy : y≤12) (hb : b≤1)
    (image : next55 y b=11) : y=7 := by
  have yq : y/10=0 ∨ y/10=1 := by omega
  have cq : (y+b)/10=0 ∨ (y+b)/10=1 := by omega
  have digit : (4+(y+b)/10)%10=4+(y+b)/10 := by omega
  unfold next55 at image
  rw [digit] at image
  rcases yq with yq | yq <;> rcases cq with cq | cq <;> omega

private theorem first_seven (z a : Nat) (hz : z≤15) (ha : a≤1)
    (source : (z+a)/10=1) (image : next54 z a=7) :
    z=13 ∧ a=0 := by
  have splitValue : z=9 ∨ 10≤z := by omega
  rcases splitValue with rfl | hten
  · have one : a=1 := by omega
    rw [one] at image
    change 0=7 at image
    omega
  · have left : (z+1)%10=z+1-10 := by omega
    have right : (z+a)%10=z+a-10 := by omega
    unfold next54 at image
    rw [left,right] at image
    omega

/-- The four depth-five inlets remain distinct; b and d remain free. -/
theorem four_ports (z a b c d : Nat)
    (hz : z≤15) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (first : (z+a)/10=1)
    (middle : (next55 (next54 z a) b+c)/10=1)
    (last : next57 (next56 (next55 (next54 z a) b) c) d=4) :
    z=13 ∧ a=0 ∧ c=0 ∧ next54 z a=7 ∧
      next55 (next54 z a) b=11 ∧
      next56 (next55 (next54 z a) b) c=3 := by
  have hU := first_upper z a hz ha first
  have hV := second_upper (next54 z a) b hU hb
  have hW := third_upper (next55 (next54 z a) b) c hV hc middle
  have W := fourth_four (next56 (next55 (next54 z a) b) c) d hW hd last
  have VC := third_three (next55 (next54 z a) b) c hV hc middle W
  have U := second_eleven (next54 z a) b hU hb VC.1
  have ZA := first_seven z a hz ha first U
  exact ⟨ZA.1,ZA.2,VC.2,U,VC.1,W⟩

/-- The old source52 cut5 is linked to the fresh source52 cut6. -/
theorem incoming_thirteen_sixth (v w e K : Nat)
    (hv : v=5 ∨ v=14) (hw : w≤18) (he : e≤1) (hK : K≤1)
    (image : (w+(v+K)/10)%10+(v+(w+e)/10)%10=13) :
    w=8 ∨ w=17 := by
  have cq : (w+e)/10=0 ∨ (w+e)/10=1 := by omega
  have wq : w/10=0 ∨ w/10=1 := by omega
  have wq1 : (w+1)/10=0 ∨ (w+1)/10=1 := by omega
  rcases hv with rfl | rfl
  · have low : (5+K)/10=0 := by omega
    have digit : (5+(w+e)/10)%10=5+(w+e)/10 := by omega
    rw [low,Nat.add_zero,digit] at image
    rcases cq with cq | cq <;> rcases wq with wq | wq <;> omega
  · have low : (14+K)/10=1 := by omega
    have digit : (14+(w+e)/10)%10=4+(w+e)/10 := by omega
    rw [low,digit] at image
    rcases cq with cq | cq <;> rcases wq1 with wq1 | wq1 <;> omega

theorem reflected_sixth_lower (w z L e : Nat)
    (hw : w=8 ∨ w=17) (he : e≤1) :
    7≤(z+L)%10+(w+e)%10 := by
  rcases hw with rfl | rfl <;> omega

def late55 (y b : Nat) : Nat := y%10+(7+(y+b)/10)%10

theorem sixth54_image (y a : Nat) :
    ((step 53 [12,14,12,11,13,y] a).take 6).getD 5 0=next54 y a := by
  rfl
theorem sixth55_image (u b : Nat) :
    ((step 54 [5,10,6,4,7,u] b).take 6).getD 5 0=late55 u b := by
  rfl

private theorem first_high (y a : Nat) (hy : 7≤y) (ha : a≤1)
    (gate : (y+a)/10=0) :
    next54 y a=9 ∨ (15≤next54 y a ∧ next54 y a≤18) := by
  have upper : y≤9 := by omega
  by_cases h9 : y=9
  · have a0 : a=0 := by omega
    left
    simpa only [h9,a0] using (show next54 9 0=9 from rfl)
  · have left : (y+1)%10=y+1 := by omega
    have right : (y+a)%10=y+a := by omega
    right
    unfold next54
    rw [left,right]
    omega

private theorem late_lower (u b : Nat)
    (hu : u=9 ∨ (15≤u ∧ u≤18)) (hb : b≤1) :
    13≤late55 u b := by
  rcases hu with rfl | hu
  · have cq : (9+b)/10=0 ∨ (9+b)/10=1 := by omega
    unfold late55
    rcases cq with cq | cq <;> rw [cq] <;> omega
  · have quotient : (u+b)/10=1 := by omega
    have digit : u%10=u-10 := by omega
    unfold late55
    rw [quotient,digit]
    omega

/-- Two distinct zero gates at actual53 and actual55. -/
theorem zero_contradiction (y a b c : Nat)
    (hy : 7≤y) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (source : (y+a)/10=0)
    (target : (late55 (next54 y a) b+c)/10=0) : False := by
  have lower := late_lower (next54 y a) b (first_high y a hy ha source) hb
  omega

#print axioms four_ports
#print axioms incoming_thirteen_sixth
#print axioms reflected_sixth_lower
#print axioms sixth54_image
#print axioms sixth55_image
#print axioms zero_contradiction
end W20ScalarT240.Terminal57SevenElevenFourClosed
