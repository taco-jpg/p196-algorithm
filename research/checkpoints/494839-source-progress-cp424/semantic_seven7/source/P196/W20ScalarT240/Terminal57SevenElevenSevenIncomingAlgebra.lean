import Lean
import P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra

namespace W20ScalarT240.Terminal57SevenElevenSevenIncoming
open Terminal76Boundary Terminal57SevenElevenEightClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenIncomingFirstUpper" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
    `W20ScalarT240.Terminal57SevenElevenEightClosed.first_upper)
private abbrev first_upper := p196SevenIncomingFirstUpper
elab "p196SevenIncomingSecondUpper" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
    `W20ScalarT240.Terminal57SevenElevenEightClosed.second_upper)
private abbrev second_upper := p196SevenIncomingSecondUpper
elab "p196SevenIncomingThirdUpper" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
    `W20ScalarT240.Terminal57SevenElevenEightClosed.third_upper)
private abbrev third_upper := p196SevenIncomingThirdUpper

private theorem fourth_seven (w d : Nat) (hw : w≤10) (hd : d≤1)
    (image : next57 w d=7) : w=6 := by
  have wq : w/10=0 ∨ w/10=1 := by omega
  have cq : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  have digit : (1+(w+d)/10)%10=1+(w+d)/10 := by omega
  unfold next57 at image
  rw [digit] at image
  rcases wq with wq | wq <;> rcases cq with cq | cq <;> omega

private theorem third_six (v c : Nat) (hv : v≤14) (hc : c≤1)
    (source : (v+c)/10=1) (image : next56 v c=6) :
    v=12 ∧ c=1 := by
  have splitValue : v=9 ∨ 10≤v := by omega
  rcases splitValue with rfl | hten
  · have one : c=1 := by omega
    rw [one] at image
    change 0=6 at image
    omega
  · have left : (v+1)%10=v+1-10 := by omega
    have right : (v+c)%10=v+c-10 := by omega
    unfold next56 at image
    rw [left,right] at image
    omega

private theorem second_twelve (y b : Nat) (hy : y≤12) (hb : b≤1)
    (image : next55 y b=12) : y=8 := by
  have yq : y/10=0 ∨ y/10=1 := by omega
  have cq : (y+b)/10=0 ∨ (y+b)/10=1 := by omega
  have digit : (4+(y+b)/10)%10=4+(y+b)/10 := by omega
  unfold next55 at image
  rw [digit] at image
  rcases yq with yq | yq <;> rcases cq with cq | cq <;> omega

private theorem first_eight (z a : Nat) (hz : z≤15) (ha : a≤1)
    (source : (z+a)/10=1) (image : next54 z a=8) :
    z=13 ∧ a=1 := by
  have splitValue : z=9 ∨ 10≤z := by omega
  rcases splitValue with rfl | hten
  · have one : a=1 := by omega
    rw [one] at image
    change 0=8 at image
    omega
  · have left : (z+1)%10=z+1-10 := by omega
    have right : (z+a)%10=z+a-10 := by omega
    unfold next54 at image
    rw [left,right] at image
    omega

theorem seven_ports (z a b c d : Nat)
    (hz : z≤15) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (first : (z+a)/10=1)
    (middle : (next55 (next54 z a) b+c)/10=1)
    (last : next57 (next56 (next55 (next54 z a) b) c) d=7) :
    z=13 ∧ a=1 ∧ c=1 ∧ next54 z a=8 ∧
      next55 (next54 z a) b=12 ∧
      next56 (next55 (next54 z a) b) c=6 := by
  have hU := first_upper z a hz ha first
  have hV := second_upper (next54 z a) b hU hb
  have hW := third_upper (next55 (next54 z a) b) c hV hc middle
  have W := fourth_seven (next56 (next55 (next54 z a) b) c) d hW hd last
  have VC := third_six (next55 (next54 z a) b) c hV hc middle W
  have U := second_twelve (next54 z a) b hU hb VC.1
  have ZA := first_eight z a hz ha first U
  exact ⟨ZA.1,ZA.2,VC.2,U,VC.1,W⟩

theorem boundary55_sixth (b : Nat) (hb : b≤1) :
    ((step 54 [5,10,6,4,8,14] b).take 6).getD 5 0=13 := by
  change 14%10+(8+(14+b)/10)%10=13
  have quotient : (14+b)/10=1 := by omega
  rw [quotient]

theorem moving_fifth_image (w d : Nat) :
    ((step 56 [14,12,15,1,6,w] d).take 5).getD 4 0=
      w%10+(6+(w+d)/10)%10 := by rfl

theorem nine_source (w d : Nat) (hw : w≤18) (hd : d≤1)
    (image : w%10+(6+(w+d)/10)%10=9) : w=3 ∨ w=12 := by
  have wq : w/10=0 ∨ w/10=1 := by omega
  have cq : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  have digit : (6+(w+d)/10)%10=6+(w+d)/10 := by omega
  rw [digit] at image
  rcases wq with wq | wq <;> rcases cq with cq | cq <;> omega

theorem ten_source (w d : Nat) (hw : w≤18) (hd : d≤1)
    (image : w%10+(6+(w+d)/10)%10=10) : w=4 ∨ w=13 := by
  have wq : w/10=0 ∨ w/10=1 := by omega
  have cq : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  have digit : (6+(w+d)/10)%10=6+(w+d)/10 := by omega
  rw [digit] at image
  rcases wq with wq | wq <;> rcases cq with cq | cq <;> omega

theorem moving_sixth_image (w r e : Nat) :
    ((step 56 [14,12,15,1,6,w,r] e).take 6).getD 5 0=
      (r+w/10)%10+(w+(r+e)/10)%10 := by rfl

theorem nine_next_upper (w r e : Nat)
    (hw : w=3 ∨ w=12) (hr : r≤18) (he : e≤1) :
    (r+w/10)%10+(w+(r+e)/10)%10≤13 := by
  have quotient : (r+e)/10≤1 := by omega
  rcases hw with rfl | rfl
  · have digit : (3+(r+e)/10)%10=3+(r+e)/10 := by omega
    have low : r%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt r (by decide))
    change r%10+(3+(r+e)/10)%10≤13
    rw [digit]
    omega
  · have digit : (12+(r+e)/10)%10=2+(r+e)/10 := by omega
    have low : (r+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt (r+1) (by decide))
    change (r+1)%10+(12+(r+e)/10)%10≤13
    rw [digit]
    omega

theorem ten_next_upper (w r e : Nat)
    (hw : w=4 ∨ w=13) (hr : r≤18) (he : e≤1) :
    (r+w/10)%10+(w+(r+e)/10)%10≤14 := by
  have quotient : (r+e)/10≤1 := by omega
  rcases hw with rfl | rfl
  · have digit : (4+(r+e)/10)%10=4+(r+e)/10 := by omega
    have low : r%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt r (by decide))
    change r%10+(4+(r+e)/10)%10≤14
    rw [digit]
    omega
  · have digit : (13+(r+e)/10)%10=3+(r+e)/10 := by omega
    have low : (r+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt (r+1) (by decide))
    change (r+1)%10+(13+(r+e)/10)%10≤14
    rw [digit]
    omega

#print axioms seven_ports
#print axioms boundary55_sixth
#print axioms moving_fifth_image
#print axioms nine_source
#print axioms ten_source
#print axioms moving_sixth_image
#print axioms nine_next_upper
#print axioms ten_next_upper
end W20ScalarT240.Terminal57SevenElevenSevenIncoming
