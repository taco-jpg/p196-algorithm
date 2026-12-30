import Lean
import P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
import P196.W20ScalarT240.Terminal57FourthAlgebra

namespace W20ScalarT240.Terminal57SevenElevenThreeClosed
open Terminal76Boundary Terminal57SevenElevenEightClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenElevenThreeFirstUpper" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
    `W20ScalarT240.Terminal57SevenElevenEightClosed.first_upper)
private abbrev first_upper := p196SevenElevenThreeFirstUpper
elab "p196SevenElevenThreeSecondUpper" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
    `W20ScalarT240.Terminal57SevenElevenEightClosed.second_upper)
private abbrev second_upper := p196SevenElevenThreeSecondUpper
elab "p196SevenElevenThreeThirdUpper" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenEightClosedAlgebra
    `W20ScalarT240.Terminal57SevenElevenEightClosed.third_upper)
private abbrev third_upper := p196SevenElevenThreeThirdUpper

private theorem fourth_three (w d : Nat) (hw : w≤10) (hd : d≤1)
    (image : next57 w d=3) : w=2 := by
  have wq : w/10=0 ∨ w/10=1 := by omega
  have cq : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  have digit : (1+(w+d)/10)%10=1+(w+d)/10 := by omega
  unfold next57 at image
  rw [digit] at image
  rcases wq with wq | wq <;> rcases cq with cq | cq <;> omega

private theorem third_two (v c : Nat) (hv : v≤14) (hc : c≤1)
    (source : (v+c)/10=1) (image : next56 v c=2) :
    v=10 ∧ c=1 := by
  have splitValue : v=9 ∨ 10≤v := by omega
  rcases splitValue with rfl | hten
  · have one : c=1 := by omega
    rw [one] at image
    change 0=2 at image
    omega
  · have left : (v+1)%10=v+1-10 := by omega
    have right : (v+c)%10=v+c-10 := by omega
    unfold next56 at image
    rw [left,right] at image
    omega

private theorem second_ten (y b : Nat) (hy : y≤12) (hb : b≤1)
    (image : next55 y b=10) : y=6 := by
  have yq : y/10=0 ∨ y/10=1 := by omega
  have cq : (y+b)/10=0 ∨ (y+b)/10=1 := by omega
  have digit : (4+(y+b)/10)%10=4+(y+b)/10 := by omega
  unfold next55 at image
  rw [digit] at image
  rcases yq with yq | yq <;> rcases cq with cq | cq <;> omega

private theorem first_six (z a : Nat) (hz : z≤15) (ha : a≤1)
    (source : (z+a)/10=1) (image : next54 z a=6) :
    z=12 ∧ a=1 := by
  have splitValue : z=9 ∨ 10≤z := by omega
  rcases splitValue with rfl | hten
  · have one : a=1 := by omega
    rw [one] at image
    change 0=6 at image
    omega
  · have left : (z+1)%10=z+1-10 := by omega
    have right : (z+a)%10=z+a-10 := by omega
    unfold next54 at image
    rw [left,right] at image
    omega

theorem three_ports (z a b c d : Nat)
    (hz : z≤15) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (first : (z+a)/10=1)
    (middle : (next55 (next54 z a) b+c)/10=1)
    (last : next57 (next56 (next55 (next54 z a) b) c) d=3) :
    z=12 ∧ a=1 ∧ c=1 ∧ next54 z a=6 ∧
      next55 (next54 z a) b=10 ∧
      next56 (next55 (next54 z a) b) c=2 := by
  have hU := first_upper z a hz ha first
  have hV := second_upper (next54 z a) b hU hb
  have hW := third_upper (next55 (next54 z a) b) c hV hc middle
  have W := fourth_three (next56 (next55 (next54 z a) b) c) d hW hd last
  have VC := third_two (next55 (next54 z a) b) c hV hc middle W
  have U := second_ten (next54 z a) b hU hb VC.1
  have ZA := first_six z a hz ha first U
  exact ⟨ZA.1,ZA.2,VC.2,U,VC.1,W⟩

theorem incoming_fifth_lower (u d : Nat) (hu : u≤18) (hd : d≤1) :
    2≤((step 56 [14,12,15,1,2,u] d).take 5).getD 4 0 := by
  change 2≤u%10+(2+(u+d)/10)%10
  have quotient : (u+d)/10≤1 := by omega
  have digit : (2+(u+d)/10)%10=2+(u+d)/10 := by omega
  rw [digit]
  omega

/-- Eight literal old-prefix checks, preserving all three old suffix bits. -/
theorem old_three_rows (b c d : Fin 2) :
    Terminal57Fourth.row58 9 3 0=[16,18,14,6] ∧
    Terminal57Fourth.row59 9 3 0 b=[15,16,14,11] ∧
    Terminal57Fourth.row60 9 3 0 b c=[11,14,10,3+c.val] ∧
    Terminal57Fourth.row61 9 3 0 b c d=[7,6,4+c.val] := by
  rcases b with ⟨b,hb⟩
  rcases c with ⟨c,hc⟩
  rcases d with ⟨d,hd⟩
  have bbit : b=0 ∨ b=1 := by omega
  have cbit : c=0 ∨ c=1 := by omega
  have dbit : d=0 ∨ d=1 := by omega
  rcases bbit with rfl | rfl <;>
    rcases cbit with rfl | rfl <;>
    rcases dbit with rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩

def late58 (z a : Nat) : Nat := z%10+(z+a)%10
def late59 (u b : Nat) : Nat := u%10+(6+(u+b)/10)%10
def late60 (v c : Nat) : Nat := (v+1)%10+(v+c)%10
def late61 (w d : Nat) : Nat := w%10+(3+(w+d)/10)%10

theorem fifth58_image (z a : Nat) :
    ((step 57 [8,9,7,3,z] a).take 5).getD 4 0=late58 z a := by rfl
theorem fifth59_image (u b : Nat) :
    ((step 58 [16,18,14,6,u] b).take 5).getD 4 0=late59 u b := by rfl
theorem fifth60_image (v c : Nat) :
    ((step 59 [15,16,14,11,v] c).take 5).getD 4 0=late60 v c := by rfl
theorem fourth61_image (w d : Nat) :
    ((step 60 [11,14,10,3,w] d).take 4).getD 3 0=late61 w d := by rfl

/-- The accepted61 upper bound forces the actual57 fifth to zero. -/
theorem future_zero (z a b c d : Nat)
    (hz : z≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (source : (z+a)/10=0)
    (middle : (late59 (late58 z a) b+c)/10=0)
    (target : late61 (late60 (late59 (late58 z a) b) c) d≤8) :
    z=0 := by
  have zeq : z%10=z := by omega
  have zaeq : (z+a)%10=z+a := by omega
  have ueq : late58 z a=2*z+a := by
    unfold late58
    rw [zeq,zaeq]
    omega
  have ub : late58 z a≤18 := by rw [ueq]; omega
  have uq : (late58 z a+b)/10≤1 := by omega
  have high : (6+(late58 z a+b)/10)%10=6+(late58 z a+b)/10 := by omega
  have veq : late59 (late58 z a) b=
      (late58 z a)%10+6+(late58 z a+b)/10 := by
    unfold late59
    rw [high]
    omega
  have vl : 6≤late59 (late58 z a) b := by omega
  have vu : late59 (late58 z a) b≤9 := by omega
  by_cases v9 : late59 (late58 z a) b=9
  · have c0 : c=0 := by omega
    have w9 : late60 (late59 (late58 z a) b) c=9 := by
      simpa only [v9,c0] using (show late60 9 0=9 from rfl)
    have dq : (9+d)/10≤1 := by omega
    have digit : (3+(9+d)/10)%10=3+(9+d)/10 := by omega
    have lower : 12≤late61 9 d := by
      unfold late61
      rw [digit]
      omega
    rw [w9] at target
    omega
  · have v8 : late59 (late58 z a) b≤8 := by omega
    have left : (late59 (late58 z a) b+1)%10=late59 (late58 z a) b+1 := by omega
    have right : (late59 (late58 z a) b+c)%10=late59 (late58 z a) b+c := by omega
    have weq : late60 (late59 (late58 z a) b) c=
        2*late59 (late58 z a) b+c+1 := by
      unfold late60
      rw [left,right]
      omega
    have wl : 13≤late60 (late59 (late58 z a) b) c := by omega
    have wu : late60 (late59 (late58 z a) b) c≤18 := by omega
    have wq : (late60 (late59 (late58 z a) b) c+d)/10=1 := by omega
    have wm : (late60 (late59 (late58 z a) b) c)%10=
        late60 (late59 (late58 z a) b) c-10 := by omega
    have last : late61 (late60 (late59 (late58 z a) b) c) d=
        late60 (late59 (late58 z a) b) c-6 := by
      unfold late61
      rw [wq,wm]
      omega
    have v6 : late59 (late58 z a) b=6 := by omega
    have uq0 : (late58 z a+b)/10=0 := by omega
    have um : (late58 z a)%10=late58 z a := by omega
    rw [um] at veq
    omega

#print axioms three_ports
#print axioms incoming_fifth_lower
#print axioms old_three_rows
#print axioms fifth58_image
#print axioms fifth59_image
#print axioms fifth60_image
#print axioms fourth61_image
#print axioms future_zero
end W20ScalarT240.Terminal57SevenElevenThreeClosed
