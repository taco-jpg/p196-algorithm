import P196.W20ScalarT240.Terminal53TwelveIncomingAlgebra

namespace W20ScalarT240.Terminal57SevenElevenEightClosed
open Terminal53IncomingBounds Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem source_fifth (u v d L : Nat)
    (hu : u=6 ∨ u=15) (hv : v≤18) (hd : d≤1) (hL : L≤1)
    (image : (v+(u+L)/10)%10+(u+(v+d)/10)%10=11) :
    v=5 ∨ v=14 := by
  have hC : (v+d)/10=0 ∨ (v+d)/10=1 := by omega
  have hvq : v/10=0 ∨ v/10=1 := by omega
  have hvq1 : (v+1)/10=0 ∨ (v+1)/10=1 := by omega
  rcases hu with rfl | rfl
  · have low : (6+L)/10=0 := by omega
    have digit : (6+(v+d)/10)%10=6+(v+d)/10 := by omega
    rw [low,Nat.add_zero,digit] at image
    rcases hC with hC | hC <;> rcases hvq with hvq | hvq <;> omega
  · have low : (15+L)/10=1 := by omega
    have digit : (15+(v+d)/10)%10=5+(v+d)/10 := by omega
    rw [low,digit] at image
    rcases hC with hC | hC <;> rcases hvq1 with hvq1 | hvq1 <;> omega

theorem incoming_eleven_ports (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (image : row53 s t u v d=[12,14,12,11]) :
    (u=6 ∨ u=15) ∧ (v=5 ∨ v=14) := by
  have entry : (row53 s t u v d).take 3=[12,14,12] := by
    rw [image]
    rfl
  have prior := Terminal53TwelveIncoming.source_coordinates
    s t u v d hsrc hu hv hd entry
  have hL : low3 s t≤1 := by
    rcases prior.1 with h | h <;> omega
  have fourth : (row53 s t u v d).getD 3 0=11 := by
    rw [image]
    rfl
  rw [(coordinate_image s t u v d).2.2] at fourth
  change (v+(u+low3 s t)/10)%10+(u+(v+d)/10)%10=11 at fourth
  exact ⟨prior.2,source_fifth u v d (low3 s t) prior.2 hv hd hL fourth⟩

theorem reflected_fifth_upper (v w L d : Nat)
    (hv : v=5 ∨ v=14) (hd : d≤1) :
    (w+L)%10+(v+d)%10≤15 := by
  have digit := Nat.mod_lt (w+L) (by decide : 0<10)
  rcases hv with rfl | rfl <;> omega

def next54 (z a : Nat) : Nat := (z+1)%10+(z+a)%10
def next55 (y b : Nat) : Nat := y%10+(4+(y+b)/10)%10
def next56 (v c : Nat) : Nat := (v+1)%10+(v+c)%10
def next57 (w d : Nat) : Nat := w%10+(1+(w+d)/10)%10

theorem fifth54_image (z a : Nat) :
    ((step 53 [12,14,12,11,z] a).take 5).getD 4 0=next54 z a := by
  rfl
theorem fifth55_image (y b : Nat) :
    ((step 54 [5,10,6,4,y] b).take 5).getD 4 0=next55 y b := by
  rfl
theorem fifth56_image (v c : Nat) :
    ((step 55 [7,6,7,10,v] c).take 5).getD 4 0=next56 v c := by
  rfl
theorem fourth57_image (w d : Nat) :
    ((step 56 [14,12,15,1,w] d).take 4).getD 3 0=next57 w d := by
  rfl

private theorem first_upper (z a : Nat) (hz : z≤15) (ha : a≤1)
    (source : (z+a)/10=1) : next54 z a≤12 := by
  have splitValue : z=9 ∨ 10≤z := by omega
  rcases splitValue with rfl | hten
  · have one : a=1 := by omega
    rw [one]
    change 0≤12
    omega
  · have left : (z+1)%10=z+1-10 := by omega
    have right : (z+a)%10=z+a-10 := by omega
    unfold next54
    rw [left,right]
    omega

private theorem second_upper (y b : Nat) (hy : y≤12) (hb : b≤1) :
    next55 y b≤14 := by
  have quotient : (y+b)/10≤1 := by omega
  have digit := Nat.mod_lt y (by decide : 0<10)
  have high : (4+(y+b)/10)%10=4+(y+b)/10 := by omega
  unfold next55
  rw [high]
  omega

private theorem third_upper (v c : Nat) (hv : v≤14) (hc : c≤1)
    (source : (v+c)/10=1) : next56 v c≤10 := by
  have splitValue : v=9 ∨ 10≤v := by omega
  rcases splitValue with rfl | hten
  · have one : c=1 := by omega
    rw [one]
    change 0≤10
    omega
  · have left : (v+1)%10=v+1-10 := by omega
    have right : (v+c)%10=v+c-10 := by omega
    unfold next56
    rw [left,right]
    omega

private theorem fourth_eight (w d : Nat) (hw : w≤10) (hd : d≤1)
    (image : next57 w d=8) : w=7 := by
  have wq : w/10=0 ∨ w/10=1 := by omega
  have cq : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  have digit : (1+(w+d)/10)%10=1+(w+d)/10 := by omega
  unfold next57 at image
  rw [digit] at image
  rcases wq with wq | wq <;> rcases cq with cq | cq <;> omega

private theorem third_seven (v c : Nat) (hv : v≤14) (hc : c≤1)
    (source : (v+c)/10=1) (image : next56 v c=7) :
    v=13 ∧ c=0 := by
  have splitValue : v=9 ∨ 10≤v := by omega
  rcases splitValue with rfl | hten
  · have one : c=1 := by omega
    rw [one] at image
    change 0=7 at image
    omega
  · have left : (v+1)%10=v+1-10 := by omega
    have right : (v+c)%10=v+c-10 := by omega
    unfold next56 at image
    rw [left,right] at image
    omega

private theorem second_thirteen (y b : Nat) (hy : y≤12) (hb : b≤1)
    (image : next55 y b=13) : y=9 ∧ b=0 := by
  have yq : y/10=0 ∨ y/10=1 := by omega
  have cq : (y+b)/10=0 ∨ (y+b)/10=1 := by omega
  have digit : (4+(y+b)/10)%10=4+(y+b)/10 := by omega
  unfold next55 at image
  rw [digit] at image
  rcases yq with yq | yq <;> rcases cq with cq | cq <;> omega

private theorem first_nine (z a : Nat) (hz : z≤15) (ha : a≤1)
    (source : (z+a)/10=1) (image : next54 z a=9) :
    z=14 ∧ a=0 := by
  have splitValue : z=9 ∨ 10≤z := by omega
  rcases splitValue with rfl | hten
  · have one : a=1 := by omega
    rw [one] at image
    change 0=9 at image
    omega
  · have left : (z+1)%10=z+1-10 := by omega
    have right : (z+a)%10=z+a-10 := by omega
    unfold next54 at image
    rw [left,right] at image
    omega

/-- Four distinct depth-five inlets; the old high gates stay at53 and55. -/
theorem eight_ports (z a b c d : Nat)
    (hz : z≤15) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (first : (z+a)/10=1)
    (middle : (next55 (next54 z a) b+c)/10=1)
    (last : next57 (next56 (next55 (next54 z a) b) c) d=8) :
    z=14 ∧ a=0 ∧ b=0 ∧ c=0 ∧ next54 z a=9 ∧
      next55 (next54 z a) b=13 ∧
      next56 (next55 (next54 z a) b) c=7 := by
  have hU := first_upper z a hz ha first
  have hV := second_upper (next54 z a) b hU hb
  have hW := third_upper (next55 (next54 z a) b) c hV hc middle
  have W := fourth_eight (next56 (next55 (next54 z a) b) c) d hW hd last
  have VC := third_seven (next55 (next54 z a) b) c hV hc middle W
  have UB := second_thirteen (next54 z a) b hU hb VC.1
  have ZA := first_nine z a hz ha first UB.1
  exact ⟨ZA.1,ZA.2,UB.2,VC.2,UB.1,VC.1,W⟩

#print axioms incoming_eleven_ports
#print axioms reflected_fifth_upper
#print axioms fifth54_image
#print axioms fifth55_image
#print axioms fifth56_image
#print axioms fourth57_image
#print axioms eight_ports
end W20ScalarT240.Terminal57SevenElevenEightClosed
