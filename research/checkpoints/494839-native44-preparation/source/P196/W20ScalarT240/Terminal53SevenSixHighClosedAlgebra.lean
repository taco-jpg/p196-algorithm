import Lean
import P196.W20ScalarT240.Terminal53SevenIncomingAlgebra

namespace W20ScalarT240.Terminal53SevenSixHighClosed
open Terminal53IncomingBounds Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenSixLow3" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
    `W20ScalarT240.Terminal53IncomingBounds.low3_bound)
private abbrev low3_bound := p196SevenSixLow3

private theorem source_fifth (u v d L : Nat)
    (hu : u=5 ∨ u=14) (hv : v≤18) (hd : d≤1) (hL : L≤1)
    (image : (v+(u+L)/10)%10+(u+(v+d)/10)%10=6) :
    v=1 ∨ v=10 := by
  have hC : (v+d)/10=0 ∨ (v+d)/10=1 := by omega
  have hvq : v/10=0 ∨ v/10=1 := by omega
  have hvq1 : (v+1)/10=0 ∨ (v+1)/10=1 := by omega
  rcases hu with rfl | rfl
  · have low : (5+L)/10=0 := by omega
    have digit : (5+(v+d)/10)%10=5+(v+d)/10 := by omega
    rw [low,Nat.add_zero,digit] at image
    rcases hC with hC | hC <;> rcases hvq with hvq | hvq <;> omega
  · have low : (14+L)/10=1 := by omega
    have digit : (14+(v+d)/10)%10=4+(v+d)/10 := by omega
    rw [low,digit] at image
    rcases hC with hC | hC <;> rcases hvq1 with hvq1 | hvq1 <;> omega

/-- Project only the fourth-six fiber of the retained incoming52 inverse. -/
theorem incoming_six_ports (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (image : row53 s t u v d=[12,10,7,6]) :
    (u=5 ∨ u=14) ∧ (v=1 ∨ v=10) := by
  have entry : (row53 s t u v d).take 3=[12,10,7] := by
    rw [image]
    rfl
  have prior := Terminal53SevenIncoming.incoming_ports
    s t u v d hsrc hu hv hd entry
  have fourth : (row53 s t u v d).getD 3 0=6 := by
    rw [image]
    rfl
  rw [(coordinate_image s t u v d).2.2] at fourth
  change (v+(u+low3 s t)/10)%10+(u+(v+d)/10)%10=6 at fourth
  exact ⟨prior.1,source_fifth u v d (low3 s t) prior.1 hv hd
    (low3_bound s t hsrc) fourth⟩

theorem reflected_fifth_upper (v w L d : Nat)
    (hv : v=1 ∨ v=10) (hd : d≤1) :
    (w+L)%10+(v+d)%10≤11 := by
  have digit := Nat.mod_lt (w+L) (by decide : 0<10)
  rcases hv with rfl | rfl <;> omega

def next54 (z a : Nat) : Nat := z%10+(z+a)%10
def next55 (y b : Nat) : Nat := (y+1)%10+(13+(y+b)/10)%10

theorem fifth54_image (z a : Nat) :
    ((step 53 [12,10,7,6,z] a).take 5).getD 4 0=next54 z a := by
  rfl

theorem fifth55_image (y b : Nat) :
    ((step 54 [5,1,15,13,y] b).take 5).getD 4 0=next55 y b := by
  rfl

private theorem next55_small (y b : Nat) (hy : y≤3) (hb : b≤1) :
    next55 y b≤7 := by
  have quotient : (y+b)/10=0 := by omega
  have digit : (y+1)%10=y+1 := by omega
  unfold next55
  rw [quotient,digit]
  change y+1+3≤7
  omega

private theorem next55_nine (b : Nat) (hb : b≤1) :
    next55 9 b≤4 := by
  have quotient : (9+b)/10≤1 := by omega
  have digit : (13+(9+b)/10)%10=3+(9+b)/10 := by omega
  unfold next55
  rw [digit]
  change 0+(3+(9+b)/10)≤4
  omega

/-- The new actual53 and actual54 cut5 inlets remain independent. -/
theorem outgoing_upper (z a b : Nat) (hz : z≤11) (ha : a≤1) (hb : b≤1)
    (source : (z+a)/10=1) : next55 (next54 z a) b≤7 := by
  have choices : z=9 ∨ z=10 ∨ z=11 := by omega
  rcases choices with rfl | rfl | rfl
  · have one : a=1 := by omega
    rw [one]
    have image : next54 9 1=9 := by rfl
    rw [image]
    have h := next55_nine b hb
    omega
  · have image : next54 10 a=a := by
      have digit : (10+a)%10=a := by omega
      simpa only [next54,Nat.reduceMod,Nat.zero_add] using digit
    rw [image]
    exact next55_small a b (by omega) hb
  · have image : next54 11 a=2+a := by
      unfold next54
      have digit : (11+a)%10=1+a := by omega
      rw [digit]
      change 1+(1+a)=2+a
      omega
    rw [image]
    exact next55_small (2+a) b (by omega) hb

theorem high_cut_contradiction (z a b c : Nat)
    (hz : z≤11) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (first : (z+a)/10=1) (last : (next55 (next54 z a) b+c)/10=1) :
    False := by
  have upper := outgoing_upper z a b hz ha hb first
  omega

#print axioms incoming_six_ports
#print axioms reflected_fifth_upper
#print axioms fifth54_image
#print axioms fifth55_image
#print axioms outgoing_upper
#print axioms high_cut_contradiction
end W20ScalarT240.Terminal53SevenSixHighClosed
