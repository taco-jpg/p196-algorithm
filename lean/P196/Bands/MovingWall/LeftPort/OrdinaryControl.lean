import P196.Bands.MovingWall.NineWireCore

/-!
Ordinary control for the growth-phase port at the end of a fixed left segment.
The two positive ordinary numbers have the same source and target four-pair
prefixes, while their actual high carry at cut four differs. The last two
fixed source coefficients are the rec0 phase-zero boundary coefficients 7,13.
This is a one-step control, not a periodic seam or a Lychrel certificate.
-/

namespace MovingWall.LeftPort.Control
open Agent120.Neutral MovingWall.NineWire

def n0 : Nat := 8004009799
def n1 : Nat := 8004899799
def p0 : List Nat := pairs (digits 10 n0)
def p1 : List Nat := pairs (digits 10 n1)
def q0 : List Nat := pairs (digits 10 (step 10 n0))
def q1 : List Nat := pairs (digits 10 (step 10 n1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem ordinary_growth_port_control :
    0 < n0 ∧ 0 < n1 ∧
    p0 = [17,9,7,13,0,0,13,7,9,17] ∧
    p1 = [17,9,7,13,17,17,13,7,9,17] ∧
    p0.take 4 = p1.take 4 ∧
    q0.take 4 = [8,7,17,11] ∧ q1.take 4 = [8,7,17,11] ∧
    (norm 10 p0 0).2 = 1 ∧ (norm 10 p1 0).2 = 1 ∧
    carryAt p0 4 = 1 ∧ carryAt p1 4 = 1 ∧
    beAt p0 3 = 1 ∧ beAt p1 3 = 1 ∧
    beAt p0 4 = 0 ∧ beAt p1 4 = 1 := by
  decide +kernel

end MovingWall.LeftPort.Control

#print axioms MovingWall.LeftPort.Control.ordinary_growth_port_control
