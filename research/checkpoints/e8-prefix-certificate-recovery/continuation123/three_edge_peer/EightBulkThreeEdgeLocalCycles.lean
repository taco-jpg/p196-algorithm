import Std

/-!
SOURCE ONLY, UNCOMPILED.

Finite obstruction to eliminating all remaining profile parameters using
only the phase3 odd, phase4 even, and phase5 odd interior recurrences.
State64*a+32*l3+16*h3next+8*l4+4*h4+2*l5+h5 retains the phase3
coefficient and both later scan pairs. The shifted phase3 high scan is
at the next column; its recurrence uses the next coefficient.
These closed local walks do not assert an actual cap return or an orbit
of196. Actual endpoint ports and boundary constraints remain essential.
-/
namespace NeutralNineCap.EightBulkThreeEdgeLocalCycles

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private def phaseFour (u : Nat) : Nat :=
  (u/64+u/32%2)%10+(u/64+u/16%2)%10

private def phaseFive (u v : Nat) : Nat :=
  (phaseFour v+v/8%2)%10+(phaseFour u+v/4%2)%10

/-- The three original interior recurrences, with the phase3 high scan
shifted forward by one column. -/
def threeEdgeArc (u v d : Nat) : Bool :=
  decide (v/32%2=(u/64+u/32%2)/10 ∧
    u/16%2=(v/64+v/16%2)/10 ∧
    v/8%2=(phaseFour u+u/8%2)/10 ∧
    u/4%2=(phaseFour u+v/4%2)/10 ∧
    v/2%2=(phaseFive u v+u/2%2)/10 ∧
    u%2=(phaseFive u v+v%2)/10 ∧
    ((phaseFive u v+u/2%2)%10+(phaseFive u v+v%2)%10)%9=d)

/-- A positive even closed walk of bounded states, starting in parity0. -/
def threeEdgeClosedWalk (d : Nat) (xs : List Nat) : Bool :=
  decide (0<xs.length ∧ xs.length%2=0) &&
  xs.all (fun u => decide (u<1216)) &&
  (List.range xs.length).all (fun i =>
    threeEdgeArc (xs.getD i 0) (xs.getD ((i+1)%xs.length) 0)
      (if i%2=0 then d else 9-d))

/-- Each remaining nonzero parameter has a concrete closed local walk.
No original boundary-port or actual return witness is supplied. -/
theorem remaining_parameter_has_three_edge_closed_walk (d : Nat)
    (hd : d=1 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=8) :
    ∃ xs : List Nat, threeEdgeClosedWalk d xs=true := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[752,672,96,64,64,80,656,752,624,800,97,211,835,114,768,32,80,704,48,720,672,112,640,160,81,851,819,754],by decide⟩
  · exact ⟨[859,754,736,96,129,211,598,980,809,179,835,162,340,601],by decide⟩
  · exact ⟨[294,516,8,193,195,278,1028,105,275,707],by decide⟩
  · exact ⟨[707,294,516,8,193,195,278,1028,105,275],by decide⟩
  · exact ⟨[754,736,96,129,211,598,980,809,179,835,162,340,601,859],by decide⟩
  · exact ⟨[672,96,64,64,80,656,752,624,800,97,211,835,114,768,32,80,704,48,720,672,112,640,160,81,851,819,754,752],by decide⟩

end NeutralNineCap.EightBulkThreeEdgeLocalCycles

#print axioms NeutralNineCap.EightBulkThreeEdgeLocalCycles.remaining_parameter_has_three_edge_closed_walk
