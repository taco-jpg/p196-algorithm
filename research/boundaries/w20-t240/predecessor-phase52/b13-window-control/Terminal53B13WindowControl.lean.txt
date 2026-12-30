import P196.W20ScalarT240.JointPhysical

/-!
A coherent complete-word control for the B14 sixth-nine wrap branch.
The NINE width23 words are shared across actual125->126->...->133.
Every edge uses original edgeB, with actual scalar exits, stationary right
append guards and moving consumed markers. No independent inlet is supplied.

This is a new literal history. Its deeper coefficients differ from the
earlier two-edge control, which remains unchanged. No240-row capsB witness,
remaining-history extension, native query, or P196 decision is asserted.
SOURCE ONLY: compilation, official replay and axiom audit remain pending.
-/
namespace W20ScalarT240.Terminal53B13WindowControl
open JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def row45 : List Nat := [4,7,13,1,11,3] ++ List.replicate 17 4
def row46 : List Nat := [9,15,6,4,2,7] ++ List.replicate 17 8
def row47 : List Nat := [13,5,12,10,6,9,15] ++ List.replicate 16 16
def row48 : List Nat := [7,12,5,1,14,9,11] ++ List.replicate 16 14
def row49 : List Nat := [10,8,6,6,5,2,7] ++ List.replicate 16 10
def row50 : List Nat := [0,17,12,12,10,4,15,1] ++ List.replicate 15 2
def row51 : List Nat := [6,8,11,6,4,5,10,7,3] ++ List.replicate 14 4
def row52 : List Nat := [13,17,2,13,8,11,0,15,6] ++ List.replicate 14 8
def row53 : List Nat := [12,10,6,12,10,2,6,12,14] ++ List.replicate 14 16

/-- Eight complete original edges retain the B14 wrap and the Y8 temporal
carry history. Source52 and source49 inward bits are explicitly distinct. -/
theorem eight_complete_edges_with_wrap :
    edgeB 23 125 row45 row46=true ∧
    edgeB 23 126 row46 row47=true ∧
    edgeB 23 127 row47 row48=true ∧
    edgeB 23 128 row48 row49=true ∧
    edgeB 23 129 row49 row50=true ∧
    edgeB 23 130 row50 row51=true ∧
    edgeB 23 131 row51 row52=true ∧
    edgeB 23 132 row52 row53=true ∧
    row46.getD 4 0=2 ∧ row46.getD 5 0=7 ∧
    lowCarry 126 row46 6=0 ∧ highCarry 126 row46 6=0 ∧
    row47.take 6=[13,5,12,10,6,9] ∧
    lowCarry 127 row47 6=0 ∧ highCarry 127 row47 6=1 ∧
    row48.take 6=[7,12,5,1,14,9] ∧
    lowCarry 128 row48 6=1 ∧ highCarry 128 row48 6=1 ∧
    row49.getD 4 0=5 ∧ highCarry 129 row49 5=0 ∧
    row50.getD 4 0=10 ∧ row51.getD 4 0=4 ∧ highCarry 131 row51 5=0 ∧
    row52.take 5=[13,17,2,13,8] ∧ highCarry 132 row52 5=1 ∧
    row53.take 4=[12,10,6,12] ∧ highCarry 133 row53 4=1 := by
  decide +kernel

#print axioms eight_complete_edges_with_wrap
end W20ScalarT240.Terminal53B13WindowControl
