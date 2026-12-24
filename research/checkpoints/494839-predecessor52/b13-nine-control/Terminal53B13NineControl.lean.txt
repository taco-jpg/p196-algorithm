import P196.W20ScalarT240.JointPhysical

/-!
A literal control for the remaining B13 sixth-nine investigation.
The two complete original edges are at127 and128, in the independent80 lap.
They retain BOTH physical exits, the actual128 moving marker, full width23,
and the true scalar carry of each row. This is not a capsB witness.

The equal source48 carries1/1 cannot satisfy either complementary-carry
MovingNineTail premise. The source47 sixth-nine occurs on clock0, so it
does not satisfy the clock1 premise of StationaryNineTail either.
Any exclusion of this profile must use additional actual history or closure.
SOURCE ONLY: compilation, official replay and axiom audit remain pending.
-/
namespace W20ScalarT240.Terminal53B13NineControl
open JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def row47 : List Nat := [13,5,12,10,6,9,14,16] ++ List.replicate 15 16
def row48 : List Nat := [7,12,5,1,14,9,9,14] ++ List.replicate 15 14
def row49 : List Nat := [10,8,6,6,5,0,5,10] ++ List.replicate 15 10

/-- Two complete original physical edges realize the local sixth-nine
carry pattern. The result asserts neither a240-row cycle nor its extension. -/
theorem two_complete_edges_with_equal_source_carries :
    edgeB 23 127 row47 row48=true ∧
    edgeB 23 128 row48 row49=true ∧
    row47.getD 5 0=9 ∧ clock 127=0 ∧
    lowCarry 127 row47 6=0 ∧ highCarry 127 row47 6=1 ∧
    row48.getD 5 0=9 ∧
    lowCarry 128 row48 6=1 ∧ highCarry 128 row48 6=1 ∧
    row49.getD 4 0=5 ∧ highCarry 129 row49 5=0 := by
  decide +kernel

#print axioms two_complete_edges_with_equal_source_carries
end W20ScalarT240.Terminal53B13NineControl
