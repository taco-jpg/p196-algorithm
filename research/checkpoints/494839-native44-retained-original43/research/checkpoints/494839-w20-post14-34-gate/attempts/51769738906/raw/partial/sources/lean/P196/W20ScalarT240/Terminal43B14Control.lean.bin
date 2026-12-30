import P196.W20ScalarT240.Terminal44B14Boundary

/-!
One genuine earlier clock-zero edge extends the saved head9 control.
The predecessor was obtained by symbolic digit/carry inversion of the
existing complete row124. No constructor, solver or source census is used.
The existing nine-edge theorem is composed directly, not reevaluated.

These are complete width23 words with both actual scalar exits. They do
not form a240-row cap, assert extension through42, or decide P196.
SOURCE ONLY: compilation, official replay and axiom audit are pending.
-/
namespace W20ScalarT240.Terminal43B14Control
open Terminal44B14Boundary JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def row43 : List Nat :=
  [11,12,10,0,10,0,1,3,11] ++ List.replicate 14 10

/-- The same width23 history now satisfies all ten original edges123..132.
The actual low and high normalization outputs at123 are recorded explicitly. -/
theorem ten_complete_edges_with_head_nine :
    edgeB 23 123 row43 row44 = true ∧
    norm row43 (leftLow 123 (cut 123)) =
      ([1,3,1,1,0,1,1,3,1] ++ List.replicate 14 1,1) ∧
    norm row43.reverse (scalarCarry 123) =
      (([2,3,0,1,0,0,1,4,2] ++ List.replicate 14 1).reverse,1) ∧
    edgeB 23 124 row44 row45 = true ∧
    edgeB 23 125 row45 row46 = true ∧
    edgeB 23 126 row46 row47 = true ∧
    edgeB 23 127 row47 row48 = true ∧
    edgeB 23 128 row48 row49 = true ∧
    edgeB 23 129 row49 row50 = true ∧
    edgeB 23 130 row50 row51 = true ∧
    edgeB 23 131 row51 row52 = true ∧
    edgeB 23 132 row52 row53 = true ∧
    row45.take 4 = [9,7,3,2] ∧
    row46.take 6 = [9,15,6,4,2,7] ∧
    lowCarry 127 row47 6 = 0 ∧ highCarry 127 row47 6 = 1 ∧
    row48.take 6 = [7,12,5,1,14,9] ∧
    lowCarry 128 row48 6 = 1 ∧ highCarry 128 row48 6 = 1 ∧
    row49.getD 4 0 = 5 ∧ highCarry 129 row49 5 = 0 ∧
    row50.getD 4 0 = 10 ∧
    row51.getD 4 0 = 4 ∧ highCarry 131 row51 5 = 0 ∧
    row52.take 5 = [13,17,2,13,8] ∧ highCarry 132 row52 5 = 1 ∧
    row53.take 4 = [12,10,6,12] ∧ highCarry 133 row53 4 = 1 := by
  have hnew :
      edgeB 23 123 row43 row44 = true ∧
      norm row43 (leftLow 123 (cut 123)) =
        ([1,3,1,1,0,1,1,3,1] ++ List.replicate 14 1,1) ∧
      norm row43.reverse (scalarCarry 123) =
        (([2,3,0,1,0,0,1,4,2] ++ List.replicate 14 1).reverse,1) := by
    decide +kernel
  exact ⟨hnew.1,hnew.2.1,hnew.2.2,head_nine_nine_edge_control⟩

#print axioms ten_complete_edges_with_head_nine
end W20ScalarT240.Terminal43B14Control
