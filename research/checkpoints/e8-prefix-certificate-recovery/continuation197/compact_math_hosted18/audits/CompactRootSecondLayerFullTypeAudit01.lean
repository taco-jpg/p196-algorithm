import CompactRootSecondLayer
open W20Spatial
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer

example (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat) :
    (Step 0 p0 x0 x1 ⟨0,1,8⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨1,0,8⟩ ∧
      Step 3 p3 x3 9 ⟨1,0,0⟩) ↔
    ∃ c d : Fin 2,
      x0=9 ∧ x1=8 ∧ x2=18 ∧ x3=9+5*c.val ∧
      p0=⟨0,1,9⟩ ∧ p1=⟨1,0,0⟩ ∧
      p2=⟨d.val,1,1+5*c.val-d.val⟩ ∧ p3=⟨1,c.val,0⟩ :=
  branch_one_four_steps_iff p0 p1 p2 p3 x0 x1 x2 x3

example (c d : Fin 20 → Fin 2) :
    Link (liftEighty (secondProfile c d)) (liftEighty (secondColumn c))
      (liftEighty branchOneInner) ∧
    Link (liftEighty branchOneInner) (liftEighty branchOneInnerColumn)
      (fun i => rootPort i.val) ∧
    rebuild (liftEighty (secondProfile c d)) (liftEighty branchOneInner) =
      liftEighty (secondColumn c) :=
  branch_one_two_links c d

example :
    ∃ p : Fin 80 → Port, ∃ y : Fin 80 → Nat,
      Link (liftEighty p) (liftEighty y) (liftEighty branchOneInner) ∧
      Link (liftEighty branchOneInner) (liftEighty branchOneInnerColumn)
        (fun i => rootPort i.val) ∧
      p 2 ≠ p 6 ∧ y 3 ≠ y 7 :=
  nonconstant_outer_two_link_witness

#print axioms Rec0Rotation.CompactRootSecondLayer.branch_one_four_steps_iff
#print axioms Rec0Rotation.CompactRootSecondLayer.branch_one_two_links
#print axioms Rec0Rotation.CompactRootSecondLayer.nonconstant_outer_two_link_witness
