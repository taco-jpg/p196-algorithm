import CompactRootBranchOneClosure
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootOneThirdLayer
open Rec0Rotation.CompactRootOneFourthLayer
open Rec0Rotation.CompactRootTurnMerge
open Rec0Rotation.CompactRootBranchOneClosure
set_option autoImplicit false
set_option Elab.async false

example
    (p1 p2 p3 p4 p5 p6 p7 p8 : Time80 → Port)
    (x1 x2 x3 x4 x5 x6 x7 x8 : Time80 → Nat)
    (h1 : Link (liftEighty p1) (liftEighty x1) (liftEighty branchOneInner))
    (h2 : Link (liftEighty p2) (liftEighty x2) (liftEighty p1))
    (h3 : Link (liftEighty p3) (liftEighty x3) (liftEighty p2))
    (h4 : Link (liftEighty p4) (liftEighty x4) (liftEighty p3))
    (h5 : Link (liftEighty p5) (liftEighty x5) (liftEighty p4))
    (h6 : Link (liftEighty p6) (liftEighty x6) (liftEighty p5))
    (h7 : Link (liftEighty p7) (liftEighty x7) (liftEighty p6))
    (h8 : Link (liftEighty p8) (liftEighty x8) (liftEighty p7)) :
    (∃ f : Block → Bit,
      p2=Rec0Rotation.CompactVariableRoot.rootFamily f ∧
      x2=Rec0Rotation.CompactRootZeroBranchReturn.returnColumn) ∨
      p5=mergeProfile ∨ p7=branchOneInner :=
  branch_one_eight_incoming_cases p1 p2 p3 p4 p5 p6 p7 p8
    x1 x2 x3 x4 x5 x6 x7 x8 h1 h2 h3 h4 h5 h6 h7 h8

example :
    ∃ p q : Time80 → Port,
      Link (liftEighty branchOneInner) (liftEighty (phaseColumn 18 14 9 8))
        (liftEighty p) ∧
      Link (liftEighty p) (liftEighty (phaseColumn 5 10 2 12)) (liftEighty q) ∧
      Link (liftEighty q) (liftEighty (phaseColumn 5 14 9 12))
        (liftEighty (turnProfile (fun _ => 0))) ∧
      Link (liftEighty (turnProfile (fun _ => 0))) (liftEighty turnColumn)
        (liftEighty (fourthProfile (fun _ => 1))) ∧
      Link (liftEighty (fourthProfile (fun _ => 1))) (liftEighty fourthColumn)
        (liftEighty (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) ∧
      Link (liftEighty (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0)))
        (liftEighty (oneThirdColumn (fun _ => 0)))
        (liftEighty (secondProfile (fun _ => 1) (fun _ => 0))) ∧
      Link (liftEighty (secondProfile (fun _ => 1) (fun _ => 0)))
        (liftEighty (secondColumn (fun _ => 1))) (liftEighty branchOneInner) :=
  branch_one_seven_link_cycle

#print axioms Rec0Rotation.CompactRootBranchOneClosure.branch_one_eight_incoming_cases
#print axioms Rec0Rotation.CompactRootBranchOneClosure.branch_one_seven_link_cycle
