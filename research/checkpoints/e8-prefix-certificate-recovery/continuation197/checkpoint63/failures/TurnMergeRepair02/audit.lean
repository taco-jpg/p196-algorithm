import CompactRootTurnMerge
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootOneFourthLayer
open Rec0Rotation.CompactRootTurnMerge
set_option autoImplicit false
set_option Elab.async false

example (f : Block → Bit)
    (p1 p2 p3 p4 : Time80 → Port) (x1 x2 x3 x4 : Time80 → Nat)
    (h1 : Link (liftEighty p1) (liftEighty x1) (liftEighty (turnProfile f)))
    (h2 : Link (liftEighty p2) (liftEighty x2) (liftEighty p1))
    (h3 : Link (liftEighty p3) (liftEighty x3) (liftEighty p2))
    (h4 : Link (liftEighty p4) (liftEighty x4) (liftEighty p3)) :
    p1=mergeProfile ∨ p3=branchOneInner :=
  turn_four_incoming_merge f p1 p2 p3 p4 x1 x2 x3 x4 h1 h2 h3 h4

#print axioms turn_four_incoming_merge

example :
    Link (liftEighty mergeProfile) (liftEighty (phaseColumn 0 9 9 10))
      (liftEighty (turnProfile (fun _ => 0))) :=
  turn_merge_construct

#print axioms turn_merge_construct

example :
    ∃ p q : Time80 → Port,
      Link (liftEighty branchOneInner) (liftEighty (phaseColumn 18 14 9 8))
        (liftEighty p) ∧
      Link (liftEighty p) (liftEighty (phaseColumn 5 10 2 12)) (liftEighty q) ∧
      Link (liftEighty q) (liftEighty (phaseColumn 5 14 9 12))
        (liftEighty (turnProfile (fun _ => 0))) :=
  turn_branch_one_construct

#print axioms turn_branch_one_construct
