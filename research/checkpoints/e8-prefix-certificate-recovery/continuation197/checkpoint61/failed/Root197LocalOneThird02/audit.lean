import CompactRootOneThirdLayer
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootOneThirdLayer

example (d b : Fin 2)
    (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat) :
    (Step 0 p0 x0 x1 ⟨0,1,9⟩ ∧
      Step 1 p1 x1 x2 ⟨1,0,0⟩ ∧
      Step 2 p2 x2 x3 ⟨d.val,1,6-d.val⟩ ∧
      Step 3 p3 x3 (2+5*b.val) ⟨1,1,0⟩) ↔
    ∃ e l : Fin 2,
      x0=2+5*d.val ∧ x1=12+5*d.val ∧ x2=5+9*d.val ∧ x3=10+3*b.val ∧
      p0=⟨e.val,0,2+5*d.val+e.val⟩ ∧ p1=⟨1-d.val,1,0⟩ ∧
      p2=⟨l.val,d.val,5+3*b.val+d.val-l.val⟩ ∧ p3=⟨1-b.val,1,0⟩ :=
  branch_one_third_four_steps_iff d b p0 p1 p2 p3 x0 x1 x2 x3

example (d : Fin 20 → Fin 2)
    (p : Fin 80 → Port) (z : Fin 80 → Nat) :
    Link (liftEighty p) (liftEighty z)
      (liftEighty (secondProfile (fun _ => 1) d)) ↔
    ∃ e l : Fin 20 → Fin 2, p=oneThirdProfile d e l ∧ z=oneThirdColumn d :=
  branch_one_third_incoming_iff d p z

example (d e l : Fin 20 → Fin 2) :
    Link (liftEighty (oneThirdProfile d e l)) (liftEighty (oneThirdColumn d))
      (liftEighty (secondProfile (fun _ => 1) d)) ∧
    Link (liftEighty (secondProfile (fun _ => 1) d))
      (liftEighty (secondColumn (fun _ => 1))) (liftEighty branchOneInner) ∧
    Link (liftEighty branchOneInner) (liftEighty branchOneInnerColumn)
      (fun i => Rec0Rotation.CompactFixedRootCenter.rootPort i.val) ∧
    rebuild (liftEighty (oneThirdProfile d e l))
      (liftEighty (secondProfile (fun _ => 1) d)) = liftEighty (oneThirdColumn d) :=
  branch_one_third_construct d e l

example (d e l : Fin 20 → Fin 2)
    (p : Fin 80 → Port) (w : Fin 80 → Nat)
    (h : Link (liftEighty p) (liftEighty w) (liftEighty (oneThirdProfile d e l))) :
    ∀ j, d j=0 ∧ e j=1 ∧ l j=0 :=
  fourth_link_forces_zero_word d e l p w h

example (v : Fin 20 → Fin 2) :
    Link (liftEighty (fourthProfile v)) (liftEighty fourthColumn)
      (liftEighty (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) ∧
    rebuild (liftEighty (fourthProfile v))
      (liftEighty (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) =
        liftEighty fourthColumn :=
  fourth_link_construct v

#print axioms Rec0Rotation.CompactRootOneThirdLayer.branch_one_third_four_steps_iff
#print axioms Rec0Rotation.CompactRootOneThirdLayer.branch_one_third_incoming_iff
#print axioms Rec0Rotation.CompactRootOneThirdLayer.branch_one_third_construct
#print axioms Rec0Rotation.CompactRootOneThirdLayer.fourth_link_forces_zero_word
#print axioms Rec0Rotation.CompactRootOneThirdLayer.fourth_link_construct
