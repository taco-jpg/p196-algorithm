import CompactRootZeroFiniteOutcome
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootZeroLayer
open Rec0Rotation.CompactRootZeroSecondLayer
open Rec0Rotation.CompactRootZeroThirdLayer
open Rec0Rotation.CompactRootZeroFourthLayer
open Rec0Rotation.CompactRootZeroFifthLayer
open Rec0Rotation.CompactRootZeroFiniteOutcome

example (v : Block → Bit)
    (p1 p2 p3 p4 : Time80 → Port)
    (x1 x2 x3 x4 : Time80 → Nat)
    (h1 : Link (liftEighty p1) (liftEighty x1)
      (liftEighty (zeroThirdProfile (fun _ => 0) v)))
    (h2 : Link (liftEighty p2) (liftEighty x2) (liftEighty p1))
    (h3 : Link (liftEighty p3) (liftEighty x3) (liftEighty p2))
    (h4 : Link (liftEighty p4) (liftEighty x4) (liftEighty p3)) :
    v=(fun _ => 1) ∧
    p1=zeroFourthProfile (fun _ => 1) (fun _ => 0) (fun _ => 1) ∧
    x1=zeroFourthColumn (fun _ => 1) ∧
    p2=secondProfile (fun _ => 0) (fun _ => 0) ∧
    x2=zeroMergeColumn ∧
    ∃ f : Block → Bit, p3=Rec0Rotation.CompactVariableRoot.rootFamily f ∧
      x3=Rec0Rotation.CompactRootZeroBranchReturn.returnColumn :=
  zero_h0_four_link_return v p1 p2 p3 p4 x1 x2 x3 x4 h1 h2 h3 h4

example
    (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hbase : P 0=branchZeroInner)
    (hpath : ∀ i, i<7 →
      Link (liftEighty (P (i+1))) (liftEighty (X i)) (liftEighty (P i))) :
    P 1=zeroOuterProfile (fun _ => 0) ∧ X 0=zeroOuterColumn ∧
    P 2=zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0) ∧
    X 1=zeroSecondColumn (fun _ => 0) (fun _ => 0) ∧
    ((∃ v : Block → Bit,
        P 3=Rec0Rotation.CompactRootOneThirdLayer.fourthProfile v ∧
        X 2=zeroThirdColumn (fun _ => 1)) ∨
     (∃ f : Block → Bit,
        P 3=zeroThirdProfile (fun _ => 0) (fun _ => 1) ∧
        X 2=zeroThirdColumn (fun _ => 0) ∧
        P 4=zeroFourthProfile (fun _ => 1) (fun _ => 0) (fun _ => 1) ∧
        X 3=zeroFourthColumn (fun _ => 1) ∧
        P 5=secondProfile (fun _ => 0) (fun _ => 0) ∧
        X 4=zeroMergeColumn ∧
        P 6=Rec0Rotation.CompactVariableRoot.rootFamily f ∧
        X 5=Rec0Rotation.CompactRootZeroBranchReturn.returnColumn)) :=
  zero_branch_seven_link_outcome P X hbase hpath

#print Rec0Rotation.CompactRootZeroFiniteOutcome.zero_h0_four_link_return
#print axioms Rec0Rotation.CompactRootZeroFiniteOutcome.zero_h0_four_link_return
#print Rec0Rotation.CompactRootZeroFiniteOutcome.zero_branch_seven_link_outcome
#print axioms Rec0Rotation.CompactRootZeroFiniteOutcome.zero_branch_seven_link_outcome
