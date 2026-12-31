import CompactRootZeroLayer
open W20Spatial
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootZeroLayer

example (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat) :
    (Step 0 p0 x0 x1 ⟨1,1,4⟩ ∧
      Step 1 p1 x1 x2 ⟨0,0,0⟩ ∧
      Step 2 p2 x2 x3 ⟨1,0,6⟩ ∧
      Step 3 p3 x3 13 ⟨0,0,0⟩) ↔
    ∃ e : Fin 2,
      x0=13 ∧ x1=8 ∧ x2=16 ∧ x3=6 ∧
      p0=⟨e.val,1,3+e.val⟩ ∧ p1=⟨0,0,0⟩ ∧
      p2=⟨0,1,0⟩ ∧ p3=⟨1,0,0⟩ :=
  branch_zero_four_steps_iff p0 p1 p2 p3 x0 x1 x2 x3

example (p : Fin 80 → Port) (x : Fin 80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty branchZeroInner) ↔
      ∃ e : Fin 20 → Fin 2, p=zeroOuterProfile e ∧ x=zeroOuterColumn :=
  branch_zero_incoming_iff p x

example (e : Fin 20 → Fin 2) :
    Link (liftEighty (zeroOuterProfile e)) (liftEighty zeroOuterColumn)
      (liftEighty branchZeroInner) ∧
    Link (liftEighty branchZeroInner) (liftEighty branchZeroInnerColumn)
      (fun i => rootPort i.val) ∧
    rebuild (liftEighty (zeroOuterProfile e)) (liftEighty branchZeroInner) =
      liftEighty zeroOuterColumn :=
  branch_zero_two_links e

#print axioms Rec0Rotation.CompactRootZeroLayer.branch_zero_four_steps_iff
#print axioms Rec0Rotation.CompactRootZeroLayer.branch_zero_incoming_iff
#print axioms Rec0Rotation.CompactRootZeroLayer.branch_zero_two_links
