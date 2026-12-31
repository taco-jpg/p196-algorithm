import CompactRootZeroFifthLayer
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootZeroFourthLayer
open Rec0Rotation.CompactRootZeroFifthLayer

example (v l a : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroFourthProfile v l a)) ↔
    (∀ j, v j=1 ∧ l j=0 ∧ a j=1) ∧
      ∃ b : Block → Bit,
        p=secondProfile (fun _ => 0) b ∧ x=zeroMergeColumn :=
  zero_fifth_incoming_iff v l a p x

example (b : Block → Bit) :
    Link (liftEighty (secondProfile (fun _ => 0) b))
      (liftEighty zeroMergeColumn)
      (liftEighty (zeroFourthProfile (fun _ => 1) (fun _ => 0) (fun _ => 1))) ∧
    rebuild (liftEighty (secondProfile (fun _ => 0) b))
      (liftEighty (zeroFourthProfile (fun _ => 1) (fun _ => 0) (fun _ => 1))) =
        liftEighty zeroMergeColumn :=
  zero_fifth_extension b

#print Rec0Rotation.CompactRootZeroFifthLayer.zero_fifth_incoming_iff
#print axioms Rec0Rotation.CompactRootZeroFifthLayer.zero_fifth_incoming_iff
#print Rec0Rotation.CompactRootZeroFifthLayer.zero_fifth_extension
#print axioms Rec0Rotation.CompactRootZeroFifthLayer.zero_fifth_extension
