import CompactRootZeroFourthLayer
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootZeroThirdLayer
open Rec0Rotation.CompactRootZeroFourthLayer

example (h v : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (hl : Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroThirdProfile h v))) :
    ∀ j, h j=h 0 :=
  zero_fourth_forces_constant_h h v p x hl

example (v : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroThirdProfile (fun _ => 0) v)) ↔
    ∃ l a : Block → Bit, p=zeroFourthProfile v l a ∧ x=zeroFourthColumn v :=
  zero_fourth_zero_incoming_iff v p x

example (v l a : Block → Bit) :
    Link (liftEighty (zeroFourthProfile v l a))
      (liftEighty (zeroFourthColumn v))
      (liftEighty (zeroThirdProfile (fun _ => 0) v)) ∧
    rebuild (liftEighty (zeroFourthProfile v l a))
      (liftEighty (zeroThirdProfile (fun _ => 0) v)) =
        liftEighty (zeroFourthColumn v) :=
  zero_fourth_zero_extension v l a

#print Rec0Rotation.CompactRootZeroFourthLayer.zero_fourth_forces_constant_h
#print axioms Rec0Rotation.CompactRootZeroFourthLayer.zero_fourth_forces_constant_h
#print Rec0Rotation.CompactRootZeroFourthLayer.zero_fourth_zero_incoming_iff
#print axioms Rec0Rotation.CompactRootZeroFourthLayer.zero_fourth_zero_incoming_iff
#print Rec0Rotation.CompactRootZeroFourthLayer.zero_fourth_zero_extension
#print axioms Rec0Rotation.CompactRootZeroFourthLayer.zero_fourth_zero_extension
