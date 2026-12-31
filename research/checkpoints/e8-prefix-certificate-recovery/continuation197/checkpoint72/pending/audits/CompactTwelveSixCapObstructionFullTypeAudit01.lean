import CompactTwelveSixCapObstruction
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactTwelveSixPredecessor
open Rec0Rotation.CompactTwelveSixCapObstruction
open Rec0Rotation
set_option autoImplicit false
set_option Elab.async false

example (n : Nat)
    (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hstart : P 0=stockProfile) (hpath : Path n P X) :
    liftEighty (P n)≠zeroDonorProfile :=
  no_finite_twelve_six_to_donor_path n P X hstart hpath

example (u : Fin 20) (n : Nat)
    (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hstart : P 0=stockProfile) (hpath : Path n P X) :
    liftEighty (P n)≠liftEighty (fun t : Time80 => donorPort u.val t.val) :=
  no_finite_twelve_six_to_cut_donor_path u n P X hstart hpath

#print axioms Rec0Rotation.CompactTwelveSixCapObstruction.no_finite_twelve_six_to_donor_path
#print axioms Rec0Rotation.CompactTwelveSixCapObstruction.no_finite_twelve_six_to_cut_donor_path
