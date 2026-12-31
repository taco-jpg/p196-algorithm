import CompactRootZeroThirdLayer
open W20Spatial
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootZeroLayer
open Rec0Rotation.CompactRootZeroSecondLayer
open Rec0Rotation.CompactRootZeroThirdLayer

example (e a b : Fin 20 → Fin 2)
    (hc : ZeroSecondCompatible e a b)
    (p : Fin 80 → Port) (x : Fin 80 → Nat)
    (h : Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroSecondProfile e a b))) :
    ∀ j, e j=0 ∧ a j=1 ∧ b j=0 :=
  zero_third_forces_zero_word e a b hc p x h

example (e a b : Fin 20 → Fin 2)
    (hc : ZeroSecondCompatible e a b)
    (p : Fin 80 → Port) (x : Fin 80 → Nat) :
    Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroSecondProfile e a b)) ↔
    (∀ j, e j=0 ∧ a j=1 ∧ b j=0) ∧
      ∃ h v : Fin 20 → Fin 2, p=zeroThirdProfile h v ∧ x=zeroThirdColumn h :=
  zero_third_incoming_iff e a b hc p x

example (h v : Fin 20 → Fin 2) :
    Link (liftEighty (zeroThirdProfile h v)) (liftEighty (zeroThirdColumn h))
      (liftEighty (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) ∧
    Link (liftEighty (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0)))
      (liftEighty (zeroSecondColumn (fun _ => 0) (fun _ => 0)))
      (liftEighty (zeroOuterProfile (fun _ => 0))) ∧
    Link (liftEighty (zeroOuterProfile (fun _ => 0))) (liftEighty zeroOuterColumn)
      (liftEighty branchZeroInner) ∧
    Link (liftEighty branchZeroInner) (liftEighty branchZeroInnerColumn)
      (fun i => rootPort i.val) ∧
    rebuild (liftEighty (zeroThirdProfile h v))
      (liftEighty (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) =
        liftEighty (zeroThirdColumn h) :=
  zero_third_four_links h v

example (v : Fin 20 → Fin 2) :
    zeroThirdProfile (fun _ => 1) v =
      Rec0Rotation.CompactRootOneThirdLayer.fourthProfile v :=
  zero_third_common_profile v

#print axioms Rec0Rotation.CompactRootZeroThirdLayer.zero_third_forces_zero_word
#print axioms Rec0Rotation.CompactRootZeroThirdLayer.zero_third_incoming_iff
#print axioms Rec0Rotation.CompactRootZeroThirdLayer.zero_third_four_links
#print axioms Rec0Rotation.CompactRootZeroThirdLayer.zero_third_common_profile
