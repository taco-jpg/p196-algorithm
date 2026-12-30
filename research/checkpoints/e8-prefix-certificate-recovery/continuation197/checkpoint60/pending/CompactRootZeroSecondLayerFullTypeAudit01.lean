import CompactRootZeroSecondLayer
open W20Spatial
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootZeroLayer
open Rec0Rotation.CompactRootZeroSecondLayer

example (e E : Fin 2) (p0 p1 p2 p3 : Port)
    (x0 x1 x2 x3 : Nat) :
    (Step 0 p0 x0 x1 ⟨e.val,1,3+e.val⟩ ∧
      Step 1 p1 x1 x2 ⟨0,0,0⟩ ∧
      Step 2 p2 x2 x3 ⟨0,1,0⟩ ∧
      Step 3 p3 x3 (9*E.val) ⟨1,0,0⟩) ↔
    ∃ a b : Fin 2, e.val ≤ a.val ∧ b.val ≤ E.val ∧
      x0=9*e.val ∧ x1=4 ∧ x2=9 ∧ x3=10-E.val+5*b.val ∧
      p0=⟨a.val,e.val,a.val-e.val⟩ ∧ p1=⟨1,0,0⟩ ∧
      p2=⟨0,1,1-E.val+5*b.val⟩ ∧ p3=⟨E.val,1-E.val+b.val,0⟩ :=
  zero_second_four_steps_iff e E p0 p1 p2 p3 x0 x1 x2 x3

example (e : Fin 20 → Fin 2) (p : Fin 80 → Port)
    (x : Fin 80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty (zeroOuterProfile e)) ↔
      ∃ a b : Fin 20 → Fin 2, ZeroSecondCompatible e a b ∧
        p=zeroSecondProfile e a b ∧ x=zeroSecondColumn e b :=
  zero_second_incoming_iff e p x

example (e : Fin 20 → Fin 2) :
    Link (liftEighty (zeroSecondProfile e e (fun _ => 0)))
      (liftEighty (zeroSecondColumn e (fun _ => 0)))
      (liftEighty (zeroOuterProfile e)) :=
  zero_second_every_word e

example (e a b : Fin 20 → Fin 2)
    (hc : ZeroSecondCompatible e a b) :
    Link (liftEighty (zeroSecondProfile e a b)) (liftEighty (zeroSecondColumn e b))
      (liftEighty (zeroOuterProfile e)) ∧
    Link (liftEighty (zeroOuterProfile e)) (liftEighty zeroOuterColumn)
      (liftEighty branchZeroInner) ∧
    Link (liftEighty branchZeroInner) (liftEighty branchZeroInnerColumn)
      (fun i => rootPort i.val) ∧
    rebuild (liftEighty (zeroSecondProfile e a b)) (liftEighty (zeroOuterProfile e)) =
      liftEighty (zeroSecondColumn e b) :=
  zero_second_three_links e a b hc

#print axioms Rec0Rotation.CompactRootZeroSecondLayer.zero_second_four_steps_iff
#print axioms Rec0Rotation.CompactRootZeroSecondLayer.zero_second_incoming_iff
#print axioms Rec0Rotation.CompactRootZeroSecondLayer.zero_second_every_word
#print axioms Rec0Rotation.CompactRootZeroSecondLayer.zero_second_three_links
