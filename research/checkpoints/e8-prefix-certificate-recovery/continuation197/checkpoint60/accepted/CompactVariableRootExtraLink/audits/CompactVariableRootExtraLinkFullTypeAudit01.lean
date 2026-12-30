import CompactVariableRootExtraLink

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactVariableRoot
open Rec0Rotation.CompactVariableRootExtraLink
set_option autoImplicit false

example (f a b e : Block → Bit)
    (he : ∀ j, Admissible (f j) (a j) (e j))
    (p : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty y)
      (liftEighty (outerProfile f a b e))) :
    ((∀ j, f j=0) ∧ (∀ j, a j=0) ∧ ∀ j, e j=0) ∨
    ((∀ j, f j=1) ∧
      (((∀ j, a j=0) ∧ ∀ j, e j=1) ∨
       ((∀ j, a j=1) ∧ ∀ j, e j=0))) :=
  variable_root_extra_link_words f a b e he p y h

example (l d : Block → Bit) :
    Link (liftEighty (zeroExtraProfile l d)) (liftEighty zeroExtraColumn)
      (liftEighty (outerProfile (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0))) ∧
    Link (liftEighty (outerProfile (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0)))
      (liftEighty (outerColumn (fun _ => 0) (fun _ => 0) (fun _ => 0)))
      (liftEighty (rootFamily (fun _ => 0))) ∧
    rebuild (liftEighty (zeroExtraProfile l d))
      (liftEighty (outerProfile (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0))) = liftEighty zeroExtraColumn :=
  zero_root_two_links l d

#print axioms Rec0Rotation.CompactVariableRootExtraLink.variable_root_extra_link_words
#print axioms Rec0Rotation.CompactVariableRootExtraLink.zero_root_two_links
