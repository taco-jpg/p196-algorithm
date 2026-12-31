import CompactVariableRootCharacterization
open W20Spatial
open Rec0Rotation.CompactVariableRoot
set_option autoImplicit false

example (f : Block → Bit) (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty (rootFamily f)) ↔
      ∃ a b e : Block → Bit,
        (∀ j, Admissible (f j) (a j) (e j)) ∧
        p = outerProfile f a b e ∧ x = outerColumn f a b :=
  Rec0Rotation.CompactVariableRootCharacterization.variable_root_predecessor_eighty_iff f p x

#print axioms Rec0Rotation.CompactVariableRootCharacterization.variable_root_predecessor_eighty_iff
