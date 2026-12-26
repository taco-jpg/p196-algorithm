def MirroredSelectedPrefix
    (u : Nat → Nat) (L start selected : Nat) : Prop :=
  start≤selected ∧ selected<L ∧
  (MirroredThirdRow u L selected=10 ∨
    MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14) ∧
  (∀ j, start≤j → j<selected → MirroredThirdRow u L j=9)

