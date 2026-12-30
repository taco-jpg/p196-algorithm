import CompactPositiveRows

open Rec0Rotation Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false

example (u : Nat) (C : List Nat) (t : Nat) :
    Bounded (compactRun u C (t+1)).1 ∧
      ((compactRun u C (t+1)).1).reverse = (compactRun u C (t+1)).1 :=
  Rec0Rotation.CompactPositiveRows.compactRun_positive_rows u C t

#print axioms Rec0Rotation.CompactPositiveRows.compactRun_positive_rows
