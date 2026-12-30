import CompactFiveFlagBoundary

open Rec0Rotation Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false

example
    (C : List Nat) (hs : C.reverse = C) (hb : ∀ a ∈ C, a ≤ 18)
    (hl : 4 ≤ C.length) (hf : (compactRun 0 C 5).2 = true) :
    [gv C 0, gv (compactRun 0 C 1).1 0, gv (compactRun 0 C 2).1 0,
      gv (compactRun 0 C 3).1 0, gv (compactRun 0 C 4).1 0] = [17,11,3,9,0] ∧
      (gv C 1 = 3 ∨ gv C 1 = 12) ∧
      (norm 10 ((compactRun 0 C 1).1.take
        ((compactRun 0 C 1).1.length-1)) 1).2 = 0 ∧
      (norm 10 ((compactRun 0 C 3).1.take
        ((compactRun 0 C 3).1.length-1)) 1).2 = 1 :=
  Rec0Rotation.CompactFiveFlagBoundary.compact_zero_five_flags_force_boundary C hs hb hl hf

#print axioms Rec0Rotation.CompactFiveFlagBoundary.compact_zero_five_flags_force_boundary
