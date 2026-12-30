import CompactExceptionalFlagWindows
open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
set_option autoImplicit false

example
    (C : List Nat) (hl : 4 ≤ (compactRun 0 C 24).1.length)
    (hf : (compactRun 0 C 29).2 = true) :
    (([gv (compactRun 0 C 24).1 0,gv (compactRun 0 C 25).1 0,
        gv (compactRun 0 C 26).1 0,gv (compactRun 0 C 27).1 0,
        gv (compactRun 0 C 28).1 0] = [14,6,12,9,9] ∧
        (gv (compactRun 0 C 24).1 1 = 1 ∨ gv (compactRun 0 C 24).1 1 = 10) ∧
        (norm 10 ((compactRun 0 C 25).1.take
          ((compactRun 0 C 25).1.length-1)) 0).2 = 0) ∨
      ([gv (compactRun 0 C 24).1 0,gv (compactRun 0 C 25).1 0,
        gv (compactRun 0 C 26).1 0,gv (compactRun 0 C 27).1 0,
        gv (compactRun 0 C 28).1 0] = [14,8,17,14,9] ∧
        (gv (compactRun 0 C 24).1 1 = 3 ∨ gv (compactRun 0 C 24).1 1 = 12) ∧
        (norm 10 ((compactRun 0 C 25).1.take
          ((compactRun 0 C 25).1.length-1)) 0).2 = 1)) ∧
      (norm 10 ((compactRun 0 C 27).1.take
        ((compactRun 0 C 27).1.length-1)) 0).2 = 1 :=
  Rec0Rotation.CompactExceptionalFlagWindows.compact_zero_window_twenty_four C hl hf

example
    (C : List Nat) (hl : 4 ≤ (compactRun 0 C 44).1.length)
    (hf : (compactRun 0 C 49).2 = true) :
    (([gv (compactRun 0 C 44).1 0,gv (compactRun 0 C 45).1 0,
        gv (compactRun 0 C 46).1 0,gv (compactRun 0 C 47).1 0,
        gv (compactRun 0 C 48).1 0] = [3,4,9,13,7] ∧
        (gv (compactRun 0 C 44).1 1 = 1 ∨ gv (compactRun 0 C 44).1 1 = 10)) ∨
      ([gv (compactRun 0 C 44).1 0,gv (compactRun 0 C 45).1 0,
        gv (compactRun 0 C 46).1 0,gv (compactRun 0 C 47).1 0,
        gv (compactRun 0 C 48).1 0] = [3,9,9,13,7] ∧
        (gv (compactRun 0 C 44).1 1 = 6 ∨ gv (compactRun 0 C 44).1 1 = 15))) ∧
      (norm 10 ((compactRun 0 C 45).1.take
        ((compactRun 0 C 45).1.length-1)) 1).2 = 0 ∧
      (norm 10 ((compactRun 0 C 47).1.take
        ((compactRun 0 C 47).1.length-1)) 1).2 = 0 :=
  Rec0Rotation.CompactExceptionalFlagWindows.compact_zero_window_forty_four C hl hf

#print axioms Rec0Rotation.CompactExceptionalFlagWindows.compact_zero_window_twenty_four
#print axioms Rec0Rotation.CompactExceptionalFlagWindows.compact_zero_window_forty_four
