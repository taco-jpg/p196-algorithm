import CompactPeriodicExceptionalWindows

set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.all true

open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
open Rec0Rotation.CompactPeriodicExceptionalWindows

example
    (C : List Nat) (hl : 4 ≤ C.length) (j : Nat)
    (hf : (compactRun 0 C (80*j+29)).2 = true) :
    (([gv (compactRun 0 C (80*j+24)).1 0,gv (compactRun 0 C (80*j+25)).1 0,
        gv (compactRun 0 C (80*j+26)).1 0,gv (compactRun 0 C (80*j+27)).1 0,
        gv (compactRun 0 C (80*j+28)).1 0] = [14,6,12,9,9] ∧
        (gv (compactRun 0 C (80*j+24)).1 1 = 1 ∨ gv (compactRun 0 C (80*j+24)).1 1 = 10) ∧
        (norm 10 ((compactRun 0 C (80*j+25)).1.take
          ((compactRun 0 C (80*j+25)).1.length-1)) 0).2 = 0) ∨
      ([gv (compactRun 0 C (80*j+24)).1 0,gv (compactRun 0 C (80*j+25)).1 0,
        gv (compactRun 0 C (80*j+26)).1 0,gv (compactRun 0 C (80*j+27)).1 0,
        gv (compactRun 0 C (80*j+28)).1 0] = [14,8,17,14,9] ∧
        (gv (compactRun 0 C (80*j+24)).1 1 = 3 ∨ gv (compactRun 0 C (80*j+24)).1 1 = 12) ∧
        (norm 10 ((compactRun 0 C (80*j+25)).1.take
          ((compactRun 0 C (80*j+25)).1.length-1)) 0).2 = 1)) ∧
      (norm 10 ((compactRun 0 C (80*j+27)).1.take
        ((compactRun 0 C (80*j+27)).1.length-1)) 0).2 = 1 := compact_zero_block_window_twenty_four C hl j hf

example
    (C : List Nat) (hl : 4 ≤ C.length) (j : Nat)
    (hf : (compactRun 0 C (80*j+49)).2 = true) :
    (([gv (compactRun 0 C (80*j+44)).1 0,gv (compactRun 0 C (80*j+45)).1 0,
        gv (compactRun 0 C (80*j+46)).1 0,gv (compactRun 0 C (80*j+47)).1 0,
        gv (compactRun 0 C (80*j+48)).1 0] = [3,4,9,13,7] ∧
        (gv (compactRun 0 C (80*j+44)).1 1 = 1 ∨ gv (compactRun 0 C (80*j+44)).1 1 = 10)) ∨
      ([gv (compactRun 0 C (80*j+44)).1 0,gv (compactRun 0 C (80*j+45)).1 0,
        gv (compactRun 0 C (80*j+46)).1 0,gv (compactRun 0 C (80*j+47)).1 0,
        gv (compactRun 0 C (80*j+48)).1 0] = [3,9,9,13,7] ∧
        (gv (compactRun 0 C (80*j+44)).1 1 = 6 ∨ gv (compactRun 0 C (80*j+44)).1 1 = 15))) ∧
      (norm 10 ((compactRun 0 C (80*j+45)).1.take
        ((compactRun 0 C (80*j+45)).1.length-1)) 1).2 = 0 ∧
      (norm 10 ((compactRun 0 C (80*j+47)).1.take
        ((compactRun 0 C (80*j+47)).1.length-1)) 1).2 = 0 := compact_zero_block_window_forty_four C hl j hf

#print Rec0Rotation.CompactPeriodicExceptionalWindows.compact_zero_block_window_twenty_four
#print axioms Rec0Rotation.CompactPeriodicExceptionalWindows.compact_zero_block_window_twenty_four
#print Rec0Rotation.CompactPeriodicExceptionalWindows.compact_zero_block_window_forty_four
#print axioms Rec0Rotation.CompactPeriodicExceptionalWindows.compact_zero_block_window_forty_four
