import CompactPeriodicHeadFootprint
import CompactExceptionalFlagWindows
import Lean.PrivateName

/-! Coupled exceptional windows at arbitrary absolute-time blocks.
The local window proofs and periodic transport are accepted providers.
Every premise and carry refers to the same original compactRun history. -/
namespace Rec0Rotation.CompactPeriodicExceptionalWindows
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

macro "periodicWindowBlockRow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.block_row))

macro "periodicWindowBlockFlag" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.block_flag))

private theorem window_block_width
    (C : List Nat) (hl : 4 ≤ C.length) (j t : Nat) (ht : t%4 = 0) :
    4 ≤ (compactRun 0 (compactRun 0 C (80*j)).1 t).1.length := by
  have hp : 0 < C.length := by omega
  have hn : ¬ ((80*j+t)%4 = 1 ∨ (80*j+t)%4 = 2) := by omega
  have hgeom := CompactDonorGeometry.compactRun_length_schedule 0 C hp (80*j+t)
  have hlen : (compactRun 0 C (80*j+t)).1.length = C.length := by
    simpa only [if_neg hn] using hgeom
  simpa only [periodicWindowBlockRow, hlen] using hl

theorem compact_zero_block_window_twenty_four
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
        ((compactRun 0 C (80*j+27)).1.length-1)) 0).2 = 1 := by
  have hflags := periodicWindowBlockFlag 0 j 29 C hf
  have hwidth := window_block_width C hl j 24 (by decide)
  have hlocal := CompactExceptionalFlagWindows.compact_zero_window_twenty_four
    (compactRun 0 C (80*j)).1 hwidth hflags
  simpa only [periodicWindowBlockRow] using hlocal

theorem compact_zero_block_window_forty_four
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
        ((compactRun 0 C (80*j+47)).1.length-1)) 1).2 = 0 := by
  have hflags := periodicWindowBlockFlag 0 j 49 C hf
  have hwidth := window_block_width C hl j 44 (by decide)
  have hlocal := CompactExceptionalFlagWindows.compact_zero_window_forty_four
    (compactRun 0 C (80*j)).1 hwidth hflags
  simpa only [periodicWindowBlockRow] using hlocal

#print axioms compact_zero_block_window_twenty_four
#print axioms compact_zero_block_window_forty_four
end Rec0Rotation.CompactPeriodicExceptionalWindows
