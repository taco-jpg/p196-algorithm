import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightExterior
import P196.Boundaries.Seam228.RootSuffixCarry.Root114Windows

/-! The existing seven-window four-tail restriction applied to the full
684-edge spatial-three RIGHT cap. The old finite certificates and their
generic actual-prefix composition are reused unchanged. Only the physical
spatial-three window adapter is new. All cuts, independently indexed rows,
and actual directional carries remain explicit.

This source is UNCOMPILED pending an authentic source-bound Lean gate.
It does not change any constructor, search domain, or saved frontier. -/
namespace PeriodicCapReturn.RightRoot114

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228SpatialThreeBulk PeriodicCapGluing
open N76RootSuffixCarry.Root114Windows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Exact imported helper names from the frozen RightExterior source.
-- Each expansion is an existing theorem constant, not a new certificate.
macro "spatialRoot114OpeningEvenWindow" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightExterior 0)
    "PeriodicCapReturn") "RightExterior") "opening_even_window"))

macro "spatialRoot114OpeningOddWindow" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightExterior 0)
    "PeriodicCapReturn") "RightExterior") "opening_odd_window"))

macro "spatialRoot114EvenWindowOfAccept" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightExterior 0)
    "PeriodicCapReturn") "RightExterior") "even_window_of_accept"))

macro "spatialRoot114OddWindowOfAccept" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightExterior 0)
    "PeriodicCapReturn") "RightExterior") "odd_window_of_accept"))

/-- The first seven edges are taken from the original full684 predicate.
The inlet and high-left digit at each phase belong to that actual phase.
Phases5 and6 share only the indicated physical right-frame shapes with
phases1 and0; neither cap rows nor their actual ports are identified. -/
private theorem opening_seven_windows (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t => tile t s) R) :
    OpeningWindows (fun t => word t s++R t)
      (fun t => lowIn t s) (fun t => highDigit t (s+2)) := by
  have hE : ∀ t, t<7 →
      Accept (rightFrameAt t s) (word t s++R t)
        (word (t+1) s++R (t+1)) := by
    intro t ht
    have hs := h t (by omega)
    have hm : (t+1)%684=t+1 := Nat.mod_eq_of_lt (by omega)
    change Accept (rightFrameAt t s) (word t s++R t)
      (word (t+1) s++R ((t+1)%684)) at hs
    simpa only [hm] using hs
  have hw5 := spatialRoot114OddWindowOfAccept (lowIn 5 s) 5
    (word 5 s++R 5) (word 6 s++R 6) (actual_bulk_facts 5 s).2.2.1
    (by simpa only [right_frame_formula] using hE 5 (by decide))
  have hw6 := spatialRoot114EvenWindowOfAccept
    (lowIn 6 s) (highDigit 6 (s+2)) 1 0 5
    (word 6 s++R 6) (word 7 s++R 7) (actual_bulk_facts 6 s).2.2.1
    (by simpa only [right_frame_formula] using hE 6 (by decide))
  exact {
    source_bounded := fun t ht => (hE t ht).1
    low_binary := fun t _ => (actual_bulk_facts t s).2.2.1
    window0 := by
      simpa using spatialRoot114OpeningEvenWindow 0 s
        (word 0 s++R 0) (word 1 s++R 1)
        (Or.inl rfl) (hE 0 (by decide))
    window1 := by
      simpa using spatialRoot114OpeningOddWindow 1 s
        (word 1 s++R 1) (word 2 s++R 2)
        (Or.inl rfl) (hE 1 (by decide))
    window2 := by
      simpa using spatialRoot114OpeningEvenWindow 2 s
        (word 2 s++R 2) (word 3 s++R 3)
        (Or.inr (Or.inl rfl)) (hE 2 (by decide))
    window3 := by
      simpa using spatialRoot114OpeningOddWindow 3 s
        (word 3 s++R 3) (word 4 s++R 4)
        (Or.inr rfl) (hE 3 (by decide))
    window4 := by
      simpa using spatialRoot114OpeningEvenWindow 4 s
        (word 4 s++R 4) (word 5 s++R 5)
        (Or.inr (Or.inr rfl)) (hE 4 (by decide))
    window5 := by simpa using hw5
    window6 := by simpa using hw6 }

/-- Arbitrary-prefix full-source restriction at every spatial cut.
The hypothesis is the complete true684 cap return, including683→0.
The seven-window consequence itself needs only its first seven edges.
No constant width or equality of rows228/456 apart is assumed. -/
theorem returning_right_full_root_options684 (s : Nat)
    (R : Nat → List Nat) (h : RightCaps 684 (fun t => tile t s) R)
    (P : List Nat) (d : Nat)
    (hroot : word 0 s++R 0=P++[d,1,1,4]) :
    d∈[0,4,5,13,14] :=
  seven_window_options (fun t => word t s++R t)
    (fun t => lowIn t s) (fun t => highDigit t (s+2))
    (opening_seven_windows s R h) P d hroot

/-- Free-cap version. The actual bulk is appended to the arbitrary prefix;
the original complete cap hypothesis and actual spatial cut are retained. -/
theorem returning_right_root_options684 (s : Nat)
    (R : Nat → List Nat) (h : RightCaps 684 (fun t => tile t s) R)
    (P : List Nat) (d : Nat) (hroot : R 0=P++[d,1,1,4]) :
    d∈[0,4,5,13,14] := by
  apply returning_right_full_root_options684 s R h (word 0 s++P) d
  rw [hroot,List.append_assoc]

#print axioms returning_right_full_root_options684
#print axioms returning_right_root_options684
end PeriodicCapReturn.RightRoot114
