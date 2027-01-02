import P196.Direct196Nongrowth.KFourIncomingElevenTwelveHistory
import P196.Direct196Nongrowth.KFourGrowingResidueControl

/-!
The previously published six-map obstruction is reused, not reexecuted.
Three original predecessor maps lift it algebraically:
  growing w16 -> flat v14 -> flat u10 -> old p2.
This file constructs no digit row, width fixture, search path, or orbit.

Both original center diagrams extend with the exact Terminal,
terminalCenter and terminalExtra equations. The even-K diagram has
an odd-width w with center16 and an extra v-pair14. The odd-K diagram
has an even-width w and successive centers14,10,2 at v,u,p.

The resulting obstruction concerns a potential conserved on EVERY
unrestricted nine-map cell. It neither proves reachability from the
retained [12,7/16,2/11] prefix nor refutes the full original16 claim.
The literal seed equation, actual clock, first-hit condition, and complete
guarded prefix are not supplied by this interior loop.
SOURCE_ONLY_UNCOMPILED. No new fixture, search, native or parent replay.
The inherited 6fa installed module/provider binding remains UNBOUND.
-/

namespace Direct196Nongrowth.KFourNineMapResidueLift

open Lychrel196 DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.KFourGrowingResidueControl

set_option autoImplicit false
set_option Elab.async false

/-- All nine original cells: the six retained cells are literally the
tail of this record. The first three modes are growing, flat, flat. -/
def NineMapCell (s t : Nat → State) (q : Nat → Nat) : Prop :=
  SixMapCell (fun r => s (r + 3)) (fun r => t (r + 3))
    (fun r => q (r + 3)) ∧
  (s 0).overflow = 1 ∧ (s 1).overflow = 0 ∧
  (s 2).overflow = 0 ∧
  (∀ r : Fin 3,
    Transition (s r.val) (q r.val) (t r.val) ∧
      emit (s r.val) (q r.val) (t r.val).high = q (r.val + 1))

def liftState (s : Nat → State) : Nat → State
  | 0 => ⟨1, 1, 1, 7, true⟩
  | 1 => ⟨0, 1, 1, -1, true⟩
  | 2 => ⟨0, 1, 1, -1, true⟩
  | Nat.succ (Nat.succ (Nat.succ r)) => s r

def liftLabel (q : Nat → Nat) : Nat → Nat
  | 0 => 16
  | 1 => 14
  | 2 => 10
  | Nat.succ (Nat.succ (Nat.succ r)) => q r

/-- A symbolic cell lift, not a path from an initial state. Every incoming
and outgoing ordinary/reflected carry is in the original Transition. -/
theorem prepend_three_original_cells
    (s t : Nat → State) (q : Nat → Nat)
    (cell : SixMapCell s t q) (atP : q 0 = 2) :
    NineMapCell (liftState s) (liftState t) (liftLabel q) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · change SixMapCell s t q
    exact cell
  · intro r
    have positions : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by
      have bound := r.isLt
      omega
    rcases positions with h0 | h1 | h2
    · simp [h0, liftState, liftLabel, Transition, nextState, emit]
    · simp [h1, liftState, liftLabel, Transition, nextState, emit]
    · simp [h2, liftState, liftLabel, Transition, nextState, emit, atP]

/-- The old six-map theorem is the sole supplier of its six old cells.
No finite checker or original theorem is rerun by this source record. -/
theorem original_loop_has_nine_map_lift :
    NineMapCell (liftState loopState) (liftState loopState)
      (liftLabel loopLabel) := by
  exact prepend_three_original_cells loopState loopState loopLabel
    original_six_map_loop (by rfl)

def liftedEvenCenters : Nat → Option Nat
  | 0 => some 16
  | 1 => none
  | 2 => none
  | Nat.succ (Nat.succ (Nat.succ r)) => evenCenters r

def liftedEvenExtras : Nat → Option Nat
  | 0 => some 14
  | 1 => none
  | 2 => none
  | Nat.succ (Nat.succ (Nat.succ r)) => evenExtras r

def liftedOddCenters : Nat → Option Nat
  | 0 => none
  | 1 => some 14
  | 2 => some 10
  | Nat.succ (Nat.succ (Nat.succ r)) => oddCenters r

def liftedOddExtras : Nat → Option Nat
  | 0 => none
  | 1 => none
  | 2 => none
  | Nat.succ (Nat.succ (Nat.succ r)) => oddExtras r

/-- The six old center equations remain whole. The three new equations
use the original Terminal, center output, and optional extra pair. -/
def NineCenterDiagram (centers extras : Nat → Option Nat) : Prop :=
  CenterDiagram (fun r => centers (r + 3))
    (fun r => extras (r + 3)) ∧
  (∀ r : Fin 3,
    Terminal (liftState loopState r.val) (centers r.val) ∧
    terminalCenter (liftState loopState r.val) (centers r.val) =
      centers (r.val + 1) ∧
    terminalExtra (liftState loopState r.val) (centers r.val) =
      extras r.val)

/-- These are genuine two-parity center equations, not merely parity of
the displayed coefficient. No symmetric full row is asserted here. -/
theorem both_original_centers_lift :
    NineCenterDiagram liftedEvenCenters liftedEvenExtras ∧
      NineCenterDiagram liftedOddCenters liftedOddExtras := by
  constructor
  · refine ⟨?_, ?_⟩
    · change CenterDiagram evenCenters evenExtras
      exact both_original_center_diagrams.1
    · intro r
      have positions : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by
        have bound := r.isLt
        omega
      rcases positions with h0 | h1 | h2
      · simp [h0, liftState, liftedEvenCenters, liftedEvenExtras,
          Terminal, terminalCenter, terminalExtra]
      · simp [h1, liftState, liftedEvenCenters, liftedEvenExtras,
          Terminal, terminalCenter, terminalExtra]
      · simp [h2, liftState, liftedEvenCenters, liftedEvenExtras,
          evenCenters, Terminal, terminalCenter, terminalExtra]
  · refine ⟨?_, ?_⟩
    · change CenterDiagram oddCenters oddExtras
      exact both_original_center_diagrams.2
    · intro r
      have positions : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by
        have bound := r.isLt
        omega
      rcases positions with h0 | h1 | h2
      · simp [h0, liftState, liftedOddCenters, liftedOddExtras,
          Terminal, terminalCenter, terminalExtra]
      · simp [h1, liftState, liftedOddCenters, liftedOddExtras,
          Terminal, terminalCenter, terminalExtra]
      · simp [h2, liftState, liftedOddCenters, liftedOddExtras,
          oddCenters, Terminal, terminalCenter, terminalExtra]

/-- The lifted control is interior and does not supply an actual initial
node or the selected head12 prefix. -/
theorem lift_is_not_original_initial :
    liftState loopState 0 ≠ initial 1 := by
  intro same
  have started := congrArg State.started same
  simp [liftState, initial] at started

/-- The mass remains that of the SAME p source, now at position3 in the
nine-map tuple. This candidate is deliberately unrestricted over cells. -/
def UnrestrictedNineMapMassPotential
    (potential : (Nat → State) → Nat) : Prop :=
  ∀ (s t : Nat → State) (q : Nat → Nat), NineMapCell s t q →
    (potential s + q 3) % 3 = potential t % 3

theorem no_unrestricted_nine_map_mass_potential
    (potential : (Nat → State) → Nat) :
    ¬ UnrestrictedNineMapMassPotential potential := by
  intro conserved
  have obstruction := conserved (liftState loopState) (liftState loopState)
    (liftLabel loopLabel) original_loop_has_nine_map_lift
  change (potential (liftState loopState) + 2) % 3 =
    potential (liftState loopState) % 3 at obstruction
  omega

/-- Exact unresolved original implication. It retains all original16
inputs and the complete supplied804440 record, including all four
second/third alternatives. This definition is not a proof or an axiom. -/
def OriginalIncomingElevenClosureNeeded : Prop :=
  ∀ (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (W : Nat) (e g : Nat → Nat)
    (hzero : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hcarry : carry (columnSum g W) W = 1)
    (hlater : ∀ u, t - 4 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0)
    (hentry : IncomingEntryProfiledRun t L 4 W d e g),
  ∀ (h p : Nat → Nat) (U K : Nat),
    LargeSecondHistoryAt t L W e g h U →
    LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L →
    LargeSecondThirdAt L W U d e g h →
    LargeSecondEarlierAt t U h p K →
    columnSum g W 1 = 11 →
    IncomingElevenTwelveHistoryAt t L W U K d e g h p →
    carry (columnSum p K) K = 1 → False

#print axioms NineMapCell
#print axioms liftState
#print axioms liftLabel
#print axioms prepend_three_original_cells
#print axioms original_loop_has_nine_map_lift
#print axioms liftedEvenCenters
#print axioms liftedEvenExtras
#print axioms liftedOddCenters
#print axioms liftedOddExtras
#print axioms NineCenterDiagram
#print axioms both_original_centers_lift
#print axioms lift_is_not_original_initial
#print axioms UnrestrictedNineMapMassPotential
#print axioms no_unrestricted_nine_map_mass_potential
#print axioms OriginalIncomingElevenClosureNeeded

end Direct196Nongrowth.KFourNineMapResidueLift
