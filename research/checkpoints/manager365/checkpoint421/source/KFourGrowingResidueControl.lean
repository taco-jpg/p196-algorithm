import P196.Direct196Nongrowth.KFourIncomingElevenGrowingThirdTwo
import P196.Direct196Overflow.MaskPopulation
import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-!
A bounded test of a proposed universal mass argument.
The fixed width29 control is not an actual196 row: its width and mass fail
original actual-orbit restrictions. This file creates no replacement row.

The original six-map transition relation itself admits a nonzero-weight
interior self-loop, with both original parity/center diagrams. Therefore
a mass potential depending only on these six states cannot be conserved
on EVERY unrestricted cell. Reachability from the SAME growing14/0/18
prefix is not supplied. No universal mass-zero or branch exclusion follows.
The exact original-caller mass-zero implication remains an unproved Prop.
SOURCE_ONLY_UNCOMPILED; no native or finite-search execution.
-/
namespace Direct196Nongrowth.KFourGrowingResidueControl

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenEarlierThird
open Direct196Nongrowth.KFourIncomingElevenGrowingThirdTwo

set_option autoImplicit false
set_option Elab.async false

/-- The original two growing maps and four flat maps at one aligned
interior position. Every reflected bit is in the original Transition. -/
def SixMapCell (s t : Nat → State) (q : Nat → Nat) : Prop :=
  (s 0).overflow = 1 ∧ (s 1).overflow = 0 ∧
  (s 2).overflow = 1 ∧ (s 3).overflow = 0 ∧
  (s 4).overflow = 0 ∧ (s 5).overflow = 0 ∧
  (∀ r : Fin 6,
    Transition (s r.val) (q r.val) (t r.val) ∧
      emit (s r.val) (q r.val) (t r.val).high = q (r.val + 1)) ∧
  q 6 ≤ 9

def loopState (r : Nat) : State :=
  match r with
  | 0 => ⟨1, 0, 0, 2, true⟩
  | 1 => ⟨0, 0, 0, -1, true⟩
  | 2 => ⟨1, 0, 0, 8, true⟩
  | 3 => ⟨0, 1, 1, -1, true⟩
  | 4 => ⟨0, 1, 1, -1, true⟩
  | _ => ⟨0, 1, 1, -1, true⟩

def loopLabel (r : Nat) : Nat :=
  [2, 4, 8, 16, 14, 10, 2].getD r 0

theorem original_six_map_loop :
    SixMapCell loopState loopState loopLabel := by decide

/-- This is an interior state, not the original growing initial state.
No initial/guarded-prefix path into it is asserted. -/
theorem loop_is_not_initial :
    loopState 0 ≠ initial 1 := by decide

def evenCenters (r : Nat) : Option Nat :=
  [none, some 4, some 8, none, none, none, none].getD r none

def evenExtras (r : Nat) : Option Nat :=
  [none, none, some 16, none, none, none].getD r none

def oddCenters (r : Nat) : Option Nat :=
  [some 2, none, none, some 16, some 14, some 10, some 2].getD r none

def oddExtras (r : Nat) : Option Nat :=
  [some 4, none, none, none, none, none].getD r none

/-- All six original Terminal and center-output equations, not merely
coefficient parity. Each extra pair is already an edge of the same loop. -/
def CenterDiagram (centers extras : Nat → Option Nat) : Prop :=
  (∀ r : Fin 6,
    Terminal (loopState r.val) (centers r.val) ∧
    terminalCenter (loopState r.val) (centers r.val) =
      centers (r.val + 1) ∧
    terminalExtra (loopState r.val) (centers r.val) = extras r.val) ∧
  (centers 6).getD 0 ≤ 9

theorem both_original_center_diagrams :
    CenterDiagram evenCenters evenExtras ∧
      CenterDiagram oddCenters oddExtras := by decide

/-- A deliberately limited candidate: accumulated source-pair mass
represented by a potential of the six original states alone. -/
def UnrestrictedMassPotential (potential : (Nat → State) → Nat) : Prop :=
  ∀ (s t : Nat → State) (q : Nat → Nat), SixMapCell s t q →
    (potential s + q 0) % 3 = potential t % 3

theorem no_unrestricted_state_mass_potential
    (potential : (Nat → State) → Nat) :
    ¬ UnrestrictedMassPotential potential := by
  intro invariant
  have obstruction := invariant loopState loopState loopLabel original_six_map_loop
  change (potential loopState + 2) % 3 = potential loopState % 3 at obstruction
  omega

/-- The genuine SAME p at t-6 has nonzero mass modulo3 by the existing
actual196 phase theorem. This does not create or select a new row. -/
theorem actual_previous_mass_nonzero
    (t U K : Nat) (h p : Nat → Nat)
    (previous : LargeSecondEarlierAt t U h p K) :
    digitSum (value p K) % 3 ≠ 0 := by
  rw [previous.canonical.2.2.2]
  have phase := P196.Direct196Overflow.Population.orbit_mass_phase (t - 6)
  unfold P196.Direct196Overflow.Population.phase at phase
  repeat' first | split at phase | omega

/-- Exact unproved universal objective, preserving the original16 inputs
and the SAME supplied actual h,p,U,K. Neither the fixed physical control
nor the local loop proves or disproves this original-orbit implication. -/
def GrowingElevenMassZeroNeeded : Prop :=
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
    (hentry : IncomingEntryProfiledRun t L 4 W d e g)
    (h p : Nat → Nat) (U K : Nat),
    LargeSecondHistoryAt t L W e g h U →
    LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L →
    LargeSecondThirdAt L W U d e g h →
    LargeSecondEarlierAt t U h p K →
    IncomingElevenGrowingThirdTwoAt t L W U K d e g h p →
    columnSum g W 1 = 11 →
    carry (columnSum p K) K = 1 →
    digitSum (value p K) % 3 = 0

#print axioms SixMapCell
#print axioms original_six_map_loop
#print axioms loop_is_not_initial
#print axioms both_original_center_diagrams
#print axioms no_unrestricted_state_mass_potential
#print axioms actual_previous_mass_nonzero
#print axioms GrowingElevenMassZeroNeeded

end Direct196Nongrowth.KFourGrowingResidueControl
