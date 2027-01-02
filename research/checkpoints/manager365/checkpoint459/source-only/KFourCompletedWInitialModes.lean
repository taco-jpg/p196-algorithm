import P196.Direct196Nongrowth.KFourCompletedWTwoOddPairs

/-!
Further restrictions on the SAME actual completed-alias prefix.
All scalar facts below consume complete OriginalCell records. The three
projection helpers and the actual-map cell adapter are copied literally
from the private declarations of selected215c, with unchanged bodies.
No source9 alias is removed without its actual ordinary/reflected cuts.
SOURCE_ONLY_UNCOMPILED. No enumeration or native execution.
-/
namespace Direct196Nongrowth.KFourCompletedWInitialModes

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
open Direct196Nongrowth.KFourCompletedControlResidue
open Direct196Nongrowth.KFourCompletedGammaZeroTransfer
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourCompletedWJointResidues
open Direct196Nongrowth.KFourCompletedWOddSuffix
open Direct196Nongrowth.KFourCompletedWBoundaryDefect
open Direct196Nongrowth.KFourCompletedWTwoOddPairs
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

set_option autoImplicit false
set_option Elab.async false

private theorem path_overflow
    (n mode : Nat) (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial mode)
    (cells : ∀ i, i < n → OriginalCell (states i) (q i) (states (i + 1)) (out i)) :
    ∀ i, i ≤ n → (states i).overflow = mode := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [origin]
      rfl
  | succ i ih =>
      intro room
      have step := (cells i (by omega)).1.2.2.2.2
      have same : (states (i + 1)).overflow = (states i).overflow := by
        simpa only [nextState] using congrArg State.overflow step
      exact same.trans (ih (by omega))

private theorem flat_data
    (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) (flat : s.overflow = 0) :
    x ≤ 18 ∧ next.high ≤ 1 ∧
    (x + next.high) / 10 = s.high ∧
    next.low = (x + s.low) / 10 ∧
    y = (x + s.low) % 10 + (x + next.high) % 10 := by
  refine ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, ?_, ?_⟩
  · simpa only [nextState] using congrArg State.low cell.1.2.2.2.2
  · simpa only [emit, flat, if_true] using cell.2.symm

private theorem grow_data
    (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) (growing : s.overflow = 1) :
    x ≤ 18 ∧ next.high ≤ 1 ∧
    (x + next.high) / 10 = s.high ∧
    next.low = (x + s.low) / 10 ∧
    next.delay.toNat = (x + next.high) % 10 ∧
    y = (x + s.low) % 10 + s.delay.toNat := by
  refine ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, ?_, ?_, ?_⟩
  · simpa only [nextState] using congrArg State.low cell.1.2.2.2.2
  · have delayed := congrArg State.delay cell.1.2.2.2.2
    simpa [nextState, growing] using congrArg Int.toNat delayed
  · simpa [emit, growing] using cell.2.symm

private theorem same_incoming_nine_cells
    (n K R : Nat) (a b : Nat → Nat)
    (canonical : Canonical n a K)
    (incoming : SameIncomingDigits a b K R)
    (sourceRoom : 9 ≤ K) (targetRoom : 9 ≤ R) :
    ∀ i, i < 9 →
      OriginalCell (actualState K (columnSum a K) i) (columnSum a K i)
        (actualState K (columnSum a K) (i + 1)) (columnSum b R i) := by
  have admissible : Admissible K (columnSum a K) :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  intro i inside
  exact ⟨Direct196Overflow.AZeroFullColumns.actual_transition_full
      K (columnSum a K) admissible i (by omega),
    (Direct196Overflow.AZeroFullColumns.actual_emit_full
      K (columnSum a K) admissible i (by omega)).trans
        (incoming.columns i (by omega))⟩

/-- Output0 rejects only the genuine low1/reflected0 inlet.
The neutral source9 at low1/reflected1 is not excluded. -/
private theorem flat_zero_not_one_zero
    (s next : State) (x : Nat)
    (cell : OriginalCell s x next 0) (flat : s.overflow = 0)
    (low : s.low = 1) (high : s.high = 0) : False := by
  obtain ⟨bound, bit, reflected, ordinary, emitted⟩ :=
    flat_data s next x 0 cell flat
  omega

private theorem zero_sixth_forbids_two_prefixes
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (head : out 0 = 12) (fifth : out 4 = 8)
    (sixth : out 5 = 8) (seventh : out 6 = 0)
    (modes : (out 1 = 7 ∧ out 2 = 11 ∧ out 3 = 1) ∨
      (out 1 = 16 ∧ out 2 = 11 ∧ out 3 = 10)) : False := by
  have flow := path_overflow 9 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  obtain ⟨bound0, refBit1, reflected0, ordinary1, emitted0⟩ :=
    flat_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, emitted1⟩ :=
    flat_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3, emitted2⟩ :=
    flat_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4, emitted3⟩ :=
    flat_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  obtain ⟨bound4, refBit5, reflected4, ordinary5, emitted4⟩ :=
    flat_data (states 4) (states 5) (q 4) (out 4)
      (cells 4 (by decide)) (flow 4 (by decide))
  obtain ⟨bound5, refBit6, reflected5, ordinary6, emitted5⟩ :=
    flat_data (states 5) (states 6) (q 5) (out 5)
      (cells 5 (by decide)) (flow 5 (by decide))
  have cut1 : (states 1).low = 0 ∧ (states 1).high = 0 := by omega
  have cut4 : (states 4).low = 1 ∧ (states 4).high = 0 := by
    rcases modes with mode010 | mode111
    · have cut2 : (states 2).low = 0 ∧ (states 2).high = 1 := by omega
      have cut3 : (states 3).low = 1 ∧ (states 3).high = 1 := by omega
      omega
    · have cut2 : (states 2).low = 0 ∧ (states 2).high = 0 := by omega
      have cut3 : (states 3).low = 0 ∧ (states 3).high = 1 := by omega
      omega
  have cut5 : (states 5).low = 0 ∧ (states 5).high = 1 := by omega
  have cut6 : (states 6).low = 1 ∧ (states 6).high = 0 := by omega
  have zeroCell := cells 6 (by decide)
  rw [seventh] at zeroCell
  exact flat_zero_not_one_zero (states 6) (states 7) (q 6)
    zeroCell (flow 6 (by decide)) cut6.1 cut6.2

/-- Literal original prefix formulas, the SAME Z and the completed alias
supply this restriction. No inferred scalar word or new carry premise. -/
theorem actual_completed_zero_port_modes
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w) :
    ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
    ActualWFlatIncomingAt t J z w ∧
    ¬ (bits.sigma.val = 0 ∧ bits.tau.val = 1 ∧ bits.xi.val = 0) ∧
    ¬ (bits.sigma.val = 1 ∧ bits.tau.val = 1 ∧ bits.xi.val = 1) := by
  have width : 47 ≤ J := given.original.late_width
  have tail := completed_alias_w_tail (J / 2) parity
    (controlAt J (witnessWords L W U K J d e g h p u v w))
    (labelsAt (witnessWords L W U K J d e g h p u v w))
    (flagsAt (witnessWords L W U K J d e g h p u v w)) given.alias
  have w5 : columnSum w J 5 = 8 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.1
  have w6 : columnSum w J 6 = 0 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.2.1
  have admissible : Admissible J (columnSum z J) :=
    NormalizationBridge.canonical_admissible _ _ _ incoming.canonical
  have origin := actual_initial J (columnSum z J) admissible
  rw [incoming.ending] at origin
  have cells : ∀ a, a < 9 →
      OriginalCell (actualState J (columnSum z J) a) (columnSum z J a)
        (actualState J (columnSum z J) (a + 1)) (columnSum w J a) := by
    intro a room
    exact actual_flat_incoming_cell t J z w incoming a (by omega)
  have second := given.second
  have third := given.third
  have fourth := given.fourth
  refine ⟨given, incoming, ?_, ?_⟩
  · intro mode
    exact zero_sixth_forbids_two_prefixes
      (actualState J (columnSum z J)) (columnSum z J) (columnSum w J)
      origin cells given.head given.fifth w5 w6
      (Or.inl ⟨by omega, by omega, by omega⟩)
  · intro mode
    exact zero_sixth_forbids_two_prefixes
      (actualState J (columnSum z J)) (columnSum z J) (columnSum w J)
      origin cells given.head given.fifth w5 w6
      (Or.inr ⟨by omega, by omega, by omega⟩)

def SixEightLowWord (q : Nat → Nat) : Prop :=
  q 0 = 6 ∧ q 1 = 8 ∧ q 2 = 1 ∧ q 3 = 0 ∧ q 4 = 14 ∧
  q 5 = 3 ∧ q 6 = 10 ∧ q 7 = 6 ∧ (q 8 = 9 ∨ q 8 = 14)

def ThreeFourLowWord (q : Nat → Nat) : Prop :=
  q 0 = 3 ∧ q 1 = 4 ∧ q 2 = 0 ∧ q 3 = 10 ∧ q 4 = 6 ∧
  q 5 = 11 ∧ q 6 = 14 ∧ q 7 = 12 ∧ (q 8 = 14 ∨ q 8 = 16)

def SixEightHighWord (q : Nat → Nat) : Prop :=
  q 0 = 6 ∧ q 1 = 8 ∧ q 2 = 5 ∧ q 3 = 10 ∧ q 4 = 13 ∧
  q 5 = 13 ∧ q 6 = 9 ∧ q 7 = 16 ∧ q 8 = 14

def ThreeFourHighWord (q : Nat → Nat) : Prop :=
  q 0 = 3 ∧ q 1 = 4 ∧ q 2 = 2 ∧ q 3 = 15

private theorem flat_three_four_head
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (head : out 0 = 3) (second : out 1 = 4) :
    q 0 = 1 ∧ q 1 = 12 := by
  have flow := path_overflow 9 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  obtain ⟨bound0, refBit1, reflected0, ordinary1, emitted0⟩ :=
    flat_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, emitted1⟩ :=
    flat_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  have first : q 0 = 1 ∧ (states 1).low = 0 ∧ (states 1).high = 1 := by omega
  exact ⟨first.1, by omega⟩

private theorem flat_six_eight_low_preimage
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : SixEightLowWord out) : ThreeFourLowWord q := by
  have flow := path_overflow 9 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8⟩
  obtain ⟨bound0, refBit1, reflected0, ordinary1, emitted0⟩ :=
    flat_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, emitted1⟩ :=
    flat_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3, emitted2⟩ :=
    flat_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4, emitted3⟩ :=
    flat_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  obtain ⟨bound4, refBit5, reflected4, ordinary5, emitted4⟩ :=
    flat_data (states 4) (states 5) (q 4) (out 4)
      (cells 4 (by decide)) (flow 4 (by decide))
  obtain ⟨bound5, refBit6, reflected5, ordinary6, emitted5⟩ :=
    flat_data (states 5) (states 6) (q 5) (out 5)
      (cells 5 (by decide)) (flow 5 (by decide))
  obtain ⟨bound6, refBit7, reflected6, ordinary7, emitted6⟩ :=
    flat_data (states 6) (states 7) (q 6) (out 6)
      (cells 6 (by decide)) (flow 6 (by decide))
  obtain ⟨bound7, refBit8, reflected7, ordinary8, emitted7⟩ :=
    flat_data (states 7) (states 8) (q 7) (out 7)
      (cells 7 (by decide)) (flow 7 (by decide))
  obtain ⟨bound8, refBit9, reflected8, ordinary9, emitted8⟩ :=
    flat_data (states 8) (states 9) (q 8) (out 8)
      (cells 8 (by decide)) (flow 8 (by decide))
  have at0 : q 0 = 3 ∧ (states 1).low = 0 ∧ (states 1).high = 0 := by omega
  have at1 : q 1 = 4 ∧ (states 2).low = 0 ∧ (states 2).high = 0 := by omega
  have at2 : q 2 = 0 ∧ (states 3).low = 0 ∧ (states 3).high = 1 := by omega
  have at3 : q 3 = 10 ∧ (states 4).low = 1 ∧ (states 4).high = 0 := by omega
  have at4 : q 4 = 6 ∧ (states 5).low = 0 ∧ (states 5).high = 1 := by omega
  have at5 : q 5 = 11 ∧ (states 6).low = 1 ∧ (states 6).high = 1 := by omega
  have at6 : q 6 = 14 ∧ (states 7).low = 1 ∧ (states 7).high = 1 := by omega
  have at7 : q 7 = 12 ∧ (states 8).low = 1 ∧ (states 8).high = 1 := by omega
  have at8 :
      (q 8 = 14 ∧ (states 9).low = 1 ∧ (states 9).high = 0) ∨
      (q 8 = 16 ∧ (states 9).low = 1 ∧ (states 9).high = 1) := by
    rcases z8 with nine | fourteen <;> omega
  refine ⟨at0.1, at1.1, at2.1, at3.1, at4.1, at5.1, at6.1, at7.1, ?_⟩
  rcases at8 with lowAlias | highAlias
  · exact Or.inl lowAlias.1
  · exact Or.inr highAlias.1

private theorem growing_six_eight_low_impossible
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 1)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : SixEightLowWord out) : False := by
  have flow := path_overflow 9 1 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 1 := by rw [origin]; rfl
  have firstDelay : (states 0).delay.toNat = 1 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8⟩
  obtain ⟨bound0, refBit1, reflected0, ordinary1 , delay1, emitted0⟩ :=
    grow_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2 , delay2, emitted1⟩ :=
    grow_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3 , delay3, emitted2⟩ :=
    grow_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4 , delay4, emitted3⟩ :=
    grow_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  have first : q 0 = 15 ∧ (states 1).low = 1 := by omega
  have next :
      (states 1).high = 1 ∧ q 1 = 11 ∧ (states 2).low = 1 ∧
      (states 2).high = 0 ∧ q 2 = 9 ∧ (states 3).low = 1 ∧
      (states 3).high = 0 := by omega
  have actualDelay : (states 3).delay.toNat = 9 := by omega
  omega

/-- Both neutral-source9 and source18 alternatives remain through index6.
The resulting delay at8 is at most4, whereas the actual target is14 or16. -/
private theorem growing_three_four_low_impossible
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 1)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : ThreeFourLowWord out) : False := by
  have flow := path_overflow 9 1 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 1 := by rw [origin]; rfl
  have firstDelay : (states 0).delay.toNat = 1 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8⟩
  obtain ⟨bound0, refBit1, reflected0, ordinary1 , delay1, emitted0⟩ :=
    grow_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2 , delay2, emitted1⟩ :=
    grow_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3 , delay3, emitted2⟩ :=
    grow_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4 , delay4, emitted3⟩ :=
    grow_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  obtain ⟨bound4, refBit5, reflected4, ordinary5 , delay5, emitted4⟩ :=
    grow_data (states 4) (states 5) (q 4) (out 4)
      (cells 4 (by decide)) (flow 4 (by decide))
  obtain ⟨bound5, refBit6, reflected5, ordinary6 , delay6, emitted5⟩ :=
    grow_data (states 5) (states 6) (q 5) (out 5)
      (cells 5 (by decide)) (flow 5 (by decide))
  obtain ⟨bound6, refBit7, reflected6, ordinary7 , delay7, emitted6⟩ :=
    grow_data (states 6) (states 7) (q 6) (out 6)
      (cells 6 (by decide)) (flow 6 (by decide))
  obtain ⟨bound7, refBit8, reflected7, ordinary8 , delay8, emitted7⟩ :=
    grow_data (states 7) (states 8) (q 7) (out 7)
      (cells 7 (by decide)) (flow 7 (by decide))
  obtain ⟨bound8, refBit9, reflected8, ordinary9 , delay9, emitted8⟩ :=
    grow_data (states 8) (states 9) (q 8) (out 8)
      (cells 8 (by decide)) (flow 8 (by decide))
  have firstThree :
      q 0 = 12 ∧ (states 1).low = 1 ∧ (states 1).high = 1 ∧
      q 1 = 10 ∧ (states 2).low = 1 ∧ (states 2).high = 0 ∧
      q 2 = 9 ∧ (states 3).low = 1 ∧ (states 3).high = 0 := by omega
  have fourth : q 3 = 0 ∧ (states 4).low = 0 := by omega
  have fifth :
      (q 4 = 6 ∧ (states 5).low = 0) ∨
      (q 4 = 15 ∧ (states 5).low = 1) := by omega
  have sixth :
      (q 5 = 5 ∧ (states 6).low = 0) ∨
      (q 5 = 14 ∧ (states 6).low = 1) := by
    rcases fifth with lowAlias | highAlias <;> omega
  have seventh :
      (q 6 = 9 ∧ (states 7).low = 0 ∧ (states 7).high = 0) ∨
      (q 6 = 18 ∧ (states 7).low = 1) := by
    rcases sixth with lowAlias | highAlias <;> omega
  have eighth : q 7 = 3 ∨ q 7 = 12 := by
    rcases seventh with neutralNine | eighteen <;> omega
  have actualDelay : (states 8).delay.toNat ≤ 4 := by
    rcases eighth with three | twelve <;> omega
  rcases z8 with fourteen | sixteen <;> omega

private theorem flat_six_eight_high_preimage
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : SixEightHighWord out) : ThreeFourHighWord q := by
  have flow := path_overflow 9 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8⟩
  obtain ⟨bound0, refBit1, reflected0, ordinary1, emitted0⟩ :=
    flat_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, emitted1⟩ :=
    flat_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3, emitted2⟩ :=
    flat_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4, emitted3⟩ :=
    flat_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  have at0 : q 0 = 3 ∧ (states 1).low = 0 ∧ (states 1).high = 0 := by omega
  have at1 : q 1 = 4 ∧ (states 2).low = 0 ∧ (states 2).high = 0 := by omega
  have at2 : q 2 = 2 ∧ (states 3).low = 0 ∧ (states 3).high = 1 := by omega
  have at3 : q 3 = 15 ∧ (states 4).low = 1 ∧ (states 4).high = 0 := by omega
  exact ⟨at0.1, at1.1, at2.1, at3.1⟩

private theorem growing_six_eight_high_impossible
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 1)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : SixEightHighWord out) : False := by
  have flow := path_overflow 9 1 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 1 := by rw [origin]; rfl
  have firstDelay : (states 0).delay.toNat = 1 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8⟩
  obtain ⟨bound0, refBit1, reflected0, ordinary1 , delay1, emitted0⟩ :=
    grow_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2 , delay2, emitted1⟩ :=
    grow_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3 , delay3, emitted2⟩ :=
    grow_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4 , delay4, emitted3⟩ :=
    grow_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  obtain ⟨bound4, refBit5, reflected4, ordinary5 , delay5, emitted4⟩ :=
    grow_data (states 4) (states 5) (q 4) (out 4)
      (cells 4 (by decide)) (flow 4 (by decide))
  obtain ⟨bound5, refBit6, reflected5, ordinary6 , delay6, emitted5⟩ :=
    grow_data (states 5) (states 6) (q 5) (out 5)
      (cells 5 (by decide)) (flow 5 (by decide))
  obtain ⟨bound6, refBit7, reflected6, ordinary7 , delay7, emitted6⟩ :=
    grow_data (states 6) (states 7) (q 6) (out 6)
      (cells 6 (by decide)) (flow 6 (by decide))
  obtain ⟨bound7, refBit8, reflected7, ordinary8 , delay8, emitted7⟩ :=
    grow_data (states 7) (states 8) (q 7) (out 7)
      (cells 7 (by decide)) (flow 7 (by decide))
  have first : q 0 = 15 ∧ (states 1).low = 1 := by omega
  have second :
      (q 1 = 2 ∧ (states 2).low = 0) ∨
      (q 1 = 11 ∧ (states 2).low = 1) := by omega
  have third :
      (q 2 = 3 ∧ (states 3).low = 0) ∨
      (q 2 = 12 ∧ (states 3).low = 1) := by
    rcases second with lowAlias | highAlias <;> omega
  have fourth :
      (q 3 = 7 ∧ (states 4).low = 0) ∨
      (q 3 = 16 ∧ (states 4).low = 1) := by
    rcases third with lowAlias | highAlias <;> omega
  have fifth :
      (q 4 = 6 ∧ (states 5).low = 0) ∨
      (q 4 = 15 ∧ (states 5).low = 1) := by
    rcases fourth with lowAlias | highAlias <;> omega
  have sixth :
      (q 5 = 7 ∧ (states 6).low = 0) ∨
      (q 5 = 16 ∧ (states 6).low = 1) := by
    rcases fifth with lowAlias | highAlias <;> omega
  have seventh : q 6 = 2 ∨ q 6 = 11 := by
    rcases sixth with lowAlias | highAlias <;> omega
  have actualDelay : (states 7).delay.toNat ≤ 3 := by
    rcases seventh with two | eleven <;> omega
  omega

private theorem growing_three_four_high_impossible
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 1)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : ThreeFourHighWord out) : False := by
  have flow := path_overflow 9 1 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 1 := by rw [origin]; rfl
  have firstDelay : (states 0).delay.toNat = 1 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3⟩
  obtain ⟨bound0, refBit1, reflected0, ordinary1 , delay1, emitted0⟩ :=
    grow_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2 , delay2, emitted1⟩ :=
    grow_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3 , delay3, emitted2⟩ :=
    grow_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4 , delay4, emitted3⟩ :=
    grow_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  have first : q 0 = 12 ∧ (states 1).low = 1 := by omega
  have second :
      (q 1 = 1 ∧ (states 2).low = 0) ∨
      (q 1 = 10 ∧ (states 2).low = 1) := by omega
  have third : q 2 = 1 ∨ q 2 = 10 := by
    rcases second with lowAlias | highAlias <;> omega
  have actualDelay : (states 3).delay.toNat ≤ 2 := by
    rcases third with one | ten <;> omega
  omega

/-- SAME actual predecessor construction at b-1 and b-2.
The construction follows the selected215c supplier literally; only the
new target words and their exact scalar consumers differ. -/
theorem actual_six_eight_low_impossible
    (b J : Nat) (z : Nat → Nat)
    (age : 2 ≤ b)
    (canonical : Canonical (orbit 196 b) z J)
    (lateWidth : 47 ≤ J)
    (word : SixEightLowWord (columnSum z J)) : False := by
  obtain ⟨y, R, previous⟩ :=
    canonical_exists (orbit 196 (b - 1))
      (orbit_positive 196 (by decide) (b - 1))
  have timeY : b - 1 + 1 = b := by omega
  have edgeY : step (orbit 196 (b - 1)) = orbit 196 b := by
    calc
      step (orbit 196 (b - 1)) = orbit 196 (b - 1 + 1) := rfl
      _ = orbit 196 b := congrArg (orbit 196) timeY
  have incomingY := canonical_step_digits
    (orbit 196 (b - 1)) (orbit 196 b) R J y z previous canonical edgeY
  have widthY : J = R ∨ J = R + 1 := by
    rcases incomingY.digits with flat | growing
    · exact Or.inl flat.2.1
    · exact Or.inr growing.2.1
  have sourceRoomY : 46 ≤ R := by omega
  have cellsY := same_incoming_nine_cells (orbit 196 (b - 1)) R J
    y z previous incomingY (by omega) (by omega)
  have admissibleY : Admissible R (columnSum y R) :=
    NormalizationBridge.canonical_admissible _ _ _ previous
  have originY := actual_initial R (columnSum y R) admissibleY
  rcases incomingY.digits with flatY | growingY
  · have originFlat : actualState R (columnSum y R) 0 = initial 0 := by
      simpa only [flatY.1] using originY
    have sourceWord := flat_six_eight_low_preimage
      (actualState R (columnSum y R)) (columnSum y R) (columnSum z J)
      originFlat cellsY word
    obtain ⟨x, S, older⟩ :=
      canonical_exists (orbit 196 (b - 2))
        (orbit_positive 196 (by decide) (b - 2))
    have timeX : b - 2 + 1 = b - 1 := by omega
    have edgeX : step (orbit 196 (b - 2)) = orbit 196 (b - 1) := by
      calc
        step (orbit 196 (b - 2)) = orbit 196 (b - 2 + 1) := rfl
        _ = orbit 196 (b - 1) := congrArg (orbit 196) timeX
    have incomingX := canonical_step_digits
      (orbit 196 (b - 2)) (orbit 196 (b - 1)) S R x y older previous edgeX
    have widthX : R = S ∨ R = S + 1 := by
      rcases incomingX.digits with flat | growing
      · exact Or.inl flat.2.1
      · exact Or.inr growing.2.1
    have sourceRoomX : 45 ≤ S := by omega
    have cellsX := same_incoming_nine_cells (orbit 196 (b - 2)) S R
      x y older incomingX (by omega) (by omega)
    have admissibleX : Admissible S (columnSum x S) :=
      NormalizationBridge.canonical_admissible _ _ _ older
    have originX := actual_initial S (columnSum x S) admissibleX
    rcases incomingX.digits with flatX | growingX
    · have originFlatX : actualState S (columnSum x S) 0 = initial 0 := by
        simpa only [flatX.1] using originX
      have oneTwelve := flat_three_four_head
        (actualState S (columnSum x S)) (columnSum x S) (columnSum y R)
        originFlatX cellsX sourceWord.1 sourceWord.2.1
      have actualBound := actual196_outer_one_tail (b - 2) x S older oneTwelve.1
      have secondBound := actualBound.1
      omega
    · have originGrowingX : actualState S (columnSum x S) 0 = initial 1 := by
        simpa only [growingX.1] using originX
      exact growing_three_four_low_impossible
        (actualState S (columnSum x S)) (columnSum x S) (columnSum y R)
        originGrowingX cellsX sourceWord
  · have originGrowing : actualState R (columnSum y R) 0 = initial 1 := by
      simpa only [growingY.1] using originY
    exact growing_six_eight_low_impossible
      (actualState R (columnSum y R)) (columnSum y R) (columnSum z J)
      originGrowing cellsY word

theorem actual_six_eight_high_impossible
    (b J : Nat) (z : Nat → Nat)
    (age : 2 ≤ b)
    (canonical : Canonical (orbit 196 b) z J)
    (lateWidth : 47 ≤ J)
    (word : SixEightHighWord (columnSum z J)) : False := by
  obtain ⟨y, R, previous⟩ :=
    canonical_exists (orbit 196 (b - 1))
      (orbit_positive 196 (by decide) (b - 1))
  have timeY : b - 1 + 1 = b := by omega
  have edgeY : step (orbit 196 (b - 1)) = orbit 196 b := by
    calc
      step (orbit 196 (b - 1)) = orbit 196 (b - 1 + 1) := rfl
      _ = orbit 196 b := congrArg (orbit 196) timeY
  have incomingY := canonical_step_digits
    (orbit 196 (b - 1)) (orbit 196 b) R J y z previous canonical edgeY
  have widthY : J = R ∨ J = R + 1 := by
    rcases incomingY.digits with flat | growing
    · exact Or.inl flat.2.1
    · exact Or.inr growing.2.1
  have sourceRoomY : 46 ≤ R := by omega
  have cellsY := same_incoming_nine_cells (orbit 196 (b - 1)) R J
    y z previous incomingY (by omega) (by omega)
  have admissibleY : Admissible R (columnSum y R) :=
    NormalizationBridge.canonical_admissible _ _ _ previous
  have originY := actual_initial R (columnSum y R) admissibleY
  rcases incomingY.digits with flatY | growingY
  · have originFlat : actualState R (columnSum y R) 0 = initial 0 := by
      simpa only [flatY.1] using originY
    have sourceWord := flat_six_eight_high_preimage
      (actualState R (columnSum y R)) (columnSum y R) (columnSum z J)
      originFlat cellsY word
    obtain ⟨x, S, older⟩ :=
      canonical_exists (orbit 196 (b - 2))
        (orbit_positive 196 (by decide) (b - 2))
    have timeX : b - 2 + 1 = b - 1 := by omega
    have edgeX : step (orbit 196 (b - 2)) = orbit 196 (b - 1) := by
      calc
        step (orbit 196 (b - 2)) = orbit 196 (b - 2 + 1) := rfl
        _ = orbit 196 (b - 1) := congrArg (orbit 196) timeX
    have incomingX := canonical_step_digits
      (orbit 196 (b - 2)) (orbit 196 (b - 1)) S R x y older previous edgeX
    have widthX : R = S ∨ R = S + 1 := by
      rcases incomingX.digits with flat | growing
      · exact Or.inl flat.2.1
      · exact Or.inr growing.2.1
    have sourceRoomX : 45 ≤ S := by omega
    have cellsX := same_incoming_nine_cells (orbit 196 (b - 2)) S R
      x y older incomingX (by omega) (by omega)
    have admissibleX : Admissible S (columnSum x S) :=
      NormalizationBridge.canonical_admissible _ _ _ older
    have originX := actual_initial S (columnSum x S) admissibleX
    rcases incomingX.digits with flatX | growingX
    · have originFlatX : actualState S (columnSum x S) 0 = initial 0 := by
        simpa only [flatX.1] using originX
      have oneTwelve := flat_three_four_head
        (actualState S (columnSum x S)) (columnSum x S) (columnSum y R)
        originFlatX cellsX sourceWord.1 sourceWord.2.1
      have actualBound := actual196_outer_one_tail (b - 2) x S older oneTwelve.1
      have secondBound := actualBound.1
      omega
    · have originGrowingX : actualState S (columnSum x S) 0 = initial 1 := by
        simpa only [growingX.1] using originX
      exact growing_three_four_high_impossible
        (actualState S (columnSum x S)) (columnSum x S) (columnSum y R)
        originGrowingX cellsX sourceWord
  · have originGrowing : actualState R (columnSum y R) 0 = initial 1 := by
      simpa only [growingY.1] using originY
    exact growing_six_eight_high_impossible
      (actualState R (columnSum y R)) (columnSum y R) (columnSum z J)
      originGrowing cellsY word

private theorem flat_sigma_one_xi_zero_words
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (head : out 0 = 12) (second : out 1 = 16)
    (third : out 2 = 2 ∨ out 2 = 11) (fourth : out 3 = 1)
    (fifth : out 4 = 8) (sixth : out 5 = 8)
    (seventh : out 6 = 0) (eighth : out 7 = 14) (ninth : out 8 = 9) :
    SixEightLowWord q ∨ SixEightHighWord q := by
  have flow := path_overflow 9 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  obtain ⟨bound0, refBit1, reflected0, ordinary1, emitted0⟩ :=
    flat_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, emitted1⟩ :=
    flat_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3, emitted2⟩ :=
    flat_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4, emitted3⟩ :=
    flat_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  obtain ⟨bound4, refBit5, reflected4, ordinary5, emitted4⟩ :=
    flat_data (states 4) (states 5) (q 4) (out 4)
      (cells 4 (by decide)) (flow 4 (by decide))
  obtain ⟨bound5, refBit6, reflected5, ordinary6, emitted5⟩ :=
    flat_data (states 5) (states 6) (q 5) (out 5)
      (cells 5 (by decide)) (flow 5 (by decide))
  obtain ⟨bound6, refBit7, reflected6, ordinary7, emitted6⟩ :=
    flat_data (states 6) (states 7) (q 6) (out 6)
      (cells 6 (by decide)) (flow 6 (by decide))
  obtain ⟨bound7, refBit8, reflected7, ordinary8, emitted7⟩ :=
    flat_data (states 7) (states 8) (q 7) (out 7)
      (cells 7 (by decide)) (flow 7 (by decide))
  obtain ⟨bound8, refBit9, reflected8, ordinary9, emitted8⟩ :=
    flat_data (states 8) (states 9) (q 8) (out 8)
      (cells 8 (by decide)) (flow 8 (by decide))
  have at0 : q 0 = 6 ∧ (states 1).low = 0 ∧ (states 1).high = 0 := by omega
  have at1 : q 1 = 8 ∧ (states 2).low = 0 ∧ (states 2).high = 0 := by omega
  rcases third with two | eleven
  · have at2 : q 2 = 1 ∧ (states 3).low = 0 ∧ (states 3).high = 0 := by omega
    have at3 : q 3 = 0 ∧ (states 4).low = 0 ∧ (states 4).high = 1 := by omega
    have at4 : q 4 = 14 ∧ (states 5).low = 1 ∧ (states 5).high = 0 := by omega
    have at5 : q 5 = 3 ∧ (states 6).low = 0 ∧ (states 6).high = 1 := by omega
    have at6 : q 6 = 10 ∧ (states 7).low = 1 ∧ (states 7).high = 0 := by omega
    have at7 : q 7 = 6 ∧ (states 8).low = 0 ∧ (states 8).high = 1 := by omega
    have at8 :
        (q 8 = 9 ∧ (states 9).low = 0 ∧ (states 9).high = 1) ∨
        (q 8 = 14 ∧ (states 9).low = 1 ∧ (states 9).high = 1) := by omega
    apply Or.inl
    refine ⟨at0.1, at1.1, at2.1, at3.1, at4.1, at5.1, at6.1, at7.1, ?_⟩
    rcases at8 with neutralNine | fourteen
    · exact Or.inl neutralNine.1
    · exact Or.inr fourteen.1
  · have at2 : q 2 = 5 ∧ (states 3).low = 0 ∧ (states 3).high = 1 := by omega
    have at3 : q 3 = 10 ∧ (states 4).low = 1 ∧ (states 4).high = 1 := by omega
    have at4 : q 4 = 13 ∧ (states 5).low = 1 ∧ (states 5).high = 1 := by omega
    have at5 : q 5 = 13 ∧ (states 6).low = 1 ∧ (states 6).high = 1 := by omega
    have neutral6 : q 6 = 9 ∧ (states 7).low = 1 ∧ (states 7).high = 1 := by omega
    have at7 : q 7 = 16 ∧ (states 8).low = 1 ∧ (states 8).high = 1 := by omega
    have at8 : q 8 = 14 ∧ (states 9).low = 1 ∧ (states 9).high = 0 := by omega
    exact Or.inr ⟨at0.1, at1.1, at2.1, at3.1, at4.1, at5.1,
      neutral6.1, at7.1, at8.1⟩

theorem actual_sigma_one_xi_zero_impossible
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (ht : 110 ≤ t)
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w)
    (sigma : bits.sigma.val = 1) (xi : bits.xi.val = 0) : False := by
  have width : 47 ≤ J := given.original.late_width
  have tail := completed_alias_w_tail (J / 2) parity
    (controlAt J (witnessWords L W U K J d e g h p u v w))
    (labelsAt (witnessWords L W U K J d e g h p u v w))
    (flagsAt (witnessWords L W U K J d e g h p u v w)) given.alias
  have w5 : columnSum w J 5 = 8 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.1
  have w6 : columnSum w J 6 = 0 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.2.1
  have w7 : columnSum w J 7 = 14 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.2.2.1
  have w8 : columnSum w J 8 = 9 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.2.2.2
  have admissible : Admissible J (columnSum z J) :=
    NormalizationBridge.canonical_admissible _ _ _ incoming.canonical
  have origin := actual_initial J (columnSum z J) admissible
  rw [incoming.ending] at origin
  have cells : ∀ a, a < 9 →
      OriginalCell (actualState J (columnSum z J) a) (columnSum z J a)
        (actualState J (columnSum z J) (a + 1)) (columnSum w J a) := by
    intro a room
    exact actual_flat_incoming_cell t J z w incoming a (by omega)
  have second := given.second
  have third := given.third
  have fourth := given.fourth
  have tauBit := bits.tau.isLt
  have words := flat_sigma_one_xi_zero_words
    (actualState J (columnSum z J)) (columnSum z J) (columnSum w J)
    origin cells given.head (by omega) (by omega) (by omega)
    given.fifth w5 w6 w7 w8
  rcases words with low | high
  · exact actual_six_eight_low_impossible (t - 10) J z (by omega)
      incoming.canonical width low
  · exact actual_six_eight_high_impossible (t - 10) J z (by omega)
      incoming.canonical width high

/-- All sigma1 modes are rejected by their actual full-map histories.
The old215c sigma1/tau0/xi1 exclusion is called literally. -/
theorem actual_completed_sigma_zero
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (ht : 110 ≤ t)
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w) :
    ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
    ActualWFlatIncomingAt t J z w ∧
    bits.sigma.val = 0 ∧
    ¬ (bits.sigma.val = 0 ∧ bits.tau.val = 1 ∧ bits.xi.val = 0) := by
  have zeroModes := actual_completed_zero_port_modes t L W U K J
    d e g h p u v w z parity bits given incoming
  have sigmaBit := bits.sigma.isLt
  have tauBit := bits.tau.isLt
  have xiBit := bits.xi.isLt
  have notOne : bits.sigma.val ≠ 1 := by
    intro sigmaOne
    by_cases xiZero : bits.xi.val = 0
    · exact actual_sigma_one_xi_zero_impossible t L W U K J
        d e g h p u v w z ht parity bits given incoming sigmaOne xiZero
    · have xiOne : bits.xi.val = 1 := by omega
      by_cases tauZero : bits.tau.val = 0
      · exact actual_completed_even_prefix_impossible t L W U K J
          d e g h p u v w z ht parity bits given incoming
          ⟨sigmaOne, tauZero, xiOne⟩
      · exact zeroModes.2.2.2 ⟨sigmaOne, by omega, xiOne⟩
  exact ⟨given, incoming, by omega, zeroModes.2.2.1⟩

def ZeroSigmaWord (tau : Nat) (q : Nat → Nat) : Prop :=
  q 0 = 6 ∧ q 1 = 3 ∧ q 2 = 11 + 4 * tau ∧ q 3 = 4 + 10 * tau

def ThreeOneWord (tau : Nat) (q : Nat → Nat) : Prop :=
  q 0 = 3 ∧ q 1 = 1 ∧ q 2 = 15 + 2 * tau ∧ q 3 = 11 + 5 * tau

def OneTenHighWord (tau : Nat) (q : Nat → Nat) : Prop :=
  q 0 = 1 ∧ q 1 = 10 ∧ q 2 = 17 + tau ∧ q 3 = 5 + 2 * tau

private theorem flat_head_one_impossible
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (head : out 0 = 1) : False := by
  have flow := path_overflow 9 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  obtain ⟨bound0, refBit1, reflected0, ordinary1, emitted0⟩ :=
    flat_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  have positive : 0 < q 0 := (cells 0 (by decide)).1.2.1 (by rw [origin]; rfl)
  omega

private theorem growing_one_ten_high_fourth
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 1)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (head : out 0 = 1) (second : out 1 = 10) :
    (out 2 = 17 → 7 ≤ out 3) ∧ (out 2 = 18 → 8 ≤ out 3) := by
  have flow := path_overflow 9 1 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 1 := by rw [origin]; rfl
  have firstDelay : (states 0).delay.toNat = 1 := by rw [origin]; rfl
  obtain ⟨bound0, refBit1, reflected0, ordinary1 , delay1, emitted0⟩ :=
    grow_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2 , delay2, emitted1⟩ :=
    grow_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3 , delay3, emitted2⟩ :=
    grow_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4 , delay4, emitted3⟩ :=
    grow_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  have first : q 0 = 10 ∧ (states 1).low = 1 := by omega
  have next : (states 1).high = 1 ∧ q 1 = 18 ∧ (states 2).low = 1 := by omega
  constructor
  · intro third
    have sourceThird : q 2 = 8 ∨ q 2 = 17 := by omega
    have actualDelay : 7 ≤ (states 3).delay.toNat := by
      rcases sourceThird with eight | seventeen <;> omega
    omega
  · intro third
    have sourceThird : (states 2).high = 1 ∧ q 2 = 18 := by omega
    have actualDelay : 8 ≤ (states 3).delay.toNat := by omega
    omega

/-- One genuine prior epoch, with both width modes and all nine original
cells retained. The original canonical_step_digits is the map supplier. -/
private theorem actual_previous_nine_context
    (b J : Nat) (z : Nat → Nat)
    (age : 1 ≤ b) (canonical : Canonical (orbit 196 b) z J)
    (room : 10 ≤ J) :
    ∃ (y : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (b - 1)) y R ∧
      SameIncomingDigits y z R J ∧
      (J = R ∨ J = R + 1) ∧ 9 ≤ R ∧
      actualState R (columnSum y R) 0 =
        initial (carry (columnSum y R) R) ∧
      ∀ a, a < 9 →
        OriginalCell (actualState R (columnSum y R) a) (columnSum y R a)
          (actualState R (columnSum y R) (a + 1)) (columnSum z J a) := by
  obtain ⟨y, R, previous⟩ :=
    canonical_exists (orbit 196 (b - 1))
      (orbit_positive 196 (by decide) (b - 1))
  have time : b - 1 + 1 = b := by omega
  have edge : step (orbit 196 (b - 1)) = orbit 196 b := by
    calc
      step (orbit 196 (b - 1)) = orbit 196 (b - 1 + 1) := rfl
      _ = orbit 196 b := congrArg (orbit 196) time
  have incoming := canonical_step_digits
    (orbit 196 (b - 1)) (orbit 196 b) R J y z previous canonical edge
  have widths : J = R ∨ J = R + 1 := by
    rcases incoming.digits with flat | growing
    · exact Or.inl flat.2.1
    · exact Or.inr growing.2.1
  have sourceRoom : 9 ≤ R := by omega
  have cells := same_incoming_nine_cells (orbit 196 (b - 1)) R J
    y z previous incoming sourceRoom (by omega)
  have admissible : Admissible R (columnSum y R) :=
    NormalizationBridge.canonical_admissible _ _ _ previous
  exact ⟨y, R, previous, incoming, widths, sourceRoom,
    actual_initial R (columnSum y R) admissible, cells⟩

/-- This four-column actual head1 consequence uses its genuine predecessor.
It does not import the distinct OneSevenPorts pattern from the K2 corpus. -/
theorem actual_one_ten_high_fourth
    (b J : Nat) (z : Nat → Nat)
    (age : 1 ≤ b) (canonical : Canonical (orbit 196 b) z J)
    (room : 10 ≤ J) (head : columnSum z J 0 = 1)
    (second : columnSum z J 1 = 10) :
    (columnSum z J 2 = 17 → 7 ≤ columnSum z J 3) ∧
    (columnSum z J 2 = 18 → 8 ≤ columnSum z J 3) := by
  obtain ⟨y, R, previous, incoming, widths, sourceRoom, origin, cells⟩ :=
    actual_previous_nine_context b J z age canonical room
  rcases incoming.digits with flat | growing
  · have originFlat : actualState R (columnSum y R) 0 = initial 0 := by
      simpa only [flat.1] using origin
    exact (flat_head_one_impossible (actualState R (columnSum y R))
      (columnSum y R) (columnSum z J) originFlat cells head).elim
  · have originGrowing : actualState R (columnSum y R) 0 = initial 1 := by
      simpa only [growing.1] using origin
    exact growing_one_ten_high_fourth (actualState R (columnSum y R))
      (columnSum y R) (columnSum z J) originGrowing cells head second

private theorem growing_small_second_impossible
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 1)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (lower : 2 ≤ out 0) (upper : out 0 ≤ 9)
    (small : out 1 + 1 < out 0) : False := by
  have flow := path_overflow 9 1 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 1 := by rw [origin]; rfl
  have firstDelay : (states 0).delay.toNat = 1 := by rw [origin]; rfl
  obtain ⟨bound0, refBit1, reflected0, ordinary1 , delay1, emitted0⟩ :=
    grow_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2 , delay2, emitted1⟩ :=
    grow_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  have sourceHead : q 0 = out 0 + 9 := by omega
  have actualDelay : out 0 ≤ (states 1).delay.toNat + 1 := by omega
  omega

private theorem flat_zero_sigma_preimage
    (tau : Nat) (tauBit : tau ≤ 1)
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : ZeroSigmaWord tau out) : ThreeOneWord tau q := by
  have flow := path_overflow 9 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3⟩
  obtain ⟨bound0, refBit1, reflected0, ordinary1, emitted0⟩ :=
    flat_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, emitted1⟩ :=
    flat_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3, emitted2⟩ :=
    flat_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4, emitted3⟩ :=
    flat_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  have at0 : q 0 = 3 ∧ (states 1).low = 0 ∧ (states 1).high = 0 := by omega
  have at1 : q 1 = 1 ∧ (states 2).low = 0 ∧ (states 2).high = 1 := by omega
  have at2 : q 2 = 15 + 2 * tau ∧ (states 3).low = 1 ∧ (states 3).high = 1 := by omega
  have at3 : q 3 = 11 + 5 * tau ∧ (states 4).low = 1 ∧ (states 4).high = 1 := by omega
  exact ⟨at0.1, at1.1, at2.1, at3.1⟩

private theorem flat_three_one_preimage
    (tau : Nat) (tauBit : tau ≤ 1)
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : ThreeOneWord tau out) : OneTenHighWord tau q := by
  have flow := path_overflow 9 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3⟩
  obtain ⟨bound0, refBit1, reflected0, ordinary1, emitted0⟩ :=
    flat_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, emitted1⟩ :=
    flat_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3, emitted2⟩ :=
    flat_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4, emitted3⟩ :=
    flat_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  have at0 : q 0 = 1 ∧ (states 1).low = 0 ∧ (states 1).high = 1 := by omega
  have at1 : q 1 = 10 ∧ (states 2).low = 1 ∧ (states 2).high = 1 := by omega
  have at2 : q 2 = 17 + tau ∧ (states 3).low = 1 ∧ (states 3).high = 0 := by omega
  have at3 : q 3 = 5 + 2 * tau ∧ (states 4).low = 0 ∧ (states 4).high = tau := by omega
  exact ⟨at0.1, at1.1, at2.1, at3.1⟩

/-- Both tau modes are transported through the SAME actual epochs.
No predecessor prefix is asserted without its complete canonical map. -/
theorem actual_zero_sigma_high_fourth_impossible
    (b J : Nat) (z : Nat → Nat) (tau : Nat)
    (tauBit : tau ≤ 1) (age : 3 ≤ b)
    (canonical : Canonical (orbit 196 b) z J) (lateWidth : 47 ≤ J)
    (word : ZeroSigmaWord tau (columnSum z J)) : False := by
  obtain ⟨y, R, previous, incomingY, widthsY, roomY, originY, cellsY⟩ :=
    actual_previous_nine_context b J z (by omega) canonical (by omega)
  have widthY : 46 ≤ R := by omega
  rcases incomingY.digits with flatY | growingY
  · have originFlatY : actualState R (columnSum y R) 0 = initial 0 := by
      simpa only [flatY.1] using originY
    have sourceWord := flat_zero_sigma_preimage tau tauBit
      (actualState R (columnSum y R)) (columnSum y R) (columnSum z J)
      originFlatY cellsY word
    obtain ⟨x, S, older, incomingX, widthsX, roomX, originX, cellsX⟩ :=
      actual_previous_nine_context (b - 1) R y (by omega) previous (by omega)
    have widthX : 45 ≤ S := by omega
    have timeX : b - 1 - 1 = b - 2 := by omega
    rw [timeX] at older
    rcases incomingX.digits with flatX | growingX
    · have originFlatX : actualState S (columnSum x S) 0 = initial 0 := by
        simpa only [flatX.1] using originX
      have olderWord := flat_three_one_preimage tau tauBit
        (actualState S (columnSum x S)) (columnSum x S) (columnSum y R)
        originFlatX cellsX sourceWord
      rcases olderWord with ⟨x0, x1, x2, x3⟩
      have actualBound := actual_one_ten_high_fourth (b - 2) S x
        (by omega) older (by omega) x0 x1
      by_cases tauZero : tau = 0
      · have third17 : columnSum x S 2 = 17 := by omega
        have fourthBound := actualBound.1 third17
        omega
      · have third18 : columnSum x S 2 = 18 := by omega
        have fourthBound := actualBound.2 third18
        omega
    · have originGrowingX : actualState S (columnSum x S) 0 = initial 1 := by
        simpa only [growingX.1] using originX
      have head := sourceWord.1
      have second := sourceWord.2.1
      exact growing_small_second_impossible
        (actualState S (columnSum x S)) (columnSum x S) (columnSum y R)
        originGrowingX cellsX (by omega) (by omega) (by omega)
  · have originGrowingY : actualState R (columnSum y R) 0 = initial 1 := by
      simpa only [growingY.1] using originY
    have head := word.1
    have second := word.2.1
    exact growing_small_second_impossible
      (actualState R (columnSum y R)) (columnSum y R) (columnSum z J)
      originGrowingY cellsY (by omega) (by omega) (by omega)

private theorem flat_sigma_zero_xi_one_word
    (tau : Nat) (tauBit : tau ≤ 1)
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 9 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (head : out 0 = 12) (second : out 1 = 7)
    (third : out 2 = 2 + 9 * tau) (fourth : out 3 = 10) :
    ZeroSigmaWord tau q := by
  have flow := path_overflow 9 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  obtain ⟨bound0, refBit1, reflected0, ordinary1, emitted0⟩ :=
    flat_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, emitted1⟩ :=
    flat_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3, emitted2⟩ :=
    flat_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4, emitted3⟩ :=
    flat_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  have at0 : q 0 = 6 ∧ (states 1).low = 0 ∧ (states 1).high = 0 := by omega
  have at1 : q 1 = 3 ∧ (states 2).low = 0 ∧ (states 2).high = 1 := by omega
  have at2 : q 2 = 11 + 4 * tau ∧ (states 3).low = 1 ∧ (states 3).high = tau := by omega
  have at3 : q 3 = 4 + 10 * tau ∧ (states 4).low = tau ∧ (states 4).high = 1 := by omega
  exact ⟨at0.1, at1.1, at2.1, at3.1⟩

theorem actual_sigma_zero_xi_one_impossible
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (ht : 110 ≤ t)
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w)
    (sigma : bits.sigma.val = 0) (xi : bits.xi.val = 1) : False := by
  have width : 47 ≤ J := given.original.late_width
  have admissible : Admissible J (columnSum z J) :=
    NormalizationBridge.canonical_admissible _ _ _ incoming.canonical
  have origin := actual_initial J (columnSum z J) admissible
  rw [incoming.ending] at origin
  have cells : ∀ a, a < 9 →
      OriginalCell (actualState J (columnSum z J) a) (columnSum z J a)
        (actualState J (columnSum z J) (a + 1)) (columnSum w J a) := by
    intro a room
    exact actual_flat_incoming_cell t J z w incoming a (by omega)
  have second := given.second
  have fourth := given.fourth
  have tauBit : bits.tau.val ≤ 1 := by
    have bound := bits.tau.isLt
    omega
  have actualWord := flat_sigma_zero_xi_one_word bits.tau.val tauBit
    (actualState J (columnSum z J)) (columnSum z J) (columnSum w J)
    origin cells given.head (by omega) given.third (by omega)
  exact actual_zero_sigma_high_fourth_impossible (t - 10) J z bits.tau.val
    tauBit (by omega) incoming.canonical width actualWord

/-- This narrows the actual guarded prefix only; no coupled suffix or
true terminal is excluded. Both physical parities remain in given. -/
theorem actual_completed_initial_zero_modes
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (ht : 110 ≤ t)
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w) :
    ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
    ActualWFlatIncomingAt t J z w ∧
    bits.sigma.val = 0 ∧ bits.tau.val = 0 ∧ bits.xi.val = 0 := by
  have sigmaResult := actual_completed_sigma_zero t L W U K J
    d e g h p u v w z ht parity bits given incoming
  have sigmaZero := sigmaResult.2.2.1
  have not010 := sigmaResult.2.2.2
  have xiBit := bits.xi.isLt
  have tauBit := bits.tau.isLt
  have xiZero : bits.xi.val = 0 := by
    by_cases xiOne : bits.xi.val = 1
    · exact (actual_sigma_zero_xi_one_impossible t L W U K J
        d e g h p u v w z ht parity bits given incoming sigmaZero xiOne).elim
    · omega
  have tauZero : bits.tau.val = 0 := by
    have notOne : bits.tau.val ≠ 1 := by
      intro tauOne
      exact not010 ⟨sigmaZero, tauOne, xiZero⟩
    omega
  exact ⟨given, incoming, sigmaZero, tauZero, xiZero⟩

open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.KFourJointPhaseElevenTransport

/-- The unchanged original27 caller and the full215c result stay first.
The existing callback supplies all actual rows and original bits; no
new selector or ancestry input is introduced. -/
theorem actual_original16_w_initial_zero_modes
    (t L : Nat) (d : Nat → Nat)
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
    (h p : Nat → Nat) (U K : Nat)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L)
    (third : LargeSecondThirdAt L W U d e g h)
    (previous : LargeSecondEarlierAt t U h p K)
    (eleven : columnSum g W 1 = 11)
    (held : IncomingElevenTwelveHistoryAt t L W U K d e g h p)
    (endOne : carry (columnSum p K) K = 1) :
    IncomingElevenTwelveHistoryAt t L W U K d e g h p ∧
      ∃ (u v w : Nat → Nat) (J : Nat),
        SevenZeroNinePreviousAt t K p u ∧
        ThreeTenPreviousAt t K u v ∧
        columnSum v K 2 = 9 ∧ carry (columnSum v K) 3 = 1 ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset
          (SevenColumnProjection.wordPrefix (columnSum u K) 3) ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset
          (SevenColumnProjection.wordPrefix (columnSum v K) 3) ∧
        TwelveSevenSixteenPreviousAt t K v w J ∧
        JointActualAt t L W U K J d e g h p u v w ∧
        (∀ (parity : CenterParity),
          CompletedAliasNineAt (J / 2) parity
            (controlAt J (witnessWords L W U K J d e g h p u v w))
            (labelsAt (witnessWords L W U K J d e g h p u v w))
            (flagsAt (witnessWords L W U K J d e g h p u v w)) →
          ∃ bits : CutInputs,
            ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
            FirstWJointConditions t J w bits ∧
            ∃ (z : Nat → Nat) (i : Nat),
              ActualWFlatIncomingAt t J z w ∧
              i < J / 2 ∧ columnSum w J i % 2 = 1 ∧
              carry (columnSum z J) i ≠
                carry (columnSum z J) (J - 1 - i) ∧
              ((bits.sigma.val = 1 ∧ bits.tau.val = 0 ∧
                bits.xi.val = 1) → 5 ≤ i) ∧
              CoupledWBoundaryAt L W U K J d e g h p u v w z i ∧
              ¬ (bits.sigma.val = 1 ∧ bits.tau.val = 0 ∧ bits.xi.val = 1) ∧
              (∃ j : Nat, j < J / 2 ∧ j ≠ i ∧ columnSum w J j % 2 = 1) ∧
              bits.sigma.val = 0 ∧ bits.tau.val = 0 ∧ bits.xi.val = 0) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_w_two_odd_pairs t L d ht hcan hfirst hpal W e g
        hzero hlow hg hcarry hlater hentry h p U K history terminal third
        previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard, boundary,
    forbiddenMode, anotherOdd⟩ := branches parity alias
  have narrowed := actual_completed_initial_zero_modes t L W U K J
    d e g h p u v w z ht parity bits suppliedPrefix incoming
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming, inside, odd,
    portsDiffer, suffixGuard, boundary, forbiddenMode, anotherOdd,
    narrowed.2.2.1, narrowed.2.2.2.1, narrowed.2.2.2.2⟩

end Direct196Nongrowth.KFourCompletedWInitialModes
