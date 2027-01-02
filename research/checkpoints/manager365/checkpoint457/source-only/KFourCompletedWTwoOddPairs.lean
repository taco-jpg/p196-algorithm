import P196.Direct196Nongrowth.KFourCompletedWBoundaryDefect
import P196.Direct196Overflow.AZeroFullColumns
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-!
The SAME actual incoming row strengthens the coupled odd-pair restriction.
Only the retained completed-alias history is considered. Original cells,
both incoming modes, and the source9 carry alias remain explicit.
SOURCE_ONLY_UNCOMPILED. No enumeration, search, or native execution.
-/
namespace Direct196Nongrowth.KFourCompletedWTwoOddPairs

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
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

set_option autoImplicit false
set_option Elab.async false

def SixEightImageWord (q : Nat → Nat) : Prop :=
  q 0 = 6 ∧ q 1 = 8 ∧ q 2 = 1 ∧ q 3 = 5 ∧ q 4 = 4 ∧
  q 5 = 4 ∧ q 6 = 0 ∧ q 7 = 7 ∧ q 8 = 4

def ThreeFourImageWord (q : Nat → Nat) : Prop :=
  q 0 = 3 ∧ q 1 = 4 ∧ q 2 = 0 ∧ q 3 = 12 ∧ q 4 = 11 ∧
  q 5 = 11 ∧ q 6 = 9 ∧ q 7 = 13 ∧ q 8 = 1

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

/-- Literal projections of the complete flat OriginalCell. -/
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

/-- Both growing delay terms are literal; no coefficient9 alias is removed. -/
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

/-- The flat incoming mode is retained with its genuine low/reflected cuts.
In particular source9 at index6 has low1/reflected1 and emits zero. -/
private theorem flat_six_eight_preimage
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ i, i < 9 → OriginalCell (states i) (q i) (states (i + 1)) (out i))
    (word : SixEightImageWord out) :
    ThreeFourImageWord q := by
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
  have at3 : q 3 = 12 ∧ (states 4).low = 1 ∧ (states 4).high = 1 := by omega
  have at4 : q 4 = 11 ∧ (states 5).low = 1 ∧ (states 5).high = 1 := by omega
  have at5 : q 5 = 11 ∧ (states 6).low = 1 ∧ (states 6).high = 1 := by omega
  have neutral6 : q 6 = 9 ∧ (states 7).low = 1 ∧ (states 7).high = 1 := by omega
  have at7 : q 7 = 13 ∧ (states 8).low = 1 ∧ (states 8).high = 0 := by omega
  have at8 : q 8 = 1 ∧ (states 9).low = 0 ∧ (states 9).high = 1 := by omega
  exact ⟨at0.1, at1.1, at2.1, at3.1, at4.1, at5.1, neutral6.1, at7.1, at8.1⟩

/-- The alternative genuinely growing predecessor has source15/11/9.
Its actual index3 delay is9, incompatible with the retained output5. -/
private theorem growing_six_eight_impossible
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 1)
    (cells : ∀ i, i < 9 → OriginalCell (states i) (q i) (states (i + 1)) (out i))
    (word : SixEightImageWord out) : False := by
  have flow := path_overflow 9 1 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 1 := by rw [origin]; rfl
  have firstDelay : (states 0).delay.toNat = 1 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8⟩
  obtain ⟨bound0, refBit1, reflected0, ordinary1, delay1, emitted0⟩ :=
    grow_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, delay2, emitted1⟩ :=
    grow_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3, delay3, emitted2⟩ :=
    grow_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4, delay4, emitted3⟩ :=
    grow_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  have at0 : q 0 = 15 ∧ (states 1).low = 1 := by omega
  have at2 :
      (states 1).high = 1 ∧ q 1 = 11 ∧ (states 2).low = 1 ∧
      (states 2).high = 0 ∧ q 2 = 9 ∧ (states 3).low = 1 ∧
      (states 3).high = 0 := by omega
  have actualDelay : (states 3).delay.toNat = 9 := by omega
  omega

/-- In the flat predecessor of the actual3/4 row, the first two original
cells force1/12. The actual196 head1 supplier is applied later. -/
private theorem flat_three_four_preimage
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ i, i < 9 → OriginalCell (states i) (q i) (states (i + 1)) (out i))
    (word : ThreeFourImageWord out) :
    q 0 = 1 ∧ q 1 = 12 := by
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
  have first : q 0 = 1 ∧ (states 1).low = 0 ∧ (states 1).high = 1 := by omega
  exact ⟨first.1, by omega⟩

/-- The growing12 predecessor retains both source9 and18 at index4.
Both routes force source index7 to6 or15, hence delay into index8 at least5;
the SAME required image coefficient at index8 is1. -/
private theorem growing_three_four_impossible
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 1)
    (cells : ∀ i, i < 9 → OriginalCell (states i) (q i) (states (i + 1)) (out i))
    (word : ThreeFourImageWord out) : False := by
  have flow := path_overflow 9 1 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 1 := by rw [origin]; rfl
  have firstDelay : (states 0).delay.toNat = 1 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8⟩
  obtain ⟨bound0, refBit1, reflected0, ordinary1, delay1, emitted0⟩ :=
    grow_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, delay2, emitted1⟩ :=
    grow_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  obtain ⟨bound2, refBit3, reflected2, ordinary3, delay3, emitted2⟩ :=
    grow_data (states 2) (states 3) (q 2) (out 2)
      (cells 2 (by decide)) (flow 2 (by decide))
  obtain ⟨bound3, refBit4, reflected3, ordinary4, delay4, emitted3⟩ :=
    grow_data (states 3) (states 4) (q 3) (out 3)
      (cells 3 (by decide)) (flow 3 (by decide))
  obtain ⟨bound4, refBit5, reflected4, ordinary5, delay5, emitted4⟩ :=
    grow_data (states 4) (states 5) (q 4) (out 4)
      (cells 4 (by decide)) (flow 4 (by decide))
  obtain ⟨bound5, refBit6, reflected5, ordinary6, delay6, emitted5⟩ :=
    grow_data (states 5) (states 6) (q 5) (out 5)
      (cells 5 (by decide)) (flow 5 (by decide))
  obtain ⟨bound6, refBit7, reflected6, ordinary7, delay7, emitted6⟩ :=
    grow_data (states 6) (states 7) (q 6) (out 6)
      (cells 6 (by decide)) (flow 6 (by decide))
  obtain ⟨bound7, refBit8, reflected7, ordinary8, delay8, emitted7⟩ :=
    grow_data (states 7) (states 8) (q 7) (out 7)
      (cells 7 (by decide)) (flow 7 (by decide))
  obtain ⟨bound8, refBit9, reflected8, ordinary9, delay9, emitted8⟩ :=
    grow_data (states 8) (states 9) (q 8) (out 8)
      (cells 8 (by decide)) (flow 8 (by decide))
  have firstThree :
      q 0 = 12 ∧ (states 1).low = 1 ∧ (states 1).high = 1 ∧
      q 1 = 10 ∧ (states 2).low = 1 ∧ (states 2).high = 0 ∧
      q 2 = 9 ∧ (states 3).low = 1 ∧ (states 3).high = 0 := by omega
  have fourth : q 3 = 2 ∧ (states 4).low = 0 := by omega
  have fifth :
      (q 4 = 9 ∧ (states 4).high = 0 ∧ (states 5).high = 0 ∧
        (states 5).low = 0) ∨
      (q 4 = 18 ∧ (states 4).high = 1 ∧ (states 5).low = 1) := by omega
  have sixth :
      (q 5 = 2 ∧ (states 6).low = 0) ∨
      (q 5 = 11 ∧ (states 6).low = 1) := by
    rcases fifth with lowAlias | highAlias <;> omega
  have seventh :
      (q 6 = 7 ∧ (states 7).low = 0) ∨
      (q 6 = 16 ∧ (states 7).low = 1) := by
    rcases sixth with lowAlias | highAlias <;> omega
  have eighth : q 7 = 6 ∨ q 7 = 15 := by
    rcases seventh with lowAlias | highAlias <;> omega
  have actualDelay : 5 ≤ (states 8).delay.toNat := by
    rcases eighth with six | fifteen <;> omega
  omega

/-- The cells are the actual canonical map; neither incoming mode is
selected here. Every index0..8 is strictly inside the source and image. -/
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

/-- The exact actual history missing from a free nine-map projection.
Both predecessors come from the SAME orbit196 at b-1 and b-2, with all
widths and maps supplied by canonical_step_digits. The true source9 aliases
are retained in both rejected histories. No predecessor is a caller premise. -/
theorem actual_six_eight_image_impossible
    (b J : Nat) (z : Nat → Nat)
    (age : 2 ≤ b)
    (canonical : Canonical (orbit 196 b) z J)
    (lateWidth : 47 ≤ J)
    (word : SixEightImageWord (columnSum z J)) : False := by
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
    have sourceWord := flat_six_eight_preimage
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
      have oneTwelve := flat_three_four_preimage
        (actualState S (columnSum x S)) (columnSum x S) (columnSum y R)
        originFlatX cellsX sourceWord
      have actualBound := actual196_outer_one_tail (b - 2) x S older oneTwelve.1
      have secondBound := actualBound.1
      omega
    · have originGrowingX : actualState S (columnSum x S) 0 = initial 1 := by
        simpa only [growingX.1] using originX
      exact growing_three_four_impossible
        (actualState S (columnSum x S)) (columnSum x S) (columnSum y R)
        originGrowingX cellsX sourceWord
  · have originGrowing : actualState R (columnSum y R) 0 = initial 1 := by
      simpa only [growingY.1] using originY
    exact growing_six_eight_impossible
      (actualState R (columnSum y R)) (columnSum y R) (columnSum z J)
      originGrowing cellsY word

/-- These four W coefficients come from the complete retained alias
record, not from a new scalar prefix or a first-high assumption. -/
theorem completed_alias_w_tail
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (given : CompletedAliasNineAt n parity states labels flags) :
    CompletedAliasNineAt n parity states labels flags ∧
      9 < n ∧ (labels 5).w = 8 ∧ (labels 6).w = 0 ∧
      (labels 7).w = 14 ∧ (labels 8).w = 9 := by
  rcases given.retained with
    ⟨gamma, pZero, aZero, aliasEight, nineRoom, previousMass⟩
  rcases gamma.retained with
    ⟨trace, atFive, sevenRoom, eSix, aSix, bSix, dSix, abBits, atSeven⟩
  have room : 9 < n := given.relative.domain.2
  have first := (trace.steps 5 (by decide) (by omega)).1
  rw [atFive] at first
  have profiles := (completed_cell_profiles (labels 5) (states 6)
    (trace.bounded 6 (by decide) (by omega)) first).2.2
  have nineProfile : CompletedNineAt (labels 5) (states 6) := by
    rcases profiles with seven | eight | nine
    · have sevenE := seven.e
      have nineE := gamma.nine
      omega
    · have eightE := eight.labels.2.2.2.2.2.2.1
      have nineE := gamma.nine
      omega
    · exact nine
  have wFive : (labels 5).w = 8 := nineProfile.labels.1
  have wSixCell := ((trace.steps 6 (by decide) (by omega)).1).w
  have boundsSix := trace.bounded 6 (by decide) (by omega)
  obtain ⟨qSixBound, highSevenBit, reflectedSix, ordinarySeven,
    delaySeven, emittedSix⟩ :=
    grow_data (states 6).w (states 7).w (labels 6).w (labels 6).v
      wSixCell boundsSix.1.1
  have lowSeven : (states 7).w.low = 0 := by
    simpa only [NineReturnState] using
      congrArg (fun s : NineControl => s.w.low) atSeven
  have delayAtSeven :
      (states 7).w.delay.toNat = (states 7).w.high := by
    simpa [NineReturnState] using
      congrArg (fun s : NineControl => s.w.delay.toNat) atSeven
  have wSix : (labels 6).w = 0 := by omega
  have wSevenEquation := gamma.transfer.coefficients.1
  have highSeven := aliasEight.entry_restriction.1
  have wSeven : (labels 7).w = 14 := by omega
  have wEight : (labels 8).w = 9 := aliasEight.coefficients.1
  exact ⟨given, room, wFive, wSix, wSeven, wEight⟩

private theorem zero_even_flat_cell
    (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y)
    (flat : s.overflow = 0) (low : s.low = 0) (high : s.high = 0)
    (even : y % 2 = 0) :
    2 * x = y ∧ next.low = 0 ∧ next.high = 0 := by
  have classified := original_flat_boundary_step s next x y cell flat (by omega)
  have ports : next.low = 0 ∧ next.high = 0 := by
    rcases classified.2 with sameParity | oppositeParity
    · exact ⟨by omega, by omega⟩
    · have odd := oppositeParity.1
      omega
  have arithmetic := flat_data s next x y cell flat
  exact ⟨by omega, ports⟩

/-- The completed alias's four original cells extend the actual zero-port
prefix to cut8. This is a conclusion on the SAME supplied incoming row. -/
theorem actual_even_prefix_source
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w)
    (mode : bits.sigma.val = 1 ∧ bits.tau.val = 0 ∧ bits.xi.val = 1) :
    SixEightImageWord (columnSum z J) ∧
      (∀ a, a ≤ 8 →
        carry (columnSum z J) a = 0 ∧
        carry (columnSum z J) (J - a) = 0) ∧
      carry (columnSum z J) 9 = 0 ∧
      carry (columnSum z J) (J - 9) = 1 := by
  have width : 47 ≤ J := given.original.late_width
  have tail := completed_alias_w_tail (J / 2) parity
    (controlAt J (witnessWords L W U K J d e g h p u v w))
    (labelsAt (witnessWords L W U K J d e g h p u v w))
    (flagsAt (witnessWords L W U K J d e g h p u v w))
    given.alias
  have w0 : columnSum w J 0 = 12 := given.head
  have w1 : columnSum w J 1 = 16 := by
    have supplied := given.second
    omega
  have w2 : columnSum w J 2 = 2 := by
    have supplied := given.third
    omega
  have w3 : columnSum w J 3 = 10 := by
    have supplied := given.fourth
    omega
  have w4 : columnSum w J 4 = 8 := given.fifth
  have w5 : columnSum w J 5 = 8 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.1
  have w6 : columnSum w J 6 = 0 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.2.1
  have w7 : columnSum w J 7 = 14 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.2.2.1
  have w8 : columnSum w J 8 = 9 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.2.2.2
  have evenBefore : ∀ a, a < 8 → columnSum w J a % 2 = 0 := by
    intro a inside
    have indices : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨
        a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
    rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have admissible : Admissible J (columnSum z J) :=
    NormalizationBridge.canonical_admissible _ _ _ incoming.canonical
  have originalOrigin := actual_initial J (columnSum z J) admissible
  rw [incoming.ending] at originalOrigin
  have zeros : ∀ a, a ≤ 8 →
      (actualState J (columnSum z J) a).low = 0 ∧
      (actualState J (columnSum z J) a).high = 0 := by
    intro a
    induction a with
    | zero =>
        intro _
        rw [originalOrigin]
        exact ⟨rfl, rfl⟩
    | succ a ih =>
        intro room
        have previous := ih (by omega)
        have step := actual_flat_incoming_cell t J z w incoming a (by omega)
        exact (zero_even_flat_cell
          (actualState J (columnSum z J) a)
          (actualState J (columnSum z J) (a + 1))
          (columnSum z J a) (columnSum w J a) step incoming.ending
          previous.1 previous.2 (evenBefore a (by omega))).2
  have halves : ∀ a, a < 8 → 2 * columnSum z J a = columnSum w J a := by
    intro a room
    have previous := zeros a (by omega)
    exact (zero_even_flat_cell
      (actualState J (columnSum z J) a)
      (actualState J (columnSum z J) (a + 1))
      (columnSum z J a) (columnSum w J a)
      (actual_flat_incoming_cell t J z w incoming a (by omega))
      incoming.ending previous.1 previous.2 (evenBefore a room)).1
  have z0 := halves 0 (by decide)
  have z1 := halves 1 (by decide)
  have z2 := halves 2 (by decide)
  have z3 := halves 3 (by decide)
  have z4 := halves 4 (by decide)
  have z5 := halves 5 (by decide)
  have z6 := halves 6 (by decide)
  have z7 := halves 7 (by decide)
  have zeroEight := zeros 8 (by decide)
  obtain ⟨bound8, bit9, reflected8, ordinary9, emitted8⟩ :=
    flat_data (actualState J (columnSum z J) 8)
      (actualState J (columnSum z J) 9)
      (columnSum z J 8) (columnSum w J 8)
      (actual_flat_incoming_cell t J z w incoming 8 (by omega)) incoming.ending
  have ninth :
      columnSum z J 8 = 4 ∧
      (actualState J (columnSum z J) 9).low = 0 ∧
      (actualState J (columnSum z J) 9).high = 1 := by omega
  refine ⟨?_, ?_, ninth.2.1, ninth.2.2⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, ninth.1⟩
  · intro a room
    exact zeros a room

/-- The eliminated bit mode is conditional on the original completed
alias. The earlier actual row and both of its incoming modes are supplied
internally at the unchanged clocks t-10,t-11,t-12. -/
theorem actual_completed_even_prefix_impossible
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (ht : 110 ≤ t)
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w)
    (mode : bits.sigma.val = 1 ∧ bits.tau.val = 0 ∧ bits.xi.val = 1) :
    False := by
  have actualWord := actual_even_prefix_source t L W U K J d e g h p u v w z
    parity bits given incoming mode
  exact actual_six_eight_image_impossible (t - 10) J z (by omega)
    incoming.canonical given.original.late_width actualWord.1

/-- The old boundary result remains first, including both original
terminal parities. The actual prehistory removes the all-even initial
mode; W8=9 and a retained odd coefficient at1,2 or3 provide two distinct
odd occurrences. The original selected i is never replaced. -/
theorem actual_selected_w_two_odd_pairs
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (ht : 110 ≤ t)
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w)
    (i : Nat) (inside : i < J / 2) (odd : columnSum w J i % 2 = 1)
    (boundary : CoupledWBoundaryAt L W U K J d e g h p u v w z i) :
    ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
    ActualWFlatIncomingAt t J z w ∧
    i < J / 2 ∧ columnSum w J i % 2 = 1 ∧
    CoupledWBoundaryAt L W U K J d e g h p u v w z i ∧
    ¬ (bits.sigma.val = 1 ∧ bits.tau.val = 0 ∧ bits.xi.val = 1) ∧
    ∃ j : Nat, j < J / 2 ∧ j ≠ i ∧ columnSum w J j % 2 = 1 := by
  have forbidden :
      ¬ (bits.sigma.val = 1 ∧ bits.tau.val = 0 ∧ bits.xi.val = 1) := by
    intro mode
    exact actual_completed_even_prefix_impossible t L W U K J
      d e g h p u v w z ht parity bits given incoming mode
  have width : 47 ≤ J := given.original.late_width
  have tail := completed_alias_w_tail (J / 2) parity
    (controlAt J (witnessWords L W U K J d e g h p u v w))
    (labelsAt (witnessWords L W U K J d e g h p u v w))
    (flagsAt (witnessWords L W U K J d e g h p u v w)) given.alias
  have wEight : columnSum w J 8 = 9 := by
    simpa only [labelsAt, witnessWords] using tail.2.2.2.2.2
  refine ⟨given, incoming, inside, odd, boundary, forbidden, ?_⟩
  by_cases selectedEight : i = 8
  · subst i
    have sigmaBit := bits.sigma.isLt
    have tauBit := bits.tau.isLt
    have xiBit := bits.xi.isLt
    by_cases sigmaOne : bits.sigma.val = 1
    · by_cases tauZero : bits.tau.val = 0
      · have xiZero : bits.xi.val = 0 := by
          have notOne : bits.xi.val ≠ 1 := by
            intro xiOne
            exact forbidden ⟨sigmaOne, tauZero, xiOne⟩
          omega
        have atThree := given.fourth
        exact ⟨3, by omega, by decide, by omega⟩
      · have atTwo := given.third
        exact ⟨2, by omega, by decide, by omega⟩
    · have atOne := given.second
      exact ⟨1, by omega, by decide, by omega⟩
  · exact ⟨8, by omega, by omega, by omega⟩

open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.KFourJointPhaseElevenTransport

/-- All original27 inputs and the complete b086 result are retained.
The completed-alias callback remains conditional; no coverage is enlarged. -/
theorem actual_original16_w_two_odd_pairs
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
              ∃ j : Nat, j < J / 2 ∧ j ≠ i ∧ columnSum w J j % 2 = 1) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_w_boundary_defect t L d ht hcan hfirst hpal W e g
        hzero hlow hg hcarry hlater hentry h p U K history terminal third
        previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard, boundary⟩ :=
      branches parity alias
  obtain ⟨samePrefix, sameIncoming, sameInside, sameOdd, sameBoundary,
    forbiddenMode, anotherOdd⟩ :=
      actual_selected_w_two_odd_pairs t L W U K J
        d e g h p u v w z ht parity bits suppliedPrefix incoming
        i inside odd boundary
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming, inside, odd,
    portsDiffer, suffixGuard, boundary, forbiddenMode, anotherOdd⟩


end Direct196Nongrowth.KFourCompletedWTwoOddPairs
