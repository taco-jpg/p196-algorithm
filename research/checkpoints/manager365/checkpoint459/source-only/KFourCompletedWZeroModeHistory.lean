import P196.Direct196Nongrowth.KFourCompletedWInitialModes

/-!
The remaining000 completed-alias prefix and its SAME actual predecessors.
The original W9 equation retains both original P/G reflected bits.
Scalar projections are literal copies of the private InitialModes adapters.
SOURCE_ONLY_UNCOMPILED. No search, enumeration or native execution.
-/
namespace Direct196Nongrowth.KFourCompletedWZeroModeHistory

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
open Direct196Nongrowth.KFourCompletedWInitialModes
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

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

def ZeroModeWWord (pRef gRef : Nat) (q : Nat → Nat) : Prop :=
  q 0 = 12 ∧ q 1 = 7 ∧ q 2 = 2 ∧ q 3 = 1 ∧ q 4 = 8 ∧
  q 5 = 8 ∧ q 6 = 0 ∧ q 7 = 14 ∧ q 8 = 9 ∧ q 9 = 5 + gRef + 2 * pRef

def ZeroModeZWord (pRef gRef : Nat) (q : Nat → Nat) : Prop :=
  q 0 = 6 ∧ q 1 = 3 ∧ q 2 = 11 ∧ q 3 = 0 ∧ q 4 = 4 ∧
  q 5 = 4 ∧ q 6 = 0 ∧ q 7 = 7 ∧ q 8 = 4 ∧ q 9 = 12 + pRef + gRef

def ZeroModeYWord (pRef gRef : Nat) (q : Nat → Nat) : Prop :=
  q 0 = 3 ∧ q 1 = 1 ∧ q 2 = 15 ∧ q 3 = 9 ∧ q 4 = 11 ∧
  q 5 = 11 ∧ q 6 = 9 ∧ q 7 = 13 ∧ q 8 = 1 ∧
  q 9 = 16 + (pRef + gRef) / 2

def ZeroModeXAlternatives (q : Nat → Nat) : Prop :=
  q 0 = 1 ∧ q 1 = 10 ∧ q 2 = 17 ∧ q 3 = 9 ∧ q 4 = 5 ∧ q 5 = 5 ∧
  ((q 6 = 9 ∧ q 7 = 16 ∧ q 8 = 10) ∨
   (q 6 = 14 ∧ q 7 = 16 ∧ q 8 = 0))

def ZeroModeXWord (pRef gRef : Nat) (q : Nat → Nat) : Prop :=
  q 0 = 1 ∧ q 1 = 10 ∧ q 2 = 17 ∧ q 3 = 9 ∧ q 4 = 5 ∧
  q 5 = 5 ∧ q 6 = 9 ∧ q 7 = 16 ∧ q 8 = 10 ∧
  q 9 = 7 + (pRef + gRef) / 2

private theorem same_incoming_ten_cells
    (n K R : Nat) (a b : Nat → Nat)
    (canonical : Canonical n a K)
    (incoming : SameIncomingDigits a b K R)
    (sourceRoom : 10 ≤ K) (targetRoom : 10 ≤ R) :
    ∀ i, i < 10 →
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

private theorem flat_zero_w_source
    (pRef gRef : Nat) (pBit : pRef ≤ 1) (gBit : gRef ≤ 1)
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 10 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : ZeroModeWWord pRef gRef out) :
    ZeroModeZWord pRef gRef q ∧
    (states 9).low = 0 ∧ (states 9).high = 1 ∧
    (states 10).low = 1 ∧ (states 10).high = 1 - gRef := by
  have flow := path_overflow 10 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩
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
  obtain ⟨bound9, refBit10, reflected9, ordinary10, emitted9⟩ :=
    flat_data (states 9) (states 10) (q 9) (out 9)
      (cells 9 (by decide)) (flow 9 (by decide))
  have at0 : q 0 = 6 ∧ (states 1).low = 0 ∧ (states 1).high = 0 := by omega
  have at1 : q 1 = 3 ∧ (states 2).low = 0 ∧ (states 2).high = 1 := by omega
  have at2 : q 2 = 11 ∧ (states 3).low = 1 ∧ (states 3).high = 0 := by omega
  have at3 : q 3 = 0 ∧ (states 4).low = 0 ∧ (states 4).high = 0 := by omega
  have at4 : q 4 = 4 ∧ (states 5).low = 0 ∧ (states 5).high = 0 := by omega
  have at5 : q 5 = 4 ∧ (states 6).low = 0 ∧ (states 6).high = 0 := by omega
  have at6 : q 6 = 0 ∧ (states 7).low = 0 ∧ (states 7).high = 0 := by omega
  have at7 : q 7 = 7 ∧ (states 8).low = 0 ∧ (states 8).high = 0 := by omega
  have at8 : q 8 = 4 ∧ (states 9).low = 0 ∧ (states 9).high = 1 := by omega
  have at9 : q 9 = 12 + pRef + gRef ∧
      (states 10).low = 1 ∧ (states 10).high = 1 - gRef := by omega
  exact ⟨⟨at0.1, at1.1, at2.1, at3.1, at4.1, at5.1, at6.1, at7.1,
    at8.1, at9.1⟩, at8.2.1, at8.2.2, at9.2.1, at9.2.2⟩

private theorem flat_zero_z_source
    (pRef gRef : Nat) (pBit : pRef ≤ 1) (gBit : gRef ≤ 1)
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 10 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : ZeroModeZWord pRef gRef out) :
    ZeroModeYWord pRef gRef q ∧
    (states 9).low = 0 ∧ (states 9).high = 1 ∧
    (states 10).low = 1 ∧ (states 10).high = (pRef + gRef) % 2 := by
  have flow := path_overflow 10 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩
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
  obtain ⟨bound9, refBit10, reflected9, ordinary10, emitted9⟩ :=
    flat_data (states 9) (states 10) (q 9) (out 9)
      (cells 9 (by decide)) (flow 9 (by decide))
  have at0 : q 0 = 3 ∧ (states 1).low = 0 ∧ (states 1).high = 0 := by omega
  have at1 : q 1 = 1 ∧ (states 2).low = 0 ∧ (states 2).high = 1 := by omega
  have at2 : q 2 = 15 ∧ (states 3).low = 1 ∧ (states 3).high = 1 := by omega
  have neutral3 : q 3 = 9 ∧ (states 4).low = 1 ∧ (states 4).high = 1 := by omega
  have at4 : q 4 = 11 ∧ (states 5).low = 1 ∧ (states 5).high = 1 := by omega
  have at5 : q 5 = 11 ∧ (states 6).low = 1 ∧ (states 6).high = 1 := by omega
  have neutral6 : q 6 = 9 ∧ (states 7).low = 1 ∧ (states 7).high = 1 := by omega
  have at7 : q 7 = 13 ∧ (states 8).low = 1 ∧ (states 8).high = 0 := by omega
  have at8 : q 8 = 1 ∧ (states 9).low = 0 ∧ (states 9).high = 1 := by omega
  have at9 : q 9 = 16 + (pRef + gRef) / 2 ∧
      (states 10).low = 1 ∧ (states 10).high = (pRef + gRef) % 2 := by omega
  exact ⟨⟨at0.1, at1.1, at2.1, neutral3.1, at4.1, at5.1, neutral6.1,
    at7.1, at8.1, at9.1⟩, at8.2.1, at8.2.2, at9.2.1, at9.2.2⟩

/-- The tenth output comes from the SAME original AliasNineStepAt.
Both P/G reflected bits remain literal, and the Z9/next-cut relation is
derived from the actual flat predecessor, not a scalar replacement. -/
theorem actual_zero_w_z_tenth
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (ht : 110 ≤ t) (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w) :
    ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
    ActualWFlatIncomingAt t J z w ∧
    bits.sigma.val = 0 ∧ bits.tau.val = 0 ∧ bits.xi.val = 0 ∧
    ∃ pRef gRef : Nat,
      pRef = (controlAt J (witnessWords L W U K J d e g h p u v w) 9).p.high ∧
      gRef = (controlAt J (witnessWords L W U K J d e g h p u v w) 9).g.high ∧
      pRef ≤ 1 ∧ gRef ≤ 1 ∧
      ZeroModeWWord pRef gRef (columnSum w J) ∧
      ZeroModeZWord pRef gRef (columnSum z J) ∧
      carry (columnSum z J) 9 = 0 ∧ carry (columnSum z J) (J - 9) = 1 ∧
      carry (columnSum z J) 10 = 1 ∧
      carry (columnSum z J) (J - 10) = 1 - gRef := by
  have narrowed := actual_completed_initial_zero_modes t L W U K J
    d e g h p u v w z ht parity bits given incoming
  have sigma := narrowed.2.2.1
  have tau := narrowed.2.2.2.1
  have xi := narrowed.2.2.2.2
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
  let pRef := (controlAt J (witnessWords L W U K J d e g h p u v w) 9).p.high
  let gRef := (controlAt J (witnessWords L W U K J d e g h p u v w) 9).g.high
  have originalStep := given.alias.relative.transfer
  have pBit : pRef ≤ 1 := originalStep.source_bits.1
  have gBit : gRef ≤ 1 := originalStep.source_bits.2.1
  have w9 := originalStep.coefficients.1
  change columnSum w J 9 = 5 + gRef + 2 * pRef at w9
  have second := given.second
  have third := given.third
  have fourth := given.fourth
  have originalWord : ZeroModeWWord pRef gRef (columnSum w J) :=
    ⟨given.head, by omega, by omega, by omega, given.fifth, w5, w6, w7, w8, w9⟩
  have admissible : Admissible J (columnSum z J) :=
    NormalizationBridge.canonical_admissible _ _ _ incoming.canonical
  have origin := actual_initial J (columnSum z J) admissible
  rw [incoming.ending] at origin
  have cells : ∀ a, a < 10 →
      OriginalCell (actualState J (columnSum z J) a) (columnSum z J a)
        (actualState J (columnSum z J) (a + 1)) (columnSum w J a) := by
    intro a room
    exact actual_flat_incoming_cell t J z w incoming a (by omega)
  have result := flat_zero_w_source pRef gRef pBit gBit
    (actualState J (columnSum z J)) (columnSum z J) (columnSum w J)
    origin cells originalWord
  exact ⟨given, incoming, sigma, tau, xi, pRef, gRef, rfl, rfl, pBit, gBit,
    originalWord, result.1, result.2.1, result.2.2.1, result.2.2.2.1,
    result.2.2.2.2⟩

private theorem flat_zero_y_first
    (pRef gRef : Nat)
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 10 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : ZeroModeYWord pRef gRef out) :
    q 0 = 1 ∧ q 1 = 10 ∧ q 2 = 17 ∧
    (states 3).low = 1 ∧ (states 3).high = 0 ∧
    ((q 3 = 4 ∧ (states 4).low = 0 ∧ (states 4).high = 0) ∨
     (q 3 = 9 ∧ (states 4).low = 1 ∧ (states 4).high = 0)) := by
  have flow := path_overflow 10 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩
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
  have at2 : q 2 = 17 ∧ (states 3).low = 1 ∧ (states 3).high = 0 := by omega
  have at3 :
      (q 3 = 4 ∧ (states 4).low = 0 ∧ (states 4).high = 0) ∨
      (q 3 = 9 ∧ (states 4).low = 1 ∧ (states 4).high = 0) := by omega
  exact ⟨at0.1, at1.1, at2.1, at2.2.1, at2.2.2, at3⟩

private theorem flat_zero_y_source
    (pRef gRef : Nat) (pBit : pRef ≤ 1) (gBit : gRef ≤ 1)
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 10 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : ZeroModeYWord pRef gRef out)
    (actualFourth : 7 ≤ q 3) :
    ZeroModeXAlternatives q ∧
    (q 6 = 9 →
      q 9 = 7 + (pRef + gRef) / 2 ∧
      (states 9).low = 1 ∧ (states 9).high = 0 ∧
      (states 10).low = 0 ∧ (states 10).high = 1 - (pRef + gRef) / 2) := by
  have flow := path_overflow 10 0 states q out origin cells
  obtain ⟨x0, x1, x2, low3, high3, fourthAliases⟩ :=
    flat_zero_y_first pRef gRef states q out origin cells word
  rcases word with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩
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
  obtain ⟨bound9, refBit10, reflected9, ordinary10, emitted9⟩ :=
    flat_data (states 9) (states 10) (q 9) (out 9)
      (cells 9 (by decide)) (flow 9 (by decide))
  have neutral3 : q 3 = 9 ∧ (states 4).low = 1 ∧ (states 4).high = 0 := by
    rcases fourthAliases with four | nine <;> omega
  have at4 : q 4 = 5 ∧ (states 5).low = 0 ∧ (states 5).high = 0 := by omega
  have at5 : q 5 = 5 ∧ (states 6).low = 0 ∧ (states 6).high = 1 := by omega
  have aliases6 :
      (q 6 = 9 ∧ (states 7).low = 0 ∧ (states 7).high = 1) ∨
      (q 6 = 14 ∧ (states 7).low = 1 ∧ (states 7).high = 1) := by omega
  have tailModes :
      (q 6 = 9 ∧ q 7 = 16 ∧ q 8 = 10 ∧
        (states 9).low = 1 ∧ (states 9).high = 0) ∨
      (q 6 = 14 ∧ q 7 = 16 ∧ q 8 = 0 ∧
        (states 9).low = 0 ∧ (states 9).high = 0) := by
    rcases aliases6 with neutralNine | fourteen
    · have at7 : q 7 = 16 ∧ (states 8).low = 1 ∧ (states 8).high = 1 := by omega
      exact Or.inl ⟨neutralNine.1, at7.1, by omega, by omega, by omega⟩
    · have at7 : q 7 = 16 ∧ (states 8).low = 1 ∧ (states 8).high = 0 := by omega
      exact Or.inr ⟨fourteen.1, at7.1, by omega, by omega, by omega⟩
  refine ⟨⟨x0, x1, x2, neutral3.1, at4.1, at5.1, ?_⟩, ?_⟩
  · rcases tailModes with nine | fourteen
    · exact Or.inl ⟨nine.1, nine.2.1, nine.2.2.1⟩
    · exact Or.inr ⟨fourteen.1, fourteen.2.1, fourteen.2.2.1⟩
  · intro nineAtSix
    have cut9 : (states 9).low = 1 ∧ (states 9).high = 0 := by
      rcases tailModes with nine | fourteen <;> omega
    exact ⟨by omega, cut9.1, cut9.2, by omega, by omega⟩

structure ZeroModeRCore (states : Nat → State) (q : Nat → Nat) : Prop where
  head : q 0 = 10
  second : q 1 = 18
  low1 : (states 1).low = 1
  high1 : (states 1).high = 1
  low2 : (states 2).low = 1
  third : q 2 = 8 + 9 * (states 2).high
  low3 : (states 3).low = (states 2).high
  fourth : q 3 = 1 + 9 * (states 3).high
  low4 : (states 4).low = (states 3).high
  fifth : q 4 = 4 + 9 * (states 4).high
  low5 : (states 5).low = (states 4).high
  sixth : q 5 = 1 + 9 * (states 5).high
  low6 : (states 6).low = (states 5).high
  seventh : q 6 = 8 + 9 * (states 6).high
  low7 : (states 7).low = (states 6).high
  eighth : q 7 = 8 + 9 * (states 7).high
  low8 : (states 8).low = (states 7).high
  ninth : q 8 = 2 + 9 * (states 8).high
  low9 : (states 9).low = (states 8).high
  delay9 : (states 9).delay.toNat + (states 9).low = 2 + (states 9).high

private theorem growing_zero_x_prunes
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 1)
    (cells : ∀ a, a < 10 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (word : ZeroModeXAlternatives out) :
    out 6 = 9 ∧ ZeroModeRCore states q := by
  have flow := path_overflow 10 1 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 1 := by rw [origin]; rfl
  have firstDelay : (states 0).delay.toNat = 1 := by rw [origin]; rfl
  rcases word with ⟨x0, x1, x2, x3, x4, x5, arms⟩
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
  have at0 : q 0 = 10 ∧ (states 1).low = 1 := by omega
  have at1 : (states 1).high = 1 ∧ q 1 = 18 ∧ (states 2).low = 1 := by omega
  have at2 : q 2 = 8 + 9 * (states 2).high ∧
      (states 3).low = (states 2).high := by omega
  have at3 : q 3 = 1 + 9 * (states 3).high ∧
      (states 4).low = (states 3).high := by omega
  have at4 : q 4 = 4 + 9 * (states 4).high ∧
      (states 5).low = (states 4).high := by omega
  have at5 : q 5 = 1 + 9 * (states 5).high ∧
      (states 6).low = (states 5).high := by omega
  have actualDelay : (states 6).delay.toNat ≤ 2 := by omega
  have x6 : out 6 = 9 := by
    rcases arms with neutralNine | fourteen <;> omega
  have x7 : out 7 = 16 := by
    rcases arms with neutralNine | fourteen <;> omega
  have x8 : out 8 = 10 := by
    rcases arms with neutralNine | fourteen <;> omega
  have at6 : q 6 = 8 + 9 * (states 6).high ∧
      (states 7).low = (states 6).high := by omega
  have at7 : q 7 = 8 + 9 * (states 7).high ∧
      (states 8).low = (states 7).high := by omega
  have at8 : q 8 = 2 + 9 * (states 8).high ∧
      (states 9).low = (states 8).high := by omega
  have balance9 :
      (states 9).delay.toNat + (states 9).low = 2 + (states 9).high := by omega
  exact ⟨x6, ⟨at0.1, at1.2.1, at0.2, at1.1, at1.2.2,
    at2.1, at2.2, at3.1, at3.2, at4.1, at4.2, at5.1, at5.2,
    at6.1, at6.2, at7.1, at7.2, at8.1, at8.2, balance9⟩⟩

private theorem growing_tenth_balance
    (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) (growing : s.overflow = 1)
    (lowBit : s.low ≤ 1) (highBit : s.high ≤ 1)
    (balance : s.delay.toNat + s.low = 2 + s.high)
    (range : 7 ≤ y ∧ y ≤ 8) :
    x + 2 = y + 9 * s.high ∧ next.low = s.high := by
  obtain ⟨bound, nextBit, reflected, ordinary, delay, emitted⟩ :=
    grow_data s next x y cell growing
  omega

private theorem growing_ten_eighteen_impossible
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 1)
    (cells : ∀ a, a < 10 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (head : out 0 = 10) (second : out 1 = 18) : False := by
  have flow := path_overflow 10 1 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 1 := by rw [origin]; rfl
  have firstDelay : (states 0).delay.toNat = 1 := by rw [origin]; rfl
  obtain ⟨bound0, refBit1, reflected0, ordinary1 , delay1, emitted0⟩ :=
    grow_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2 , delay2, emitted1⟩ :=
    grow_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  have neutralHead :
      q 0 = 9 ∧ (states 1).low = 0 ∧ (states 1).high = 1 ∧
      (states 1).delay.toNat = 0 := by omega
  omega

private theorem flat_ten_eighteen_source
    (states : Nat → State) (q out : Nat → Nat)
    (origin : states 0 = initial 0)
    (cells : ∀ a, a < 10 →
      OriginalCell (states a) (q a) (states (a + 1)) (out a))
    (head : out 0 = 10) (second : out 1 = 18) :
    q 0 = 5 ∧ q 1 = 9 ∧ (states 1).low = 0 ∧ (states 1).high = 0 ∧
    (states 2).low = 0 ∧ (states 2).high = 0 := by
  have flow := path_overflow 10 0 states q out origin cells
  have low0 : (states 0).low = 0 := by rw [origin]; rfl
  have high0 : (states 0).high = 0 := by rw [origin]; rfl
  obtain ⟨bound0, refBit1, reflected0, ordinary1, emitted0⟩ :=
    flat_data (states 0) (states 1) (q 0) (out 0)
      (cells 0 (by decide)) (flow 0 (by decide))
  obtain ⟨bound1, refBit2, reflected1, ordinary2, emitted1⟩ :=
    flat_data (states 1) (states 2) (q 1) (out 1)
      (cells 1 (by decide)) (flow 1 (by decide))
  have first : q 0 = 5 ∧ (states 1).low = 0 ∧ (states 1).high = 0 := by omega
  exact ⟨first.1, by omega, first.2.1, first.2.2, by omega, by omega⟩

structure ZeroModeIncomingHistoryAt
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat) : Prop where
  retained : ActualWPrefixAt t L W U K J d e g h p u v w parity bits
  incoming : ActualWFlatIncomingAt t J z w
  time : 110 ≤ t
  initial_mode : bits.sigma.val = 0 ∧ bits.tau.val = 0 ∧ bits.xi.val = 0
  p_actual : pRef =
    (controlAt J (witnessWords L W U K J d e g h p u v w) 9).p.high
  g_actual : gRef =
    (controlAt J (witnessWords L W U K J d e g h p u v w) 9).g.high
  control_bits : pRef ≤ 1 ∧ gRef ≤ 1
  width : R + 1 = J
  room : 46 ≤ R
  y_canonical : Canonical (orbit 196 (t - 11)) y J
  x_canonical : Canonical (orbit 196 (t - 12)) x J
  r_canonical : Canonical (orbit 196 (t - 13)) r R
  s_canonical : Canonical (orbit 196 (t - 14)) s R
  y_step : step (orbit 196 (t - 11)) = orbit 196 (t - 10)
  x_step : step (orbit 196 (t - 12)) = orbit 196 (t - 11)
  r_step : step (orbit 196 (t - 13)) = orbit 196 (t - 12)
  s_step : step (orbit 196 (t - 14)) = orbit 196 (t - 13)
  y_map : SameIncomingDigits y z J J
  x_map : SameIncomingDigits x y J J
  r_map : SameIncomingDigits r x R J
  s_map : SameIncomingDigits s r R R
  y_ending : carry (columnSum y J) J = 0
  x_ending : carry (columnSum x J) J = 0
  r_ending : carry (columnSum r R) R = 1
  s_ending : carry (columnSum s R) R = 0
  w_word : ZeroModeWWord pRef gRef (columnSum w J)
  z_word : ZeroModeZWord pRef gRef (columnSum z J)
  y_word : ZeroModeYWord pRef gRef (columnSum y J)
  x_word : ZeroModeXWord pRef gRef (columnSum x J)
  z_cuts : carry (columnSum z J) 9 = 0 ∧
    carry (columnSum z J) (J - 9) = 1 ∧
    carry (columnSum z J) 10 = 1 ∧
    carry (columnSum z J) (J - 10) = 1 - gRef
  y_cuts : carry (columnSum y J) 9 = 0 ∧
    carry (columnSum y J) (J - 9) = 1 ∧
    carry (columnSum y J) 10 = 1 ∧
    carry (columnSum y J) (J - 10) = (pRef + gRef) % 2
  x_cuts : carry (columnSum x J) 9 = 1 ∧
    carry (columnSum x J) (J - 9) = 0 ∧
    carry (columnSum x J) 10 = 0 ∧
    carry (columnSum x J) (J - 10) = 1 - (pRef + gRef) / 2
  r_core : ZeroModeRCore (actualState R (columnSum r R)) (columnSum r R)
  r_tenth : columnSum r R 9 + 2 =
    columnSum x J 9 + 9 * carry (columnSum r R) (R - 9)
  r_next_low : carry (columnSum r R) 10 = carry (columnSum r R) (R - 9)
  r_next_reflected : carry (columnSum r R) (R - 10) ≤ 1
  s_head : columnSum s R 0 = 5
  s_second : columnSum s R 1 = 9
  s_cuts : carry (columnSum s R) 1 = 0 ∧
    carry (columnSum s R) (R - 1) = 0 ∧
    carry (columnSum s R) 2 = 0 ∧
    carry (columnSum s R) (R - 2) = 0
  tenth_modes :
    (pRef + gRef ≤ 1 → columnSum y J 9 = 16 ∧ columnSum x J 9 = 7) ∧
    (pRef = 1 → gRef = 1 → columnSum y J 9 = 17 ∧ columnSum x J 9 = 8)

/-- All four older rows are supplied by the SAME actual orbit. The
remaining tenth coefficient has both values7/8, correlated with the
original completed-alias P/G reflected bits. -/
theorem actual_zero_mode_history
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (ht : 110 ≤ t) (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w) :
    ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
    ActualWFlatIncomingAt t J z w ∧
    ∃ (y x r s : Nat → Nat) (R pRef gRef : Nat),
      ZeroModeIncomingHistoryAt t L W U K J R d e g h p u v w z y x r s
        parity bits pRef gRef := by
  obtain ⟨same, sameIncoming, sigma, tau, xi, pRef, gRef,
    pActual, gActual, pBit, gBit, wWord, zWord,
    zLow9, zRef9, zLow10, zRef10⟩ :=
    actual_zero_w_z_tenth t L W U K J d e g h p u v w z
      ht parity bits given incoming
  have width : 47 ≤ J := given.original.late_width
  obtain ⟨y, YJ, yCan, yMap, yWidths, yRoom, yOrigin, yNine⟩ :=
    actual_previous_nine_context (t - 10) J z (by omega)
      incoming.canonical (by omega)
  have yTime : t - 10 - 1 = t - 11 := by omega
  rw [yTime] at yCan
  have flatY : carry (columnSum y YJ) YJ = 0 ∧ J = YJ := by
    rcases yMap.digits with flat | growing
    · exact ⟨flat.1, flat.2.1⟩
    · have originGrowing : actualState YJ (columnSum y YJ) 0 = initial 1 := by
        simpa only [growing.1] using yOrigin
      exact (growing_small_second_impossible
        (actualState YJ (columnSum y YJ)) (columnSum y YJ) (columnSum z J)
        originGrowing yNine (by have := zWord.1; omega)
        (by have := zWord.1; omega)
        (by have := zWord.1; have := zWord.2.1; omega)).elim
  obtain ⟨yEnding, yWidth⟩ := flatY
  subst YJ
  have yFlatOrigin : actualState J (columnSum y J) 0 = initial 0 := by
    simpa only [yEnding] using yOrigin
  have yCells := same_incoming_ten_cells (orbit 196 (t - 11)) J J y z
    yCan yMap (by omega) (by omega)
  have yResult := flat_zero_z_source pRef gRef pBit gBit
    (actualState J (columnSum y J)) (columnSum y J) (columnSum z J)
    yFlatOrigin yCells zWord
  have yWord := yResult.1
  obtain ⟨x, XJ, xCan, xMap, xWidths, xRoom, xOrigin, xNine⟩ :=
    actual_previous_nine_context (t - 11) J y (by omega) yCan (by omega)
  have xTime : t - 11 - 1 = t - 12 := by omega
  rw [xTime] at xCan
  have flatX : carry (columnSum x XJ) XJ = 0 ∧ J = XJ := by
    rcases xMap.digits with flat | growing
    · exact ⟨flat.1, flat.2.1⟩
    · have originGrowing : actualState XJ (columnSum x XJ) 0 = initial 1 := by
        simpa only [growing.1] using xOrigin
      exact (growing_small_second_impossible
        (actualState XJ (columnSum x XJ)) (columnSum x XJ) (columnSum y J)
        originGrowing xNine (by have := yWord.1; omega)
        (by have := yWord.1; omega)
        (by have := yWord.1; have := yWord.2.1; omega)).elim
  obtain ⟨xEnding, xWidth⟩ := flatX
  subst XJ
  have xFlatOrigin : actualState J (columnSum x J) 0 = initial 0 := by
    simpa only [xEnding] using xOrigin
  have xCells := same_incoming_ten_cells (orbit 196 (t - 12)) J J x y
    xCan xMap (by omega) (by omega)
  have xFirst := flat_zero_y_first pRef gRef
    (actualState J (columnSum x J)) (columnSum x J) (columnSum y J)
    xFlatOrigin xCells yWord
  have fourthLower : 7 ≤ columnSum x J 3 :=
    (actual_one_ten_high_fourth (t - 12) J x (by omega) xCan
      (by omega) xFirst.1 xFirst.2.1).1 xFirst.2.2.1
  have xResult := flat_zero_y_source pRef gRef pBit gBit
    (actualState J (columnSum x J)) (columnSum x J) (columnSum y J)
    xFlatOrigin xCells yWord fourthLower
  obtain ⟨r, R, rCan, rMap, rWidths, rRoom, rOrigin, rNine⟩ :=
    actual_previous_nine_context (t - 12) J x (by omega) xCan (by omega)
  have rTime : t - 12 - 1 = t - 13 := by omega
  rw [rTime] at rCan
  have growingR : carry (columnSum r R) R = 1 ∧ R + 1 = J := by
    rcases rMap.digits with flat | growing
    · have originFlat : actualState R (columnSum r R) 0 = initial 0 := by
        simpa only [flat.1] using rOrigin
      exact (flat_head_one_impossible (actualState R (columnSum r R))
        (columnSum r R) (columnSum x J) originFlat rNine xFirst.1).elim
    · exact ⟨growing.1, growing.2.1.symm⟩
  have rFullRoom : 46 ≤ R := by omega
  have rGrowingOrigin : actualState R (columnSum r R) 0 = initial 1 := by
    simpa only [growingR.1] using rOrigin
  have rCells := same_incoming_ten_cells (orbit 196 (t - 13)) R J r x
    rCan rMap (by omega) (by omega)
  have rResult := growing_zero_x_prunes
    (actualState R (columnSum r R)) (columnSum r R) (columnSum x J)
    rGrowingOrigin rCells xResult.1
  have xTail := xResult.2 rResult.1
  have xWord : ZeroModeXWord pRef gRef (columnSum x J) := by
    rcases xResult.1 with ⟨x0, x1, x2, x3, x4, x5, arms⟩
    rcases arms with nine | fourteen
    · exact ⟨x0, x1, x2, x3, x4, x5, nine.1,
        nine.2.1, nine.2.2, xTail.1⟩
    · have xSix := rResult.1
      omega
  have rCore := rResult.2
  have lowBit : (actualState R (columnSum r R) 9).low ≤ 1 :=
    rMap.carry_bounds 9 (by omega)
  have highBit : (actualState R (columnSum r R) 9).high ≤ 1 :=
    rMap.carry_bounds (R - 9) (by omega)
  have rNinthGrowing : (actualState R (columnSum r R) 9).overflow = 1 := by
    change carry (columnSum r R) R = 1
    exact growingR.1
  have tenthRange : 7 ≤ columnSum x J 9 ∧ columnSum x J 9 ≤ 8 := by
    have actualTenth := xTail.1
    omega
  have tenthBalance := growing_tenth_balance
    (actualState R (columnSum r R) 9)
    (actualState R (columnSum r R) 10)
    (columnSum r R 9) (columnSum x J 9)
    (rCells 9 (by decide)) rNinthGrowing lowBit highBit rCore.delay9 tenthRange
  obtain ⟨s, SR, sCan, sMap, sWidths, sRoom, sOrigin, sNine⟩ :=
    actual_previous_nine_context (t - 13) R r (by omega) rCan (by omega)
  have sTime : t - 13 - 1 = t - 14 := by omega
  rw [sTime] at sCan
  have sFullRoom : 45 ≤ SR := by omega
  have sCells := same_incoming_ten_cells (orbit 196 (t - 14)) SR R s r
    sCan sMap (by omega) (by omega)
  have flatS : carry (columnSum s SR) SR = 0 ∧ R = SR := by
    rcases sMap.digits with flat | growing
    · exact ⟨flat.1, flat.2.1⟩
    · have originGrowing : actualState SR (columnSum s SR) 0 = initial 1 := by
        simpa only [growing.1] using sOrigin
      exact (growing_ten_eighteen_impossible
        (actualState SR (columnSum s SR)) (columnSum s SR) (columnSum r R)
        originGrowing sCells rCore.head rCore.second).elim
  obtain ⟨sEnding, sWidth⟩ := flatS
  subst SR
  have sFlatOrigin : actualState R (columnSum s R) 0 = initial 0 := by
    simpa only [sEnding] using sOrigin
  have sResult := flat_ten_eighteen_source
    (actualState R (columnSum s R)) (columnSum s R) (columnSum r R)
    sFlatOrigin sCells rCore.head rCore.second
  have yEdge : step (orbit 196 (t - 11)) = orbit 196 (t - 10) := by
    calc
      step (orbit 196 (t - 11)) = orbit 196 (t - 11 + 1) := rfl
      _ = orbit 196 (t - 10) := congrArg (orbit 196) (by omega)
  have xEdge : step (orbit 196 (t - 12)) = orbit 196 (t - 11) := by
    calc
      step (orbit 196 (t - 12)) = orbit 196 (t - 12 + 1) := rfl
      _ = orbit 196 (t - 11) := congrArg (orbit 196) (by omega)
  have rEdge : step (orbit 196 (t - 13)) = orbit 196 (t - 12) := by
    calc
      step (orbit 196 (t - 13)) = orbit 196 (t - 13 + 1) := rfl
      _ = orbit 196 (t - 12) := congrArg (orbit 196) (by omega)
  have sEdge : step (orbit 196 (t - 14)) = orbit 196 (t - 13) := by
    calc
      step (orbit 196 (t - 14)) = orbit 196 (t - 13 + 1) := rfl
      _ = orbit 196 (t - 13) := congrArg (orbit 196) (by omega)
  refine ⟨given, incoming, y, x, r, s, R, pRef, gRef, ?_⟩
  exact
    { retained := given
      incoming := incoming
      time := ht
      initial_mode := ⟨sigma, tau, xi⟩
      p_actual := pActual
      g_actual := gActual
      control_bits := ⟨pBit, gBit⟩
      width := growingR.2
      room := rFullRoom
      y_canonical := yCan
      x_canonical := xCan
      r_canonical := rCan
      s_canonical := sCan
      y_step := yEdge
      x_step := xEdge
      r_step := rEdge
      s_step := sEdge
      y_map := yMap
      x_map := xMap
      r_map := rMap
      s_map := sMap
      y_ending := yEnding
      x_ending := xEnding
      r_ending := growingR.1
      s_ending := sEnding
      w_word := wWord
      z_word := zWord
      y_word := yWord
      x_word := xWord
      z_cuts := ⟨zLow9, zRef9, zLow10, zRef10⟩
      y_cuts := yResult.2
      x_cuts := xTail.2
      r_core := rCore
      r_tenth := tenthBalance.1
      r_next_low := tenthBalance.2
      r_next_reflected := rMap.carry_bounds (R - 10) (by omega)
      s_head := sResult.1
      s_second := sResult.2.1
      s_cuts := sResult.2.2
      tenth_modes := by
        have y9 := yWord.2.2.2.2.2.2.2.2.2
        have x9 := xTail.1
        constructor
        · intro atMostOne
          constructor <;> omega
        · intro bothP bothG
          constructor <;> omega }

open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.KFourJointPhaseElevenTransport

/-- The original27 caller and its complete selected InitialModes result
stay first. The same conditional alias callback, original selected i,
and second odd occurrence are retained; only actual predecessor data are
added. No full K4 or terminal exclusion follows from this statement. -/
theorem actual_original16_zero_mode_history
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
              bits.sigma.val = 0 ∧ bits.tau.val = 0 ∧ bits.xi.val = 0 ∧
              ∃ (y x r s : Nat → Nat) (R pRef gRef : Nat),
                ZeroModeIncomingHistoryAt t L W U K J R
                  d e g h p u v w z y x r s parity bits pRef gRef) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_w_initial_zero_modes t L d ht hcan hfirst hpal W e g
        hzero hlow hg hcarry hlater hentry h p U K history terminal third
        previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard, boundary,
    forbiddenMode, anotherOdd, sigma, tau, xi⟩ := branches parity alias
  obtain ⟨samePrefix, sameIncoming, y, x, r, s, R, pRef, gRef, actualHistory⟩ :=
    actual_zero_mode_history t L W U K J d e g h p u v w z
      ht parity bits suppliedPrefix incoming
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming, inside, odd,
    portsDiffer, suffixGuard, boundary, forbiddenMode, anotherOdd,
    sigma, tau, xi, y, x, r, s, R, pRef, gRef, actualHistory⟩

end Direct196Nongrowth.KFourCompletedWZeroModeHistory
