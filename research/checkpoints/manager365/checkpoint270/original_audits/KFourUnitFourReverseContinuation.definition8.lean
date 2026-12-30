import P196.Direct196Nongrowth.KFourUnitFourReverseContinuation

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourExitSix
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExits
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

open Direct196Nongrowth.KFourUnitFourSmallCouplings
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

open Direct196Nongrowth.KFourUnitFourReverseNormalForm
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore
open Direct196Nongrowth.KFourUnitFourReverseContinuation

set_option autoImplicit false
set_option Elab.async false

example (A B G E Y Z : Nat → Nat) (V U : Nat)
    (H : ReverseContinuedIncomingInteriorRestriction A B G E Y Z V U) :
  InitialIncomingPorts Y Z V ∧
  (∀ i, i < V →
    A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
      20 * (carry Z (i + 1) + backCarry Z V i) =
      4 * Z i + carry Y i + backCarry Y V (i + 1) +
        2 * carry Z i + 2 * backCarry Z V (i + 1)) ∧
  ∃ j k, 3 ≤ j ∧ j < U ∧ 2 * j + 2 ≤ U ∧
    (∀ i, 2 ≤ i → i < j → B i = 9) ∧
    (∀ i, 2 ≤ i → i < j → E i = 0) ∧
    NineCut B G U j ∧ NineExit B G E U j ∧
    j + 1 ≤ k ∧ k < U + 1 ∧ 2 * k < U + 1 ∧ 10 ≤ E k ∧
    (∀ i, 3 ≤ i → i < j → A i = 9 ∧ IncomingNineCut A V i) ∧
    IncomingNineCut A V j ∧
    4 ≤ A j ∧ A j ≤ 8 ∧ carry A (j + 1) = 0 ∧ B j = A j + 10 ∧
    E j + 9 = 2 * A j + backCarry B U (j + 1) ∧
    E j = 2 * A j + backCarry B U (j + 1) - 9 ∧
    TripleLowCut E (U + 1) j ∧
    (∀ i, 2 ≤ i → i < j → row1 E (U + 1) i ≤ 1 ∧ row2 E (U + 1) i ≤ 3) ∧
    Direct196Nongrowth.TripleLowGuard
      (2 * A j + backCarry B U (j + 1) - 9)
      (carry E (U - j)) (carry (row1 E (U + 1)) (U - j))
      (carry (row2 E (U + 1)) (U - j)) ∧
    E j ≠ 6 ∧ ¬ (A j = 7 ∧ backCarry B U (j + 1) = 1) ∧
    (E j = 4 → FourLowerNext A B G E V U j) ∧
    (E j = 0 → ZeroNext A B G E V U j ∧
      (E (j + 1) = 0 →
        ∃ m, j + 1 + 1 ≤ m ∧ m < k ∧ ReverseNineCut A B G V U m ∧
          ReverseDeparture A B G E V U m ∧
          (∀ i, j + 1 + 1 ≤ i → i < m →
            A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧
              ReverseNineCut A B G V U i))) ∧
    (E j = 1 → OneFollowing A B G E V U j) ∧
    (E j = 2 → TwoFollowing A B G E V U j) ∧
    (E j = 3 → ThreeFollowing A B G E V U j) ∧
    (E j = 0 → E (j + 1) = 0) ∧
    (E j = 0 →
      ∃ m, j + 1 + 1 ≤ m ∧ m < k ∧
        ReverseContinuationForm A B G E V U m k ∧
        (∀ i, 2 ≤ i → i < m → E i = 0) ∧
        (∀ i, j + 1 + 1 ≤ i → i < m →
          A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧
            ReverseNineCut A B G V U i))
 := by
  exact H

#print axioms Direct196Nongrowth.KFourUnitFourReverseContinuation.ReverseContinuedIncomingInteriorRestriction
