import P196.Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActual

namespace Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActualAudit

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourEarlierImageCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActual

set_option autoImplicit false
set_option Elab.async false

example (t R : Nat) (z w : Nat → Nat) (K : Nat)
    (v : Nat → Nat) (J : Nat) :
    ProjectedEarlierRowsRetained t R z w K v J ↔
    (Canonical (orbit 196 (t - 9)) w K ∧
  step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
  SameIncomingDigits w z K R ∧ PreviousPrefixCases w z K R ∧
  carry (columnSum w K) K = 1 ∧ columnSum z R 2 = 9 ∧
  Canonical (orbit 196 (t - 10)) v J ∧
  step (orbit 196 (t - 10)) = orbit 196 (t - 9) ∧
  SameIncomingDigits v w J K ∧ EarlierPrefix v w J K ∧
  CoupledEarlierThird v w z J K R ∧
  (∃ i, 3 ≤ i ∧ i < J ∧ 2 * i < J ∧ 10 ≤ columnSum v J i) ∧
  ¬ Palindrome (orbit 196 (t - 9)) ∧
  ¬ Palindrome (orbit 196 (t - 10))) := by
  rfl

example (A B G E Y Z : Nat → Nat) (V U j k : Nat) :
    ProjectedDepartureAt A B G E Y Z V U j k ↔
    (3 ≤ j ∧ j < U ∧ 2 * j + 2 ≤ U ∧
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
            ReverseNineCut A B G V U i))) := by
  rfl

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    SameProjectedZeroThirdExclusion t L W U V R M e g b x z y ↔
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    ProjectedEarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    ProjectedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 → m ≤ j →
    ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9)) := by
  rfl

example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    SameProjectedZeroThirdExclusion t L W U V R M e g b x z y := by
  exact same_supplied_zero_third_exclusion
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms ProjectedEarlierRowsRetained
#print axioms ProjectedDepartureAt
#print axioms SameProjectedZeroThirdExclusion
#print axioms same_supplied_zero_third_exclusion

end Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActualAudit
