import P196.Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourReflectedMinimumCore
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourGrowingNineHighObstruction
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBoundaryTerminalCore

open Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderCore

set_option autoImplicit false
set_option Elab.async false

example
    (P Q Z Y A B G E : Nat → Nat) (K V U i : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E V U) (hRoom : i + 1 + 1 < V)
    (hD : RetainedDeparture A B G E V U i)
    (hZero : E i = 0 → ZeroNext A B G E V U i)
    (hTwo : E i = 2 → TwoFollowing A B G E V U i)
    (hi0 : 0 < i) (hQRoom : i + 1 < K)
    (hCut : Q01DepartureCut Q Z Y K i)
    (hCurrent : Q i = 9) (hNext : Q (i + 1) = 9) :
    Q01SurvivingCut Q Z Y A B G E K V U i := by
  exact q01_after_two_nines P Q Z Y A B G E K V U i hRows hC hRoom hD hZero hTwo hi0 hQRoom hCut hCurrent hNext

example
    (P Q Z Y A B G E : Nat → Nat) (K V U m i : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hRoom : i + 1 + 1 < V)
    (hD : RetainedDeparture A B G E V U i)
    (hZero : E i = 0 → ZeroNext A B G E V U i)
    (hTwo : E i = 2 → TwoFollowing A B G E V U i)
    (hi0 : 0 < i) (hCut : Q01DepartureCut Q Z Y K i) :
    m ≤ i + 2 := by
  exact q01_minimum_at_most_two_after P Q Z Y A B G E K V U m i hRows hFirst hC hRoom hD hZero hTwo hi0 hCut

example (Q Z Y : Nat → Nat) (K i : Nat) : Prop :=
  Q01DepartureCut Q Z Y K i

example (Q Z Y A B G E : Nat → Nat) (K V U i : Nat) : Prop :=
  Q01SurvivingCut Q Z Y A B G E K V U i

#print axioms q01_after_two_nines
#print axioms q01_minimum_at_most_two_after
#print axioms Q01DepartureCut
#print axioms Q01SurvivingCut

