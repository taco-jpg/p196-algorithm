import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceActual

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
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry
open Direct196Nongrowth.KFourUnitFourPreviousImageActual
open Direct196Nongrowth.KFourUnitFourEarlierImageCore

open Direct196Nongrowth.KFourUnitFourEarlierImageActual
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourEarlierHighActual

set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.KFourUnitFourZeroThirdSelectorActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore

open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore


open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetActual
open Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore

open Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceActual

example (S Q Z Y : Nat → Nat) (i : Nat) : Nat :=
  forwardPotential S Q Z Y i

example (S P Q Z Y : Nat → Nat) (K i : Nat) : Nat :=
  backwardPotential S P Q Z Y K i

example (f : Nat → Nat) (a n : Nat) : Nat :=
  intervalSum f a n

example
    (S P Q Z Y A : Nat → Nat) (K i : Nat)
    (h : EarlierBandEquation S P Q Z Y A K i) :
    A i + 10 * (forwardPotential S Q Z Y (i + 1) +
      backwardPotential S P Q Z Y K i) =
      16 * (S i + S (i - 1)) + forwardPotential S Q Z Y i +
        backwardPotential S P Q Z Y K (i + 1) :=
  compressed_balance S P Q Z Y A K i h

example
    (S P Q Z Y A : Nat → Nat) (K i : Nat)
    (hS : Admissible K S) (hRows : FourStepRows P Q Z Y A K)
    (hi : i ≤ K) :
    forwardPotential S Q Z Y i ≤ 23 ∧
      backwardPotential S P Q Z Y K i ≤ 31 :=
  potentials_bounded S P Q Z Y A K i hS hRows hi

example
    (S P Q Z Y A : Nat → Nat) (K a n : Nat)
    (h : ∀ r, r < n → EarlierBandEquation S P Q Z Y A K (a + r)) :
    intervalSum A a n +
        9 * intervalSum (fun i =>
          forwardPotential S Q Z Y i + backwardPotential S P Q Z Y K i) a n +
        10 * forwardPotential S Q Z Y (a + n) +
        backwardPotential S P Q Z Y K a =
      intervalSum (fun i => 16 * (S i + S (i - 1))) a n +
        10 * forwardPotential S Q Z Y a +
        backwardPotential S P Q Z Y K (a + n) :=
  telescoping_balance S P Q Z Y A K a n h

example (S P Q Z Y A : Nat → Nat) (K n : Nat) : Prop :=
  PostResetBalance S P Q Z Y A K n

example (S P Q Z Y : Nat → Nat) (K n : Nat) : Prop :=
  NineBandConstraint S P Q Z Y K n

example
    (S P Q Z Y A : Nat → Nat) (K n : Nat)
    (hS : Admissible K S) (hRows : FourStepRows P Q Z Y A K)
    (h3 : carry S 3 = 1) (h4 : carry S 4 = 0)
    (hEnd : 4 + n ≤ K)
    (h : ∀ r, r < n → EarlierBandEquation S P Q Z Y A K (4 + r)) :
    PostResetBalance S P Q Z Y A K n :=
  post_reset_interval_balance S P Q Z Y A K n hS hRows h3 h4 hEnd h

example
    (S P Q Z Y A : Nat → Nat) (K n : Nat)
    (h : PostResetBalance S P Q Z Y A K n)
    (hNine : ∀ r, r < n → A (4 + r) = 9) :
    NineBandConstraint S P Q Z Y K n :=
  post_reset_nine_band S P Q Z Y A K n h hNine

example (t J K j : Nat) (v Q Z Y A : Nat → Nat) : Prop :=
  GenuineZeroThirdBalancedReset t J K j v Q Z Y A

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  SameRetainedZeroThirdBandBalance t L W U V R M e g b x z y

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
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
    SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdBandBalance t L W U V R M e g b x z y :=
  same_supplied_zero_third_band_balance t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore.forwardPotential
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore.backwardPotential
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore.intervalSum
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore.compressed_balance
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore.potentials_bounded
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore.telescoping_balance
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore.PostResetBalance
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore.NineBandConstraint
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore.post_reset_interval_balance
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore.post_reset_nine_band
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceActual.GenuineZeroThirdBalancedReset
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceActual.SameRetainedZeroThirdBandBalance
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceActual.same_supplied_zero_third_band_balance
