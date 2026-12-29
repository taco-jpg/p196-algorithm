import P196.Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow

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
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourUnitFourMiddleTerminalCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow

set_option autoImplicit false

/- Full unspecialized interfaces of this additive boundary increment.
   SOURCE_ONLY_UNCOMPILED; this file has not been executed. -/

example
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4) : Q 3 % 2 = 1 := by
  exact first_high_at_four_previous_odd P Q Z Y A K hRows hFirst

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
    (((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4)) := by
  exact same_supplied_zero_third_boundary_split t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

example
    (E : Nat → Nat) (L i : Nat)
    (hLow : LowWordContext E L) (hRoom : i + 1 < L)
    (hCut : TripleLowCut E L i)
    (hFive : E i = 5) (hThirteen : E (i + 1) = 13) :
    backCarry E L (i + 2) = 0 ∧
      row1 E L (i + 1) = 6 ∧ row2 E L (i + 1) ≤ 14 := by
  exact terminal_five_thirteen_reflected_zero E L i hLow hRoom hCut hFive hThirteen

example
    (E : Nat → Nat) (L i : Nat)
    (hLow : LowWordContext E L) (hRoom : i + 2 < L)
    (hCut : TripleLowCut E L i)
    (hFive : E i = 5) (hFourteen : E (i + 1) = 14) :
    10 < E (i + 2) := by
  exact terminal_five_fourteen_next_gt_ten E L i hLow hRoom hCut hFive hFourteen

example
    (A B G E : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hRoom : 5 < V)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hA10 : A 4 = 10)
    (hE5 : E 3 = 5) (hE14 : E 4 = 14)
    (hTriple : TripleLowCut E (U + 1) 3)
    (hBBack : backCarry B U 4 = 0) : False := by
  exact zero_third_boundary_fourteen_impossible A B G E V U hC hRoom hIncoming hNine hA7 hA10 hE5 hE14 hTriple hBBack

example
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1) (hK : 5 ≤ K)
    (hYLow : carry Y 3 = 0) (hYBack : backCarry Y (K + 1) 3 = 1)
    (hZLow : carry Z 3 = 1) (hZBack : backCarry Z (K + 1) 3 = 0)
    (hQLow : carry Q 3 = 0)
    (hIncoming : IncomingNineCut A V 3) (hA7 : A 3 = 7)
    (hQ15 : Q 3 = 15) (hBBack : backCarry B U 4 = 0)
    (hNine : NineCut B G U 3)
    (hTriple : TripleLowCut E (U + 1) 3) (hE5 : E 3 = 5) :
    (Q 4 = 1 ∨ Q 4 = 10) ∧ Z 4 = 7 ∧
      ((Y 4 = 14 ∧ A 4 = 10 ∧ B 4 = 8 ∧ G 4 = 17 ∧ E 4 = 13 ∧
        backCarry Z (K + 1) 5 = 0 ∧ backCarry Y (K + 1) 5 = 1 ∧
        backCarry E (U + 1) 5 = 0) ∨
       (Y 4 = 15 ∧ A 4 = 11 ∧ B 4 = 9 ∧ G 4 = 9 ∧ (E 4 = 4 ∨ E 4 = 5) ∧
        backCarry Z (K + 1) 5 = 1 ∧ backCarry Y (K + 1) 5 = 0)) := by
  exact zero_third_upper_boundary_final_low P Q Z Y A B G E K V U hRows hC hVK hK hYLow hYBack hZLow hZBack hQLow hIncoming hA7 hQ15 hBBack hNine hTriple hE5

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
    ((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0))) := by
  exact same_supplied_zero_third_final_low_boundary t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms first_high_at_four_previous_odd
#print axioms same_supplied_zero_third_boundary_split
#print axioms terminal_five_thirteen_reflected_zero
#print axioms terminal_five_fourteen_next_gt_ten
#print axioms zero_third_boundary_fourteen_impossible
#print axioms zero_third_upper_boundary_final_low
#print axioms same_supplied_zero_third_final_low_boundary
