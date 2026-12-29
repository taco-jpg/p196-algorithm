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

/- Newly assembled complete audit: all13 old examples remain literal,
   followed by the7 new unspecialized applications. SOURCE_ONLY_UNCOMPILED. -/

-- Literal applications from audit/UpperNineFull2.lean; 5b77f02a4ab1a479ac35094acb641db8824739d1
example
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1) (hK : 5 ≤ K)
    (hYLow : carry Y 3 = 0) (hYBack : backCarry Y (K + 1) 3 = 1)
    (hZLow : carry Z 3 = 1) (hZBack : backCarry Z (K + 1) 3 = 0)
    (hQLow : carry Q 3 = 0)
    (hALow : carry A 3 = 1) (hA7 : A 3 = 7)
    (hQ15 : Q 3 = 15) (hQ9 : Q 4 = 9)
    (hBBack : backCarry B U 4 = 0) : False :=
  @Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.zero_third_upper_nine_impossible P Q Z Y A B G E K V U hRows hC hVK hK hYLow hYBack hZLow hZBack hQLow hALow hA7 hQ15 hQ9 hBBack

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.zero_third_upper_nine_impossible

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
    ((((((columnSum e L 1 = 1 →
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
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4)) :=
  @Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.same_supplied_zero_third_upper_nine t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.same_supplied_zero_third_upper_nine

-- Literal applications from audit/UpperNineImported2.lean; 5b68273829ef6a19115084a56d302a3c882f2dfb
example
    (q z : Nat → Nat) (K a : Nat)
    (hQ : Admissible K q) (hZ : Admissible (K + 1) z)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns q K i = z i)
    (ha0 : 0 < a) (ha : a ≤ K)
    (hCut : Direct196Nongrowth.KFourGrowingNineLowObstruction.GrowingNineLowCut q z K a) : False :=
  @Direct196Nongrowth.KFourGrowingNineLowObstruction.growing_nine_low_cut_impossible q z K a hQ hZ hGrow hMap ha0 ha hCut

#print axioms Direct196Nongrowth.KFourGrowingNineLowObstruction.growing_nine_low_cut_impossible

example
    (P Q Z Y A : Nat → Nat) (K a m i j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m)
    (hi : i < m) (hOdd : Q i % 2 = 1)
    (hij : i < j) (hjm : j < m) :
    Q j = 9 :=
  @Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_odd_locks_suffix P Q Z Y A K a m i j hR hFirst hi hOdd hij hjm

#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_odd_locks_suffix

-- Literal applications from audit/InitialSixFull2.lean; bc8d2464e51810972479c51e93798e6c74c50ffa
example
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hK : 5 ≤ K)
    (hQ2 : Q 2 = 0) (hQLow : carry Q 3 = 0)
    (hQB2 : backCarry Q K 2 = 0)
    (hZLow : carry Z 3 = 1) (hZBack : backCarry Z (K + 1) 3 = 0)
    (hYLow : carry Y 3 = 0) (hYBack : backCarry Y (K + 1) 3 = 1) :
    A 3 ≠ 6 :=
  @Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.zero_third_entry_ne_six P Q Z Y A K hRows hK hQ2 hQLow hQB2 hZLow hZBack hYLow hYBack

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.zero_third_entry_ne_six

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
    (((((columnSum e L 1 = 1 →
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
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4)) :=
  @Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.same_supplied_zero_third_initial_six t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.same_supplied_zero_third_initial_six

-- Literal applications from audit/OriginalDefinition1.lean; 10795cb8a03321327d909a46f69c65022ab4f873
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y ↔
  (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          (columnSum w K 2 = 0 → j < m →
            columnSum w K j % 2 = 1 →
            carry (columnSum w K) (j + 1) = 0 →
            carry (columnSum w K) (K - (j + 1)) = 0 →
            m ≤ j + 12))) := Iff.rfl

#print axioms OriginalZeroThirdFinalLow

-- Literal applications from audit/OriginalFull4.lean; 6d0bfd9b782beebfc1904dea3cfdd4ed79885505
example
    (t L W : Nat) (d e g : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g) :
    LowWordContext (columnSum e L) L :=
  actual_final_low_context t L W d e g hF

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.actual_final_low_context

example
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBefore : j < m) (hOdd : Q j % 2 = 1)
    (hLow : carry Q (j + 1) = 0)
    (hBack : carry Q (K - (j + 1)) = 0) :
    ∀ i, j + 4 ≤ i → i + 2 < m → A i = 18 :=
  odd_zero_ports_force_eighteen_band P Q Z Y A K m j hRows hFirst hBefore hOdd hLow hBack

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.odd_zero_ports_force_eighteen_band

example
    (P Q Z Y A B G E : Nat → Nat) (K V U m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hBefore : j < m) (hOdd : Q j % 2 = 1)
    (hLow : carry Q (j + 1) = 0)
    (hBack : carry Q (K - (j + 1)) = 0) : m ≤ j + 12 :=
  odd_zero_ports_terminal_gap P Q Z Y A B G E K V U m j hRows hFirst hC hVK hBefore hOdd hLow hBack

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.odd_zero_ports_terminal_gap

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
    ((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y :=
  same_supplied_zero_third_final_low t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.same_supplied_zero_third_final_low


-- Literal applications from audit/OriginalImportedContracts2.lean; e2272224a6b279b0e8e6bac625cf9515bb3ea8d7
example
    (P Q Z Y A : Nat → Nat) (K a m i j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m)
    (hi : i < m) (hOdd : Q i % 2 = 1)
    (hij : i < j) (hjm : j < m) :
    Q j = 9 :=
  Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_odd_locks_suffix P Q Z Y A K a m i j hR hFirst hi hOdd hij hjm

#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_odd_locks_suffix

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
    (((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y :=
  Direct196Nongrowth.KFourUnitFourEarlierHighActual.same_supplied_earlier_high t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourEarlierHighActual.same_supplied_earlier_high


-- Literal applications from audits/FullBoundaryIncrement.lean; 973206935c4e31bfa5560b5ebd57b866fa35ccdb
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


-- New full next-terminal increment; all old examples above are literal.
example
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1) (hK : 5 ≤ K)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hTriple : TripleLowCut E (U + 1) 3) (hE5 : E 3 = 5)
    (hProfile : (Q 4 = 1 ∨ Q 4 = 10) ∧ Z 4 = 7 ∧
      ((Y 4 = 14 ∧ A 4 = 10 ∧ B 4 = 8 ∧ G 4 = 17 ∧ E 4 = 13 ∧
        backCarry Z (K + 1) 5 = 0 ∧ backCarry Y (K + 1) 5 = 1 ∧
        backCarry E (U + 1) 5 = 0) ∨
       (Y 4 = 15 ∧ A 4 = 11 ∧ B 4 = 9 ∧ G 4 = 9 ∧ (E 4 = 4 ∨ E 4 = 5) ∧
        backCarry Z (K + 1) 5 = 1 ∧ backCarry Y (K + 1) 5 = 0))) :
    (A 4 = 10 → UpperTenNext G E (U + 1)) ∧
    (A 4 = 11 → UpperElevenNext A E (U + 1)) := by
  exact zero_third_upper_boundary_next_terminal P Q Z Y A B G E K V U hRows hC hVK hK hIncoming hNine hA7 hBBack hTriple hE5 hProfile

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
    (((((((((columnSum e L 1 = 1 →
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
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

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
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1))) := by
  exact same_supplied_zero_third_next_terminal t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

example (G E : Nat → Nat) (L : Nat) :
    (UpperTenNext G E L ↔
      (((G 5 = 1 ∧ E 5 = 9) ∨
   (G 5 = 9 ∧ (E 5 = 7 ∨ E 5 = 8)) ∨
   (G 5 = 10 ∧ E 5 = 9)) ∧
  (E 5 = 7 →
    backCarry E L 6 = 1 ∧ row1 E L 5 = 16 ∧
    row2 E L 5 = 12 + backCarry (row1 E L) L 6 ∧
    row3 E L 5 = 5 + 2 * backCarry (row1 E L) L 6 +
      backCarry (row2 E L) L 6) ∧
  (E 5 = 8 →
    backCarry E L 6 = 0 ∧ backCarry (row1 E L) L 6 = 0 ∧
    backCarry (row2 E L) L 6 = 0 ∧
    row1 E L 5 = 17 ∧ row2 E L 5 = 14 ∧ row3 E L 5 = 9) ∧
  (E 5 = 9 →
    backCarry E L 6 = 0 ∧ backCarry (row1 E L) L 6 = 1 ∧
    row1 E L 5 = 9 ∧ row2 E L 5 = 9 ∧
    row3 E L 5 + 9 * backCarry (row2 E L) L 6 = 9))) := Iff.rfl

example (A E : Nat → Nat) (L : Nat) :
    (UpperElevenNext A E L ↔
      (1 ≤ A 5 ∧
  (E 4 = 4 →
    backCarry E L 5 = 1 ∧ (E 5 = 9 ∨ (13 ≤ E 5 ∧ E 5 ≤ 18))) ∧
  (E 4 = 5 → E 5 ≤ 9) ∧
  (E 5 = 9 → backCarry E L 5 = 1 ∧ backCarry E L 6 = 1))) := Iff.rfl

#print axioms zero_third_upper_boundary_next_terminal
#print axioms same_supplied_zero_third_next_terminal
#print axioms UpperTenNext
#print axioms UpperElevenNext

example
    (P A B G E : Nat → Nat) (K V U : Nat)
    (hFirst : FirstHighCut P K 3 4) (hVK : V = K + 1)
    (hC : CoupledRows A B G E V U)
    (hA10 : A 4 = 10) (hB8 : B 4 = 8) (hG17 : G 4 = 17)
    (hBLow : carry B 4 = 1)
    (hNext : UpperTenNext G E (U + 1)) (hE8 : E 5 = 8) :
    10 ≤ K ∧ 6 < V ∧ B 5 = 4 ∧ (A 5 = 3 ∨ A 5 = 12) ∧
      carry B 6 = 0 ∧ backCarry B U 6 = 1 ∧
      carry G 6 = 1 ∧ backCarry G U 6 = 1 ∧
      B 6 = 9 ∧ G 6 = 9 ∧ E 6 = 0 ∧
      row1 E (U + 1) 6 = backCarry E (U + 1) 7 ∧
      row2 E (U + 1) 6 =
        1 + 2 * backCarry E (U + 1) 7 + backCarry (row1 E (U + 1)) (U + 1) 7 ∧
      row3 E (U + 1) 6 =
        3 + 4 * backCarry E (U + 1) 7 +
          2 * backCarry (row1 E (U + 1)) (U + 1) 7 +
          backCarry (row2 E (U + 1)) (U + 1) 7 ∧
      4 * backCarry E (U + 1) 7 +
        2 * backCarry (row1 E (U + 1)) (U + 1) 7 +
        backCarry (row2 E (U + 1)) (U + 1) 7 ≤ 6 ∧
      NineCut B G U 7 ∧ TripleLowCut E (U + 1) 7 := by
  exact zero_third_eight_next_nine P A B G E K V U hFirst hVK hC hA10 hB8 hG17 hBLow hNext hE8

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
    ((((((((((columnSum e L 1 = 1 →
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
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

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
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7) := by
  exact same_supplied_zero_third_eight_next_nine t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms zero_third_eight_next_nine
#print axioms same_supplied_zero_third_eight_next_nine

example
    (P A B G E : Nat → Nat) (K V U : Nat)
    (hFirst : FirstHighCut P K 3 4) (hVK : V = K + 1)
    (hC : CoupledRows A B G E V U)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hTriple : TripleLowCut E (U + 1) 3) (hE3 : E 3 = 5)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) :
    E 5 ≠ 13 ∧ E 5 ≠ 16 := by
  exact zero_third_eleven_four_restriction P A B G E K V U hFirst hVK hC hIncoming hNine hA7 hBBack hTriple hE3 hA11 hB9 hG9 hE4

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
    (((((((((((columnSum e L 1 = 1 →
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
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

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
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16) := by
  exact same_supplied_zero_third_eleven_four_restriction t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms zero_third_eleven_four_restriction
#print axioms same_supplied_zero_third_eleven_four_restriction

open Direct196Nongrowth.KFourGrowingNineHighObstruction

example
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) (hE5 : E 5 = 9) :
    A 5 = 2 ∧ B 5 = 4 ∧ G 5 = 9 ∧ Y 5 = 0 ∧ Z 5 = 10 ∧
      carry A 6 = 0 ∧ backCarry A V 5 = 0 ∧
      carry B 6 = 0 ∧ backCarry B U 6 = 0 ∧
      carry G 6 = 1 ∧ backCarry G U 6 = 0 ∧
      carry Y 6 = 0 ∧ backCarry Y (K + 1) 6 = 1 ∧
      carry Z 6 = 1 ∧ backCarry Z (K + 1) 6 = 0 ∧
      ((Q 4 = 1 ∧ Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 6 = 0) ∨
       (Q 5 = 18 ∧ carry Q 6 = 1)) := by
  exact zero_third_eleven_nine_ancestry P Q Z Y A B G E K V U hRows hFirst hC hVK hIncoming hNine hA7 hBBack hQ4 hZ7 hZBack hY15 hYBack hA11 hB9 hG9 hE4 hE5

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
    ((((((((((((columnSum e L 1 = 1 →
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
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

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
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1))) := by
  exact same_supplied_zero_third_eleven_nine_ancestry t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

example
    (q z : Nat → Nat) (K a : Nat)
    (hQ : Admissible K q) (hZ : Admissible (K + 1) z)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns q K i = z i)
    (ha0 : 0 < a) (ha : a ≤ K)
    (hCut : GrowingNineHighCut q z K a) : False := by
  exact Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible q z K a hQ hZ hGrow hMap ha0 ha hCut

example (q z : Nat → Nat) (K a : Nat) :
    GrowingNineHighCut q z K a ↔
      (q (a - 1) = 9 ∧ carry q a = 0 ∧ carry q (K - a) = 1 ∧
       carry z a = 1 ∧ carry z (K + 1 - a) = 1) := by
  constructor
  · intro h
    exact ⟨h.previous, h.q_low, h.q_back, h.z_low, h.z_back⟩
  · rintro ⟨hp, hql, hqb, hzl, hzb⟩
    exact ⟨hp, hql, hqb, hzl, hzb⟩

#print axioms zero_third_eleven_nine_ancestry
#print axioms same_supplied_zero_third_eleven_nine_ancestry
#print axioms Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible
#print axioms Direct196Nongrowth.KFourGrowingNineHighObstruction.GrowingNineHighCut

example
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) : E 5 ≠ 9 := by
  exact zero_third_eleven_four_not_nine P Q Z Y A B G E K V U hRows hFirst hC hVK hIncoming hNine hA7 hBBack hQ4 hZ7 hZBack hY15 hYBack hA11 hB9 hG9 hE4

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
    (
    ((((((((((((columnSum e L 1 = 1 →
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
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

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
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1)))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 9 ∧
          (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨
           columnSum e L 5 = 17 ∨ columnSum e L 5 = 18)) := by
  exact same_supplied_zero_third_eleven_four_not_nine t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms zero_third_eleven_four_not_nine
#print axioms same_supplied_zero_third_eleven_four_not_nine

example
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) (hTriple : TripleLowCut E (U + 1) 3)
    (hE3 : E 3 = 5) (hLarge : 17 ≤ E 5) :
    E 5 = 18 ∧ A 5 = 1 ∧ B 5 = 3 ∧ G 5 = 8 ∧ Y 5 = 0 ∧ Z 5 = 10 ∧
      carry A 6 = 0 ∧ backCarry A V 5 = 0 ∧
      carry B 6 = 0 ∧ backCarry B U 6 = 1 ∧
      carry G 6 = 0 ∧ backCarry G U 6 = 0 ∧
      carry Y 6 = 0 ∧ backCarry Y (K + 1) 6 = 0 ∧
      carry Z 6 = 1 ∧ backCarry Z (K + 1) 6 = 0 ∧
      Z 6 = 9 ∧ Y 6 = 9 ∧ A 6 = 18 ∧ B 6 = 10 ∧ G 6 = 1 ∧ E 6 = 9 ∧
      backCarry B U 7 = 1 ∧ backCarry E (U + 1) 6 = 0 ∧
      backCarry E (U + 1) 7 = 0 ∧ carry E 7 = 1 ∧
      row1 E (U + 1) 6 = 9 ∧
      row2 E (U + 1) 6 + 9 * backCarry (row1 E (U + 1)) (U + 1) 6 = 9 ∧
      ((Q 4 = 1 ∧ Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 6 = 0) ∨
       (Q 5 = 18 ∧ carry Q 6 = 1)) := by
  exact zero_third_eleven_large_next P Q Z Y A B G E K V U hRows hFirst hC hVK hIncoming hNine hA7 hBBack hQ4 hZ7 hZBack hY15 hYBack hA11 hB9 hG9 hE4 hTriple hE3 hLarge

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
    (
    (
    ((((((((((((columnSum e L 1 = 1 →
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
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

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
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1)))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 9 ∧
          (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨
           columnSum e L 5 = 17 ∨ columnSum e L 5 = 18))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
        (columnSum e L 5 = 18 →
    (columnSum e L) 5 = 18 ∧ (columnSum x V) 5 = 1 ∧ (columnSum b U) 5 = 3 ∧ (columnSum g W) 5 = 8 ∧ (columnSum y M) 5 = 0 ∧ (columnSum z R) 5 = 10 ∧
      carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
      carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
      carry (columnSum g W) 6 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
      carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 0 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
      (columnSum z R) 6 = 9 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 18 ∧ (columnSum b U) 6 = 10 ∧ (columnSum g W) 6 = 1 ∧ (columnSum e L) 6 = 9 ∧
      backCarry (columnSum b U) U 7 = 1 ∧ backCarry (columnSum e L) (U + 1) 6 = 0 ∧
      backCarry (columnSum e L) (U + 1) 7 = 0 ∧ carry (columnSum e L) 7 = 1 ∧
      row1 (columnSum e L) (U + 1) 6 = 9 ∧
      row2 (columnSum e L) (U + 1) 6 + 9 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 6 = 9 ∧
      (((columnSum w K) 4 = 1 ∧ (columnSum w K) 5 = 9 ∧ carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
       ((columnSum w K) 5 = 18 ∧ carry (columnSum w K) 6 = 1)))) := by
  exact same_supplied_zero_third_eleven_large_next t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms zero_third_eleven_large_next
#print axioms same_supplied_zero_third_eleven_large_next

example
    (P A B G E : Nat → Nat) (K V U : Nat)
    (hFirst : FirstHighCut P K 3 4) (hVK : V = K + 1)
    (hC : CoupledRows A B G E V U)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hTriple : TripleLowCut E (U + 1) 3) (hE3 : E 3 = 5)
    (hG9 : G 4 = 9) (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    backCarry E (U + 1) 6 = 1 ∧ (E 6 = 11 ∨ E 6 = 12 ∨ E 6 = 14) := by
  exact zero_third_eleven_fourteen_next P A B G E K V U hFirst hVK hC hIncoming hNine hA7 hBBack hTriple hE3 hG9 hE4 hE5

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
    (
    (
    (
    ((((((((((((columnSum e L 1 = 1 →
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
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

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
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1)))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 9 ∧
          (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨
           columnSum e L 5 = 17 ∨ columnSum e L 5 = 18))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
        (columnSum e L 5 = 18 →
    (columnSum e L) 5 = 18 ∧ (columnSum x V) 5 = 1 ∧ (columnSum b U) 5 = 3 ∧ (columnSum g W) 5 = 8 ∧ (columnSum y M) 5 = 0 ∧ (columnSum z R) 5 = 10 ∧
      carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
      carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
      carry (columnSum g W) 6 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
      carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 0 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
      (columnSum z R) 6 = 9 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 18 ∧ (columnSum b U) 6 = 10 ∧ (columnSum g W) 6 = 1 ∧ (columnSum e L) 6 = 9 ∧
      backCarry (columnSum b U) U 7 = 1 ∧ backCarry (columnSum e L) (U + 1) 6 = 0 ∧
      backCarry (columnSum e L) (U + 1) 7 = 0 ∧ carry (columnSum e L) 7 = 1 ∧
      row1 (columnSum e L) (U + 1) 6 = 9 ∧
      row2 (columnSum e L) (U + 1) 6 + 9 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 6 = 9 ∧
      (((columnSum w K) 4 = 1 ∧ (columnSum w K) 5 = 9 ∧ carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
       ((columnSum w K) 5 = 18 ∧ carry (columnSum w K) 6 = 1))))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        backCarry (columnSum e L) (U + 1) 6 = 1 ∧
          (columnSum e L 6 = 11 ∨ columnSum e L 6 = 12 ∨ columnSum e L 6 = 14)) := by
  exact same_supplied_zero_third_eleven_fourteen_next t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms zero_third_eleven_fourteen_next
#print axioms same_supplied_zero_third_eleven_fourteen_next

example
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    E 6 ≠ 12 := by
  exact zero_third_eleven_fourteen_not_twelve P Q Z Y A B G E K V U hRows hFirst hC hVK hIncoming hNine hA7 hBBack hQ4 hZ7 hZBack hY15 hYBack hA11 hB9 hG9 hE4 hE5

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
    (
(
    (
    (
    ((((((((((((columnSum e L 1 = 1 →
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
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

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
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1)))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 9 ∧
          (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨
           columnSum e L 5 = 17 ∨ columnSum e L 5 = 18))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
        (columnSum e L 5 = 18 →
    (columnSum e L) 5 = 18 ∧ (columnSum x V) 5 = 1 ∧ (columnSum b U) 5 = 3 ∧ (columnSum g W) 5 = 8 ∧ (columnSum y M) 5 = 0 ∧ (columnSum z R) 5 = 10 ∧
      carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
      carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
      carry (columnSum g W) 6 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
      carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 0 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
      (columnSum z R) 6 = 9 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 18 ∧ (columnSum b U) 6 = 10 ∧ (columnSum g W) 6 = 1 ∧ (columnSum e L) 6 = 9 ∧
      backCarry (columnSum b U) U 7 = 1 ∧ backCarry (columnSum e L) (U + 1) 6 = 0 ∧
      backCarry (columnSum e L) (U + 1) 7 = 0 ∧ carry (columnSum e L) 7 = 1 ∧
      row1 (columnSum e L) (U + 1) 6 = 9 ∧
      row2 (columnSum e L) (U + 1) 6 + 9 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 6 = 9 ∧
      (((columnSum w K) 4 = 1 ∧ (columnSum w K) 5 = 9 ∧ carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
       ((columnSum w K) 5 = 18 ∧ carry (columnSum w K) 6 = 1))))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        backCarry (columnSum e L) (U + 1) 6 = 1 ∧
          (columnSum e L 6 = 11 ∨ columnSum e L 6 = 12 ∨ columnSum e L 6 = 14))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        backCarry (columnSum e L) (U + 1) 6 = 1 ∧
          (columnSum e L 6 = 11 ∨ columnSum e L 6 = 14)) := by
  exact same_supplied_zero_third_eleven_fourteen_not_twelve t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp
#print axioms zero_third_eleven_fourteen_not_twelve
#print axioms same_supplied_zero_third_eleven_fourteen_not_twelve

example
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    (E 6 = 11 → Z 6 = 10 ∧ Y 6 = 1 ∧ A 6 = 3 ∧ B 6 = 13 ∧ G 6 = 7 ∧
      carry Z 7 = 1 ∧ backCarry Z (K + 1) 7 = 1 ∧
      carry Y 7 = 0 ∧ backCarry Y (K + 1) 7 = 0 ∧
      carry A 7 = 0 ∧ carry B 7 = 1 ∧ backCarry B U 7 = 1 ∧
      carry G 7 = 0 ∧ backCarry G U 6 = 0) ∧
    (E 6 = 14 → Y 6 = 9 ∧ A 6 = 9 ∧ B 6 = 9 ∧ G 6 = 9 ∧
      ((Z 6 = 9 ∧ carry Z 7 = 0) ∨ (Z 6 = 14 ∧ carry Z 7 = 1)) ∧
      backCarry Z (K + 1) 7 = 1 ∧
      carry Y 7 = 1 ∧ backCarry Y (K + 1) 7 = 0 ∧
      carry A 7 = 1 ∧ backCarry A V 7 = 0 ∧
      carry B 7 = 0 ∧ backCarry B U 7 = 1 ∧
      carry G 7 = 0 ∧ backCarry G U 6 = 1 ∧ backCarry G U 7 = 1) := by
  exact zero_third_eleven_fourteen_ancestor_six P Q Z Y A B G E K V U hRows hFirst hC hVK hIncoming hNine hA7 hBBack hQ4 hZ7 hZBack hY15 hYBack hA11 hB9 hG9 hE4 hE5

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
    (
(
(
    (
    (
    ((((((((((((columnSum e L 1 = 1 →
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
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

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
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1)))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 9 ∧
          (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨
           columnSum e L 5 = 17 ∨ columnSum e L 5 = 18))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
        (columnSum e L 5 = 18 →
    (columnSum e L) 5 = 18 ∧ (columnSum x V) 5 = 1 ∧ (columnSum b U) 5 = 3 ∧ (columnSum g W) 5 = 8 ∧ (columnSum y M) 5 = 0 ∧ (columnSum z R) 5 = 10 ∧
      carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
      carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
      carry (columnSum g W) 6 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
      carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 0 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
      (columnSum z R) 6 = 9 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 18 ∧ (columnSum b U) 6 = 10 ∧ (columnSum g W) 6 = 1 ∧ (columnSum e L) 6 = 9 ∧
      backCarry (columnSum b U) U 7 = 1 ∧ backCarry (columnSum e L) (U + 1) 6 = 0 ∧
      backCarry (columnSum e L) (U + 1) 7 = 0 ∧ carry (columnSum e L) 7 = 1 ∧
      row1 (columnSum e L) (U + 1) 6 = 9 ∧
      row2 (columnSum e L) (U + 1) 6 + 9 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 6 = 9 ∧
      (((columnSum w K) 4 = 1 ∧ (columnSum w K) 5 = 9 ∧ carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
       ((columnSum w K) 5 = 18 ∧ carry (columnSum w K) 6 = 1))))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        backCarry (columnSum e L) (U + 1) 6 = 1 ∧
          (columnSum e L 6 = 11 ∨ columnSum e L 6 = 12 ∨ columnSum e L 6 = 14))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        backCarry (columnSum e L) (U + 1) 6 = 1 ∧
          (columnSum e L 6 = 11 ∨ columnSum e L 6 = 14))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        ((columnSum e L 6 = 11 ∧ (columnSum z R) 6 = 10 ∧ (columnSum y M) 6 = 1 ∧ (columnSum x V) 6 = 3 ∧ (columnSum b U) 6 = 13 ∧ (columnSum g W) 6 = 7 ∧
      carry (columnSum z R) 7 = 1 ∧ backCarry (columnSum z R) (K + 1) 7 = 1 ∧
      carry (columnSum y M) 7 = 0 ∧ backCarry (columnSum y M) (K + 1) 7 = 0 ∧
      carry (columnSum x V) 7 = 0 ∧ carry (columnSum b U) 7 = 1 ∧ backCarry (columnSum b U) U 7 = 1 ∧
      carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 0) ∨
         (columnSum e L 6 = 14 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 9 ∧ (columnSum b U) 6 = 9 ∧ (columnSum g W) 6 = 9 ∧
      (((columnSum z R) 6 = 9 ∧ carry (columnSum z R) 7 = 0) ∨ ((columnSum z R) 6 = 14 ∧ carry (columnSum z R) 7 = 1)) ∧
      backCarry (columnSum z R) (K + 1) 7 = 1 ∧
      carry (columnSum y M) 7 = 1 ∧ backCarry (columnSum y M) (K + 1) 7 = 0 ∧
      carry (columnSum x V) 7 = 1 ∧ backCarry (columnSum x V) V 7 = 0 ∧
      carry (columnSum b U) 7 = 0 ∧ backCarry (columnSum b U) U 7 = 1 ∧
      carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 1 ∧ backCarry (columnSum g W) U 7 = 1))) := by
  exact same_supplied_zero_third_eleven_fourteen_ancestor_six t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms zero_third_eleven_fourteen_ancestor_six
#print axioms same_supplied_zero_third_eleven_fourteen_ancestor_six
