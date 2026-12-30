import P196.Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryExclusionActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow
open Direct196Nongrowth.KFourUnitFourNineThirdDepartureActual
open Direct196Nongrowth.KFourUnitFourNineThirdFourteenSuccessorCore
open Direct196Nongrowth.KFourUnitFourNineThirdFourteenSuccessorActual
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual
set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighSevenFollowing; all 13 explicit outer arguments.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y ↔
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
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_seven_following; all 16 explicit outer arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hC : CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U)
    (hOld : OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) :
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_seven_following t L W U V R M e g b x z y hp hC hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_seven_following; all 29 explicit outer arguments.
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
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_seven_following t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_seven_following; all 13 explicit outer arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          (((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_seven_following t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerImmediate; all 13 explicit outer arguments and the full predicate body.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y ↔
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
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_immediate; all 15 explicit outer arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_immediate t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_immediate; all 29 explicit outer arguments.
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
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_immediate t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_immediate; all 13 explicit outer arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          ((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_immediate t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerThirteenExcluded; all 13 explicit arguments and the full predicate body.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y ↔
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
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            (columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_thirteen_excluded; all 15 explicit arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_thirteen_excluded t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_thirteen_excluded; all 29 explicit arguments.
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
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_thirteen_excluded t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_thirteen_excluded; all 13 explicit arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          (((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_thirteen_excluded t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerNextColumns; all 13 explicit arguments and complete predicate body.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
  Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y ↔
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
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            ((columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13) ∧
            (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
            5 ≤ k ∧ LowerFourNextColumns
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K U))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_next_columns; all 15 explicit arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) :

    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_next_columns t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_next_columns; all 29 explicit arguments.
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
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_next_columns t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_next_columns; all 13 explicit arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :

    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          ((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_next_columns t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenSeven; all 13 explicit outer arguments.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y ↔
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
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            ((columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13) ∧
            (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
            5 ≤ k ∧ LowerFourNextColumns
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (columnSum e L 5 = 18 →
              15 ≤ K ∧ 2 * 7 < U + 1 ∧
              carry (columnSum x V) 7 = 1 ∧ carry (columnSum b U) 7 = 1 ∧ 9 ≤ (columnSum b U) 7 ∧ carry (columnSum b U) 8 = 1 ∧
              (columnSum b U) 7 + 10 * carry (columnSum x V) 8 = (columnSum x V) 7 + 9 + backCarry (columnSum x V) (K + 1) 7 ∧
              (columnSum g W) 7 + 20 = 2 * (columnSum b U) 7 + 1 + backCarry (columnSum b U) U 8 ∧
              carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
              (columnSum e L) 7 + 10 * carry (columnSum g W) 8 = (columnSum g W) 7 + 1 + backCarry (columnSum g W) U 7 ∧
              (((columnSum g W) 7 ≤ 8 ∧ carry (columnSum g W) 8 = 0 ∧ backCarry (columnSum g W) U 7 = 0 ∧ (columnSum e L) 7 = (columnSum g W) 7 + 1) ∨
                (10 ≤ (columnSum g W) 7 ∧ (columnSum g W) 7 ≤ 17 ∧ carry (columnSum g W) 8 = 1 ∧ backCarry (columnSum g W) U 7 = 1 ∧
                  (columnSum e L) 7 + 8 = (columnSum g W) 7)) ∧
              carry (columnSum e L) 7 = 1 ∧ carry (row1 (columnSum e L) (U + 1)) 7 = 1 ∧
              carry (row2 (columnSum e L) (U + 1)) 7 + backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 = 1 ∧
              1 ≤ (columnSum e L) 7 ∧ (columnSum e L) 7 ≤ 9 ∧ (columnSum e L) 7 ≠ 3 ∧ (columnSum e L) 7 ≠ 8)))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_seven; all 15 explicit outer arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_seven
    t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_seven; all 29 explicit outer arguments.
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
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_seven
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_seven; all 13 explicit outer arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          (((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_seven
    t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenUpper; all 13 explicit outer arguments.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y ↔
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
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            ((columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13) ∧
            (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
            5 ≤ k ∧ LowerFourNextColumns
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (columnSum e L 5 = 18 →
              (15 ≤ K ∧ 2 * 7 < U + 1 ∧
              carry (columnSum x V) 7 = 1 ∧ carry (columnSum b U) 7 = 1 ∧ 9 ≤ (columnSum b U) 7 ∧ carry (columnSum b U) 8 = 1 ∧
              (columnSum b U) 7 + 10 * carry (columnSum x V) 8 = (columnSum x V) 7 + 9 + backCarry (columnSum x V) (K + 1) 7 ∧
              (columnSum g W) 7 + 20 = 2 * (columnSum b U) 7 + 1 + backCarry (columnSum b U) U 8 ∧
              carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
              (columnSum e L) 7 + 10 * carry (columnSum g W) 8 = (columnSum g W) 7 + 1 + backCarry (columnSum g W) U 7 ∧
              (((columnSum g W) 7 ≤ 8 ∧ carry (columnSum g W) 8 = 0 ∧ backCarry (columnSum g W) U 7 = 0 ∧ (columnSum e L) 7 = (columnSum g W) 7 + 1) ∨
                (10 ≤ (columnSum g W) 7 ∧ (columnSum g W) 7 ≤ 17 ∧ carry (columnSum g W) 8 = 1 ∧ backCarry (columnSum g W) U 7 = 1 ∧
                  (columnSum e L) 7 + 8 = (columnSum g W) 7)) ∧
              carry (columnSum e L) 7 = 1 ∧ carry (row1 (columnSum e L) (U + 1)) 7 = 1 ∧
              carry (row2 (columnSum e L) (U + 1)) 7 + backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 = 1 ∧
              1 ≤ (columnSum e L) 7 ∧ (columnSum e L) 7 ≤ 9 ∧ (columnSum e L) 7 ≠ 3 ∧ (columnSum e L) 7 ≠ 8) ∧
              carry (columnSum z R) 7 = 1 ∧ carry (columnSum y M) 7 = 0 ∧ carry (columnSum y M) 8 = 0 ∧
              1 ≤ (columnSum y M) 7 ∧ (columnSum y M) 7 ≤ 9 ∧ 2 ≤ (columnSum x V) 7 ∧ (columnSum x V) 7 ≤ 18 ∧
              (columnSum x V) 7 = 2 * (columnSum y M) 7 + backCarry (columnSum y M) (K + 1) 8 ∧
              ((columnSum z R) 7 ≤ 4 ∨
                ((columnSum z R) 7 = 9 ∧ (columnSum y M) 7 = 9 ∧ (columnSum x V) 7 = 18 ∧
                  backCarry (columnSum z R) (K + 1) 8 = 0 ∧ backCarry (columnSum y M) (K + 1) 8 = 0)) ∧
              (K = 15 →
                ((columnSum z R) 7 = 2 ∧ (columnSum y M) 7 = 5 ∧ (columnSum x V) 7 = 10 ∧ (columnSum b U) 7 = 10 ∧ (columnSum b U) 8 = 2 ∧
                  (columnSum g W) 7 = 1 ∧ (columnSum g W) 8 = 6 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 7 ∧
                  (columnSum w K) 6 = 0 ∧ (columnSum w K) 7 = 2 ∧ carry (columnSum w K) 7 = 0 ∧ carry (columnSum w K) 8 = 0 ∧
                  backCarry (columnSum w K) K 6 = 0 ∧ backCarry (columnSum w K) K 7 = 0) ∨
                ((columnSum z R) 7 = 3 ∧ (columnSum y M) 7 = 7 ∧ (columnSum x V) 7 = 14 ∧ (columnSum b U) 7 = 14 ∧ (columnSum b U) 8 = 10 ∧
                  (columnSum g W) 7 = 10 ∧ (columnSum g W) 8 = 2 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 3 ∧
                  (columnSum w K) 7 = 12 ∧ carry (columnSum w K) 8 = 1 ∧ backCarry (columnSum w K) K 7 = 1 ∧
                  (((columnSum w K) 6 = 0 ∧ carry (columnSum w K) 7 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
                   ((columnSum w K) 6 = 9 ∧ carry (columnSum w K) 7 = 1 ∧ backCarry (columnSum w K) K 6 = 1)))))))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_upper; all 15 explicit outer arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_upper
    t L W U V R M e g b x z y hp hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_upper; all 29 explicit outer arguments.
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
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_upper
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_upper; all 13 explicit outer arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          ((((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_upper
    t L W d e g ht hcan hfirst hpal hfull hg hov

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenAge; complete body, all 13 explicit outer arguments.
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y ↔
    (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    (110 ≤ t ∧ t + 2 ≤ 4 * K ∧ 2 * K + 2 ≤ t ∧ 28 ≤ K ∧ K ≠ 15) ∧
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
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            ((columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13) ∧
            (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
            5 ≤ k ∧ LowerFourNextColumns
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (columnSum e L 5 = 18 →
              (15 ≤ K ∧ 2 * 7 < U + 1 ∧
              carry (columnSum x V) 7 = 1 ∧ carry (columnSum b U) 7 = 1 ∧ 9 ≤ (columnSum b U) 7 ∧ carry (columnSum b U) 8 = 1 ∧
              (columnSum b U) 7 + 10 * carry (columnSum x V) 8 = (columnSum x V) 7 + 9 + backCarry (columnSum x V) (K + 1) 7 ∧
              (columnSum g W) 7 + 20 = 2 * (columnSum b U) 7 + 1 + backCarry (columnSum b U) U 8 ∧
              carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
              (columnSum e L) 7 + 10 * carry (columnSum g W) 8 = (columnSum g W) 7 + 1 + backCarry (columnSum g W) U 7 ∧
              (((columnSum g W) 7 ≤ 8 ∧ carry (columnSum g W) 8 = 0 ∧ backCarry (columnSum g W) U 7 = 0 ∧ (columnSum e L) 7 = (columnSum g W) 7 + 1) ∨
                (10 ≤ (columnSum g W) 7 ∧ (columnSum g W) 7 ≤ 17 ∧ carry (columnSum g W) 8 = 1 ∧ backCarry (columnSum g W) U 7 = 1 ∧
                  (columnSum e L) 7 + 8 = (columnSum g W) 7)) ∧
              carry (columnSum e L) 7 = 1 ∧ carry (row1 (columnSum e L) (U + 1)) 7 = 1 ∧
              carry (row2 (columnSum e L) (U + 1)) 7 + backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 = 1 ∧
              1 ≤ (columnSum e L) 7 ∧ (columnSum e L) 7 ≤ 9 ∧ (columnSum e L) 7 ≠ 3 ∧ (columnSum e L) 7 ≠ 8) ∧
              carry (columnSum z R) 7 = 1 ∧ carry (columnSum y M) 7 = 0 ∧ carry (columnSum y M) 8 = 0 ∧
              1 ≤ (columnSum y M) 7 ∧ (columnSum y M) 7 ≤ 9 ∧ 2 ≤ (columnSum x V) 7 ∧ (columnSum x V) 7 ≤ 18 ∧
              (columnSum x V) 7 = 2 * (columnSum y M) 7 + backCarry (columnSum y M) (K + 1) 8 ∧
              ((columnSum z R) 7 ≤ 4 ∨
                ((columnSum z R) 7 = 9 ∧ (columnSum y M) 7 = 9 ∧ (columnSum x V) 7 = 18 ∧
                  backCarry (columnSum z R) (K + 1) 8 = 0 ∧ backCarry (columnSum y M) (K + 1) 8 = 0)) ∧
              (K = 15 →
                ((columnSum z R) 7 = 2 ∧ (columnSum y M) 7 = 5 ∧ (columnSum x V) 7 = 10 ∧ (columnSum b U) 7 = 10 ∧ (columnSum b U) 8 = 2 ∧
                  (columnSum g W) 7 = 1 ∧ (columnSum g W) 8 = 6 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 7 ∧
                  (columnSum w K) 6 = 0 ∧ (columnSum w K) 7 = 2 ∧ carry (columnSum w K) 7 = 0 ∧ carry (columnSum w K) 8 = 0 ∧
                  backCarry (columnSum w K) K 6 = 0 ∧ backCarry (columnSum w K) K 7 = 0) ∨
                ((columnSum z R) 7 = 3 ∧ (columnSum y M) 7 = 7 ∧ (columnSum x V) 7 = 14 ∧ (columnSum b U) 7 = 14 ∧ (columnSum b U) 8 = 10 ∧
                  (columnSum g W) 7 = 10 ∧ (columnSum g W) 8 = 2 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 3 ∧
                  (columnSum w K) 7 = 12 ∧ carry (columnSum w K) 8 = 1 ∧ backCarry (columnSum w K) K 7 = 1 ∧
                  (((columnSum w K) 6 = 0 ∧ carry (columnSum w K) 7 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
                   ((columnSum w K) 6 = 9 ∧ carry (columnSum w K) 7 = 1 ∧ backCarry (columnSum w K) K 6 = 1)))))))
      ∧ columnSum w K 2 = 9 ∧ m = 3) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_age; all 15 explicit outer arguments.
example
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hOld : OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_age
    t L W U V R M e g b x z y hpal hOld

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_age; all 29 explicit outer arguments.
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
    (((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_age
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_age; all 13 explicit outer arguments.
example (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          (((((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y)) := by
  exact Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_age
    t L W d e g ht hcan hfirst hpal hfull hg hov

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighSevenFollowing
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_seven_following
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_seven_following
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_seven_following
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerImmediate
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_immediate
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_immediate
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_immediate
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerThirteenExcluded
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_thirteen_excluded
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_thirteen_excluded
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_thirteen_excluded
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerNextColumns
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_next_columns
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_next_columns
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_next_columns

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenSeven
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_seven
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_seven
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_seven

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenUpper
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_upper
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_upper
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_upper

#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.OriginalEarlierHighLowerEighteenAge
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.original_earlier_high_lower_eighteen_age
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.same_supplied_earlier_high_lower_eighteen_age
#print axioms Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual.complete_four_first_hit_unit_four_lower_eighteen_age
