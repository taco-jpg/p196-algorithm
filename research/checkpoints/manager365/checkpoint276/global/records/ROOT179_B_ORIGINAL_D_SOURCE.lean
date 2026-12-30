import P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenBFirstOneHistory
import P196.Direct196Nongrowth.Earlier000OneEightNineThreeFiveFinalZero

/-!
SOURCE_ONLY_UNCOMPILED.
The entire prior original-D first-one result is retained. The SAME B
history now has final bit zero, its flat predecessor prefix [5,8,5,10,16,8],
and that predecessor's SAME growing-source ports. The A alternative and
all original clocks/maps remain unchanged. No new original caller input.
-/
namespace P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenBFinalZeroHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization SevenColumnProjection Direct196Overflow
open SevenColumn (NoOverflow OverflowTail lowDigit)
open P196.Direct196Nongrowth.Earlier000TwelveHighElevenPredecessors
open P196.Direct196Nongrowth.Earlier000TwelveHighElevenGrowingPorts
open P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenSixStepHistory
open P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenSevenStepHistory
open P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenDeepPorts
open P196.Direct196Nongrowth.Earlier000ElevenSevenFlatIncomingHistory
open P196.Direct196Nongrowth.Earlier000ElevenSevenSixColumnFlatSources
open Actual196FourteenSourceEighteenZeroReturn
open P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenEightStepHistory
open P196.Direct196Nongrowth.Earlier000FiveThirteenSeventeenGrowingObstruction
open P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenBFlatHistory
open P196.Direct196Nongrowth.Earlier000FiveThirteenSeventeenBFlatSources
open P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenBTenStepHistory
open P196.Direct196Nongrowth.Earlier000FiveThirteenSeventeenBCenter
open P196.Direct196Nongrowth.Earlier000TwoNineFourteenCenterWitnesses
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenBElevenStepHistory
open P196.Direct196Nongrowth.Earlier000OneEightNineThreeFiveGrowingPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenBElevenGrowingHistory
open P196.Direct196Nongrowth.Earlier000FiveEightFiveGrowingHistory
open P196.Direct196Nongrowth.Earlier000OneEightNineThreeFiveIncomingModes

open P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenBIncomingHistory
open P196.Direct196Nongrowth.Earlier000OneEightNineThreeFiveFirstZeroExcluded

open P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenBFirstOneHistory
open P196.Direct196Nongrowth.Earlier000OneEightNineThreeFiveFinalZero

def HighZeroElevenBFinalZeroHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e f g h : Nat → Nat, ∃ K : Nat,
    (Canonical (orbit 196 (t-1)) e L ∧
    Canonical (orbit 196 (t-2)) f L ∧
    Canonical (orbit 196 (t-3)) g L ∧
    Canonical (orbit 196 (t-4)) h K ∧ K+1 = L ∧ 9 ≤ K ∧
    carry (columnSum e L) L = 0 ∧ carry (columnSum f L) L = 0 ∧
    carry (columnSum g L) L = 0 ∧ carry (columnSum h K) K = 1 ∧
    (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) ∧
    (∀ i, i < L → nextColumns (columnSum f L) L i = columnSum e L i) ∧
    (∀ i, i < L → nextColumns (columnSum g L) L i = columnSum f L i) ∧
    (∀ i, i < L → nextColumns (columnSum h K) K i = columnSum g L i) ∧
    wordPrefix (columnSum e L) 6 = [6,3,11+5*0,14-10*0,15,5+10*0] ∧
    wordPrefix (columnSum f L) 6 = [3,1,15+3*0,16-15*0,17,2+15*0] ∧
    wordPrefix (columnSum g L) 6 = [1,10,17+0,7+3*0,18-10*0,10-2*0] ∧
    carry (columnSum e L) 6 = 0 ∧ carry (columnSum e L) (L-6) = 0 ∧
    carry (columnSum f L) 6 = 0 ∧ carry (columnSum f L) (L-6) = 0 ∧
    carry (columnSum g L) 6 = 1-0 ∧ carry (columnSum g L) (L-6) = 1 ∧
    columnSum h K 0 = 10 ∧ columnSum h K 1 = 18 ∧
    carry (columnSum h K) 1 = 1 ∧ carry (columnSum h K) 2 = 1 ∧
    carry (columnSum h K) (K-1) = 1) ∧
    HighZeroElevenPorts (columnSum h K) K ∧
    ∃ u v : Nat → Nat, ∃ a : Nat, (a ≤ 1 ∧
      Canonical (orbit 196 (t-5)) u K ∧
      Canonical (orbit 196 (t-6)) v K ∧
      carry (columnSum u K) K = 0 ∧ carry (columnSum v K) K = 0 ∧
      (∀ i, i < K → nextColumns (columnSum u K) K i = columnSum h K i) ∧
      (∀ i, i < K → nextColumns (columnSum v K) K i = columnSum u K i) ∧
      wordPrefix (columnSum u K) 6 =
        [5,9,8,9+5*a,14-a,10*a+5*carry (columnSum h K) (K-5)] ∧
      NoOverflow [10,18,17,9,8,2+9*carry (columnSum h K) (K-5)]
        (wordPrefix (columnSum u K) 6) 0 0 ∧
      NoOverflow [5,9,8,9+5*a,14-a,10*a+5*carry (columnSum h K) (K-5)]
        (wordPrefix (columnSum v K) 6) 0 0) ∧
    ((a = 0 ∧ wordPrefix (columnSum v K) 6 =
        [2,9,14,9,6,10+2*carry (columnSum h K) (K-5)]) ∨
      (a = 1 ∧ carry (columnSum h K) (K-5) = 0 ∧
        wordPrefix (columnSum v K) 6 = [2,9,14,6,16,14])) ∧
    ∃ w : Nat → Nat, ∃ M : Nat,
      Canonical (orbit 196 (t-7)) w M ∧ M+1 = K ∧ 10 ≤ M ∧
      (∀ i, i < K → nextColumns (columnSum w M) M i = columnSum v K i) ∧
      carry (columnSum w M) M = 1 ∧ columnSum w M 0 = 11 ∧
    ((a = 0 ∧ NineSixSourcePorts (columnSum w M) M
        (carry (columnSum h K) (K-5))) ∨
      (a = 1 ∧ carry (columnSum h K) (K-5) = 0 ∧
        SixSixteenSourcePorts (columnSum w M) M)) ∧
    ∃ x : Nat → Nat,
      Canonical (orbit 196 (t-8)) x M ∧
      nextWidth (columnSum x M) M = M ∧
      carry (columnSum x M) M = 0 ∧
      (∀ i, i < M → nextColumns (columnSum x M) M i = columnSum w M i) ∧
      wordPrefix (columnSum x M) 2 = [5,13] ∧
      NoOverflow (wordPrefix (columnSum w M) 6)
        (wordPrefix (columnSum x M) 6) 0 0 ∧
      ((a = 0 ∧ NineSixFlatSourceResult (columnSum x M) (columnSum w M) M
          (carry (columnSum h K) (K-5))) ∨
        (a = 1 ∧ carry (columnSum h K) (K-5) = 0 ∧
          SixSixteenFlatSourceResult (columnSum x M) (columnSum w M) M)) ∧
      (a = 1 →
      ∃ y : Nat → Nat,
        Canonical (orbit 196 (t-9)) y M ∧
        nextWidth (columnSum y M) M = M ∧
        carry (columnSum y M) M = 0 ∧
        (∀ i, i < M → nextColumns (columnSum y M) M i = columnSum x M i) ∧
        NoOverflow (wordPrefix (columnSum x M) 6)
          (wordPrefix (columnSum y M) 6) 0 0 ∧
        BFlatSourceSixResult (columnSum y M) (columnSum w M) M ∧
        ∃ z : Nat → Nat,
          Canonical (orbit 196 (t-10)) z M ∧
          nextWidth (columnSum z M) M = M ∧
          carry (columnSum z M) M = 0 ∧
          (∀ i, i < M → nextColumns (columnSum z M) M i = columnSum y M i) ∧
          NoOverflow (wordPrefix (columnSum y M) 6)
            (wordPrefix (columnSum z M) 6) 0 0 ∧
          NoOverflow [2,16,18,6,11,6+2*carry (columnSum w M) (M-5)]
            (wordPrefix (columnSum z M) 6) 0 0 ∧
          BNextFlatSixResult (columnSum z M) (columnSum w M) M ∧
          13 ≤ M ∧ 15 ≤ L ∧
          ∃ j : Nat → Nat, ∃ N : Nat,
            Canonical (orbit 196 (t-11)) j N ∧
            N+1 = M ∧ 12 ≤ N ∧
            nextWidth (columnSum j N) N = M ∧
            carry (columnSum j N) N = 1 ∧
            (∀ i, i < M → nextColumns (columnSum j N) N i = columnSum z M i) ∧
            columnSum j N 0 = 10 ∧
            OverflowTail [8,9,3] (segment (columnSum j N) 1 3) 10 1 1 ∧
            OneEightNineThreeFiveGrowingPorts (columnSum j N) N
              (carry (columnSum w M) (M-5)) ∧
            (carry (columnSum j N) (N-1) = 1 ∨
              carry (columnSum j N) (N-2) = 1) ∧
            OneEightNineThreeFiveIncomingHistory (t-11) N j ∧
            carry (columnSum j N) (N-1) = 1 ∧
            FirstOneFinalHistory (t-11) N (carry (columnSum w M) (M-5)) j)

theorem actual_twelve_high_zero_eleven_b_final_zero_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [12,7,3,10,11,11]) :
    ((((((((((((10 ≤ L ∧ HighElevenHistory t L 0 d) ∧ HighElevenGrowthHistory t L 0 d) ∧
      HighZeroElevenSixStepHistory t L d) ∧ HighZeroElevenSevenStepHistory t L d) ∧ 13 ≤ L ∧ HighZeroElevenDeepPortsHistory t L d) ∧ HighZeroElevenEightStepHistory t L d) ∧ HighZeroElevenBFlatHistory t L d) ∧ HighZeroElevenBTenStepHistory t L d) ∧ HighZeroElevenBElevenStepHistory t L d) ∧
      HighZeroElevenBElevenGrowingHistory t L d) ∧ HighZeroElevenBIncomingHistory t L d) ∧ HighZeroElevenBFirstOneHistory t L d) ∧ HighZeroElevenBFinalZeroHistory t L d := by
  have hOld := actual_twelve_high_zero_eleven_b_first_one_history t L d hL hd hp
  have hSame : HighZeroElevenBFirstOneHistory t L d := hOld.2
  obtain ⟨e,f,g,h,K,hKeep,hPorts,u,v,a,hLater,hRows,w,M,
    hw,hMK,hM,hMapW,hWGrow,hHead,hNew,x,hx,hXWidth,hXFlat,hMapX,hXTwo,hNoX,hNewX,hGrowing⟩ :=
    hSame
  have hW := canonical_admissible _ _ _ hw
  have hBit : carry (columnSum w M) (M-5) ≤ 1 :=
    carry_bounded _ M hW.2.2.1 (M-5) (Nat.sub_le M 5)
  have hIncoming : (a = 1 →
      ∃ y : Nat → Nat,
        Canonical (orbit 196 (t-9)) y M ∧
        nextWidth (columnSum y M) M = M ∧
        carry (columnSum y M) M = 0 ∧
        (∀ i, i < M → nextColumns (columnSum y M) M i = columnSum x M i) ∧
        NoOverflow (wordPrefix (columnSum x M) 6)
          (wordPrefix (columnSum y M) 6) 0 0 ∧
        BFlatSourceSixResult (columnSum y M) (columnSum w M) M ∧
        ∃ z : Nat → Nat,
          Canonical (orbit 196 (t-10)) z M ∧
          nextWidth (columnSum z M) M = M ∧
          carry (columnSum z M) M = 0 ∧
          (∀ i, i < M → nextColumns (columnSum z M) M i = columnSum y M i) ∧
          NoOverflow (wordPrefix (columnSum y M) 6)
            (wordPrefix (columnSum z M) 6) 0 0 ∧
          NoOverflow [2,16,18,6,11,6+2*carry (columnSum w M) (M-5)]
            (wordPrefix (columnSum z M) 6) 0 0 ∧
          BNextFlatSixResult (columnSum z M) (columnSum w M) M ∧
          13 ≤ M ∧ 15 ≤ L ∧
          ∃ j : Nat → Nat, ∃ N : Nat,
            Canonical (orbit 196 (t-11)) j N ∧
            N+1 = M ∧ 12 ≤ N ∧
            nextWidth (columnSum j N) N = M ∧
            carry (columnSum j N) N = 1 ∧
            (∀ i, i < M → nextColumns (columnSum j N) N i = columnSum z M i) ∧
            columnSum j N 0 = 10 ∧
            OverflowTail [8,9,3] (segment (columnSum j N) 1 3) 10 1 1 ∧
            OneEightNineThreeFiveGrowingPorts (columnSum j N) N
              (carry (columnSum w M) (M-5)) ∧
            (carry (columnSum j N) (N-1) = 1 ∨
              carry (columnSum j N) (N-2) = 1) ∧
            OneEightNineThreeFiveIncomingHistory (t-11) N j ∧
            carry (columnSum j N) (N-1) = 1 ∧
            FirstOneFinalHistory (t-11) N (carry (columnSum w M) (M-5)) j) := by
    intro hA1
    obtain ⟨y,hy,hYWidth,hYFlat,hMapY,hNoY,hYFull,
      z,hz,hZWidth,hZFlat,hMapZ,hNoZ,hNoZKnown,hZFull,hM13,hL15,
      j,N,hj,hNM,hN12,hJWidth,hJGrow,hMapJ,hJHead,hJTail,hJPorts,hJChoice,hJIncoming,hJFirstOne⟩ :=
      hGrowing hA1
    have hImage : wordPrefix (nextColumns (columnSum j N) N) 6 =
        wordPrefix (columnSum z M) 6 := by
      change [nextColumns (columnSum j N) N 0,nextColumns (columnSum j N) N 1,
        nextColumns (columnSum j N) N 2,nextColumns (columnSum j N) N 3,
        nextColumns (columnSum j N) N 4,nextColumns (columnSum j N) N 5] =
        [columnSum z M 0,columnSum z M 1,columnSum z M 2,
         columnSum z M 3,columnSum z M 4,columnSum z M 5]
      rw [hMapJ 0 (Nat.lt_of_lt_of_le (by decide : 0 < 13) hM13),
        hMapJ 1 (Nat.lt_of_lt_of_le (by decide : 1 < 13) hM13),
        hMapJ 2 (Nat.lt_of_lt_of_le (by decide : 2 < 13) hM13),
        hMapJ 3 (Nat.lt_of_lt_of_le (by decide : 3 < 13) hM13),
        hMapJ 4 (Nat.lt_of_lt_of_le (by decide : 4 < 13) hM13),
        hMapJ 5 (Nat.lt_of_lt_of_le (by decide : 5 < 13) hM13)]
    have hOutput : wordPrefix (nextColumns (columnSum j N) N) 6 =
        [1,8,9,3,5,13+carry (columnSum w M) (M-5)] :=
      hImage.trans hZFull.1
    have hNewFinal := actual_one_eight_nine_three_five_final_zero
      (t-11) N (carry (columnSum w M) (M-5)) j
      (Nat.le_trans (by decide : 6 ≤ 12) hN12) hBit hj hJGrow hOutput
    exact ⟨y,hy,hYWidth,hYFlat,hMapY,hNoY,hYFull,
      z,hz,hZWidth,hZFlat,hMapZ,hNoZ,hNoZKnown,hZFull,hM13,hL15,
      j,N,hj,hNM,hN12,hJWidth,hJGrow,hMapJ,hJHead,hJTail,hJPorts,hJChoice,
      hJIncoming,hJFirstOne,hNewFinal.2⟩
  exact ⟨hOld,e,f,g,h,K,hKeep,hPorts,u,v,a,hLater,hRows,w,M,
    hw,hMK,hM,hMapW,hWGrow,hHead,hNew,x,hx,hXWidth,hXFlat,hMapX,hXTwo,hNoX,hNewX,hIncoming⟩

#print axioms actual_twelve_high_zero_eleven_b_final_zero_history

end P196.Direct196Nongrowth.Earlier000TwelveHighZeroElevenBFinalZeroHistory
