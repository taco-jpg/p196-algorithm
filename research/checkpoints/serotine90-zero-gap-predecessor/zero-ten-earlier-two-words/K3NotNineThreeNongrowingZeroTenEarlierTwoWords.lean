import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierFiveWords
import P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates

/-!
SOURCE_ONLY_UNCOMPILED.
Retain the whole five-word actual result and every SAME returned witness.
The three new finite rank certificates force the first three words to
occur by times2/2/4, contradicting the SAME B's time t-8 with110<=t.
The remaining two words and their correlated fringe phases are retained.
No caller premise, new canonical witness, inverse computation, or
original196 closure is added.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierTwoWords

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFirstDeparture
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSevenMidpointProfile
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Direct196Nongrowth.GrowingOneSevenFringe

open P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth
open P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open SevenColumnProjection SevenColumn.Certificate

private theorem rank_lookups :
    lookup P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.rankTree
      [5,3,2,4,9] = some 2 ∧
    lookup P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.rankTree
      [5,3,2,4,14] = some 2 ∧
    lookup P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.rankTree
      [5,7,12,4,4] = some 4 := by
  have h := P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.root_ranks
  change
    [lookup P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.rankTree [5,3,2,4,9],
     lookup P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.rankTree [5,3,2,4,14],
     lookup P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.rankTree [5,7,12,4,4]]
      = [some 2,some 2,some 4] at h
  have hTail := (List.cons.inj h).2
  have hLast := (List.cons.inj hTail).2
  exact ⟨(List.cons.inj h).1,(List.cons.inj hTail).1,(List.cons.inj hLast).1⟩

private theorem age_rank_impossible (t r : Nat)
    (hAge : 110≤t) (hRank : t-8≤r) (hSmall : r≤4) : False := by
  omega

private theorem actual_prefix_not_ranked (t K : Nat) (b : Nat→Nat)
    (hb : Canonical (orbit 196 (t-8)) b K)
    (hAge : 110≤t) (hK : 29≤K) (w : SevenColumn.Word) (r : Nat)
    (hLookup : lookup P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.rankTree w=some r)
    (hSmall : r≤4) (hWord : wordPrefix (columnSum b K) 5=w) : False := by
  have hKFive : 5≤K := Nat.le_trans (by decide : 5≤29) hK
  have hActualLookup :
      lookup P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.rankTree
        (wordPrefix (columnSum b K) 5)=some r := by
    rw [hWord]
    exact hLookup
  have hTime := P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
    P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.rankTree
    P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.checked_rows
    P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.checked_widths
    196 (by decide : 0<196) (t-8) b K r hb hKFive hActualLookup
  exact age_rank_impossible t r hAge hTime hSmall

theorem global_not_nine_three_nongrowing_zero_ten_earlier_two_words (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ((    ((   ((
    (
(
    (
    ((((ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2≠9 ∧
        (columnSum p L 2=10 ∨ columnSum p L 2=11)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      (columnSum p L 2=10 → columnSum g W 2=4 ∨ columnSum g W 2=5 ∨
        columnSum g W 2=6 ∨ columnSum g W 2=7 ∨ columnSum g W 2=10) ∧
      (columnSum p L 2=11 → columnSum g W 2=11 ∨ columnSum g W 2=13 ∨
        columnSum g W 2=14 ∨ columnSum g W 2=15 ∨ columnSum g W 2=16) ∧
      (columnSum e ell 2=1 ∨ columnSum e ell 2=2 ∨
        columnSum e ell 2=4 ∨ columnSum e ell 2=5 ∨
        columnSum e ell 2=6 ∨ columnSum e ell 2=7)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      columnSum p L 2=10 ∧
      T (columnSum p L) L 2=1 ∧ R (columnSum p L) L 2=4 ∧
      columnSum g W 2=10 ∧
      carry (columnSum p L) (L-3)=1 ∧
      carry (T (columnSum p L) L) (L-3)=1 ∧
      carry (R (columnSum p L) L) (L-3)=1 ∧
      carry (columnSum p L) 3=1 ∧
      carry (T (columnSum p L) L) 3=0 ∧
      carry (R (columnSum p L) L) 3=0 ∧
      columnSum p L 3=14 ∧
      T (columnSum p L) L 3=9 ∧ R (columnSum p L) L 3=9 ∧
      columnSum g W 3=9 ∧
      carry (columnSum p L) (L-4)=0 ∧
      carry (T (columnSum p L) L) (L-4)=1 ∧
      carry (R (columnSum p L) L) (L-4)=1 ∧
      carry (columnSum p L) 4=1 ∧
      carry (T (columnSum p L) L) 4=0 ∧
      carry (R (columnSum p L) L) 4=0) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18
    ) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L
    ) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L ∧
        j+1<N ∧ j≤L-3-j ∧
        columnSum a N (j+1)=columnSum a N (L-3-j) ∧
        backCarry (columnSum a N) N (j+1)=carry (columnSum a N) (L-2-j) ∧
        carry (columnSum a N) (j+2)=(columnSum a N (j+1)+1)/10 ∧
        backCarry (columnSum a N) N (j+1)=
          (columnSum a N (j+1)+backCarry (columnSum a N) N (j+2))/10 ∧
        columnSum p L (j+1)=columnSum p L j+
          output (columnSum a N) (j+1)+backCarry (columnSum a N) N (j+1) ∧
        columnSum p L j≤columnSum p L (j+1) ∧
        columnSum p L (j+1)≤columnSum p L j+10 ∧
        columnSum p L j≠6 ∧
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8)
    ) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L ∧
        j+1<N ∧ j≤L-3-j ∧
        columnSum a N (j+1)=columnSum a N (L-3-j) ∧
        backCarry (columnSum a N) N (j+1)=carry (columnSum a N) (L-2-j) ∧
        carry (columnSum a N) (j+2)=(columnSum a N (j+1)+1)/10 ∧
        backCarry (columnSum a N) N (j+1)=
          (columnSum a N (j+1)+backCarry (columnSum a N) N (j+2))/10 ∧
        columnSum p L (j+1)=columnSum p L j+
          output (columnSum a N) (j+1)+backCarry (columnSum a N) N (j+1) ∧
        columnSum p L j≤columnSum p L (j+1) ∧
        columnSum p L (j+1)≤columnSum p L j+10 ∧
        columnSum p L j≠6 ∧
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8) ∧
        (columnSum p L j=7 → L=2*j+3 →
          N=2*j+2 ∧
          (columnSum a N) j=17 ∧ (columnSum a N) (j+1)=17 ∧ output (columnSum a N) (j+1)=8 ∧
          carry (columnSum a N) (j+2)=1 ∧ backCarry (columnSum a N) N (j+1)=1 ∧ backCarry (columnSum a N) N (j+2)=0 ∧
          (columnSum p L) (j+1)=16 ∧ T (columnSum p L) L j=16 ∧ R (columnSum p L) L j=13 ∧ (columnSum g W) j=6 ∧
          T (columnSum p L) L (j+1)=12 ∧ R (columnSum p L) L (j+1)=6 ∧ (columnSum g W) (j+1)=14 ∧
          carry (columnSum p L) (j+2)=1 ∧
          carry (T (columnSum p L) L) (j+1)=1 ∧ carry (T (columnSum p L) L) (j+2)=1 ∧
          carry (R (columnSum p L) L) (j+1)=1 ∧ carry (R (columnSum p L) L) (j+2)=0 ∧
          backCarry (columnSum p L) L (j+1)=1 ∧ backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=0 ∧
          (columnSum e ell) j=16 ∧ (columnSum e ell) (j+1)=11 ∧ (columnSum e ell) (j+2)=11 ∧
          carry (columnSum g W) (j+1)=0 ∧ carry (columnSum g W) (j+2)=1 ∧
          backCarry (columnSum g W) L j=0 ∧ backCarry (columnSum g W) L (j+1)=1 ∧
          carry (columnSum e ell) (j+1)=1 ∧ carry (columnSum e ell) (j+2)=1 ∧ carry (columnSum e ell) (j+3)=1 ∧
          (nextColumns (columnSum e ell) ell) j=13 ∧ (nextColumns (columnSum e ell) ell) (j+1)=4 ∧ (nextColumns (columnSum e ell) ell) (j+2)=4 ∧
          carry (nextColumns (columnSum e ell) ell) (j+1)=1 ∧ carry (nextColumns (columnSum e ell) ell) (j+2)=0 ∧ carry (nextColumns (columnSum e ell) ell) (j+3)=0 ∧
          backCarry (columnSum e ell) ell (j+2)=1 ∧ backCarry (nextColumns (columnSum e ell) ell) ell (j+2)=0 ∧
          DoubleLowGuard 11 2 1 ∧
          (∀ k, 3≤k → k≤N-4 → k≠j → k≠j+1 → (columnSum a N) k=9))
    ) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L ∧
        j+1<N ∧ j≤L-3-j ∧
        columnSum a N (j+1)=columnSum a N (L-3-j) ∧
        backCarry (columnSum a N) N (j+1)=carry (columnSum a N) (L-2-j) ∧
        carry (columnSum a N) (j+2)=(columnSum a N (j+1)+1)/10 ∧
        backCarry (columnSum a N) N (j+1)=
          (columnSum a N (j+1)+backCarry (columnSum a N) N (j+2))/10 ∧
        columnSum p L (j+1)=columnSum p L j+
          output (columnSum a N) (j+1)+backCarry (columnSum a N) N (j+1) ∧
        columnSum p L j≤columnSum p L (j+1) ∧
        columnSum p L (j+1)≤columnSum p L j+10 ∧
        columnSum p L j≠6 ∧
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8) ∧
        (columnSum p L j=7 → L=2*j+3 →
          N=2*j+2 ∧
          (columnSum a N) j=17 ∧ (columnSum a N) (j+1)=17 ∧ output (columnSum a N) (j+1)=8 ∧
          carry (columnSum a N) (j+2)=1 ∧ backCarry (columnSum a N) N (j+1)=1 ∧ backCarry (columnSum a N) N (j+2)=0 ∧
          (columnSum p L) (j+1)=16 ∧ T (columnSum p L) L j=16 ∧ R (columnSum p L) L j=13 ∧ (columnSum g W) j=6 ∧
          T (columnSum p L) L (j+1)=12 ∧ R (columnSum p L) L (j+1)=6 ∧ (columnSum g W) (j+1)=14 ∧
          carry (columnSum p L) (j+2)=1 ∧
          carry (T (columnSum p L) L) (j+1)=1 ∧ carry (T (columnSum p L) L) (j+2)=1 ∧
          carry (R (columnSum p L) L) (j+1)=1 ∧ carry (R (columnSum p L) L) (j+2)=0 ∧
          backCarry (columnSum p L) L (j+1)=1 ∧ backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=0 ∧
          (columnSum e ell) j=16 ∧ (columnSum e ell) (j+1)=11 ∧ (columnSum e ell) (j+2)=11 ∧
          carry (columnSum g W) (j+1)=0 ∧ carry (columnSum g W) (j+2)=1 ∧
          backCarry (columnSum g W) L j=0 ∧ backCarry (columnSum g W) L (j+1)=1 ∧
          carry (columnSum e ell) (j+1)=1 ∧ carry (columnSum e ell) (j+2)=1 ∧ carry (columnSum e ell) (j+3)=1 ∧
          (nextColumns (columnSum e ell) ell) j=13 ∧ (nextColumns (columnSum e ell) ell) (j+1)=4 ∧ (nextColumns (columnSum e ell) ell) (j+2)=4 ∧
          carry (nextColumns (columnSum e ell) ell) (j+1)=1 ∧ carry (nextColumns (columnSum e ell) ell) (j+2)=0 ∧ carry (nextColumns (columnSum e ell) ell) (j+3)=0 ∧
          backCarry (columnSum e ell) ell (j+2)=1 ∧ backCarry (nextColumns (columnSum e ell) ell) ell (j+2)=0 ∧
          DoubleLowGuard 11 2 1 ∧
          (∀ k, 3≤k → k≤N-4 → k≠j → k≠j+1 → (columnSum a N) k=9)) ∧
         4≤N ∧
         columnSum p L 0=1 ∧ columnSum p L 1=7 ∧
         columnSum a N 0=10 ∧ carry (columnSum a N) 1=1 ∧
         columnSum a N (N-1)=10 ∧
         columnSum a N (N-3)=4 ∧ columnSum a N (N-4)=9 ∧
         backCarry (columnSum a N) N (N-1)=1 ∧
         carry (columnSum a N) (N-2)=0 ∧
         carry (columnSum a N) (N-3)=1 ∧ carry (columnSum a N) (N-4)=1 ∧
         backCarry (columnSum a N) N (N-3)=0 ∧
         backCarry (columnSum a N) N (N-4)=0 ∧
         ((columnSum a N 1=6 ∧ columnSum a N (N-2)=6 ∧
           carry (columnSum a N) 2=0 ∧ backCarry (columnSum a N) N 1=0 ∧
           carry (columnSum a N) (N-1)=0 ∧
           backCarry (columnSum a N) N (N-2)=0) ∨
          (columnSum a N 1=15 ∧ columnSum a N (N-2)=15 ∧
           carry (columnSum a N) 2=1 ∧ backCarry (columnSum a N) N 1=1 ∧
           carry (columnSum a N) (N-1)=1 ∧
           backCarry (columnSum a N) N (N-2)=1))) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L ∧
        j+1<N ∧ j≤L-3-j ∧
        columnSum a N (j+1)=columnSum a N (L-3-j) ∧
        backCarry (columnSum a N) N (j+1)=carry (columnSum a N) (L-2-j) ∧
        carry (columnSum a N) (j+2)=(columnSum a N (j+1)+1)/10 ∧
        backCarry (columnSum a N) N (j+1)=
          (columnSum a N (j+1)+backCarry (columnSum a N) N (j+2))/10 ∧
        columnSum p L (j+1)=columnSum p L j+
          output (columnSum a N) (j+1)+backCarry (columnSum a N) N (j+1) ∧
        columnSum p L j≤columnSum p L (j+1) ∧
        columnSum p L (j+1)≤columnSum p L j+10 ∧
        columnSum p L j≠6 ∧
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8) ∧
        (columnSum p L j=7 → L=2*j+3 →
          N=2*j+2 ∧
          (columnSum a N) j=17 ∧ (columnSum a N) (j+1)=17 ∧ output (columnSum a N) (j+1)=8 ∧
          carry (columnSum a N) (j+2)=1 ∧ backCarry (columnSum a N) N (j+1)=1 ∧ backCarry (columnSum a N) N (j+2)=0 ∧
          (columnSum p L) (j+1)=16 ∧ T (columnSum p L) L j=16 ∧ R (columnSum p L) L j=13 ∧ (columnSum g W) j=6 ∧
          T (columnSum p L) L (j+1)=12 ∧ R (columnSum p L) L (j+1)=6 ∧ (columnSum g W) (j+1)=14 ∧
          carry (columnSum p L) (j+2)=1 ∧
          carry (T (columnSum p L) L) (j+1)=1 ∧ carry (T (columnSum p L) L) (j+2)=1 ∧
          carry (R (columnSum p L) L) (j+1)=1 ∧ carry (R (columnSum p L) L) (j+2)=0 ∧
          backCarry (columnSum p L) L (j+1)=1 ∧ backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=0 ∧
          (columnSum e ell) j=16 ∧ (columnSum e ell) (j+1)=11 ∧ (columnSum e ell) (j+2)=11 ∧
          carry (columnSum g W) (j+1)=0 ∧ carry (columnSum g W) (j+2)=1 ∧
          backCarry (columnSum g W) L j=0 ∧ backCarry (columnSum g W) L (j+1)=1 ∧
          carry (columnSum e ell) (j+1)=1 ∧ carry (columnSum e ell) (j+2)=1 ∧ carry (columnSum e ell) (j+3)=1 ∧
          (nextColumns (columnSum e ell) ell) j=13 ∧ (nextColumns (columnSum e ell) ell) (j+1)=4 ∧ (nextColumns (columnSum e ell) ell) (j+2)=4 ∧
          carry (nextColumns (columnSum e ell) ell) (j+1)=1 ∧ carry (nextColumns (columnSum e ell) ell) (j+2)=0 ∧ carry (nextColumns (columnSum e ell) ell) (j+3)=0 ∧
          backCarry (columnSum e ell) ell (j+2)=1 ∧ backCarry (nextColumns (columnSum e ell) ell) ell (j+2)=0 ∧
          DoubleLowGuard 11 2 1 ∧
          (∀ k, 3≤k → k≤N-4 → k≠j → k≠j+1 → (columnSum a N) k=9)) ∧
         4≤N ∧
         columnSum p L 0=1 ∧ columnSum p L 1=7 ∧
         columnSum a N 0=10 ∧ carry (columnSum a N) 1=1 ∧
         columnSum a N (N-1)=10 ∧
         columnSum a N (N-3)=4 ∧ columnSum a N (N-4)=9 ∧
         backCarry (columnSum a N) N (N-1)=1 ∧
         carry (columnSum a N) (N-2)=0 ∧
         carry (columnSum a N) (N-3)=1 ∧ carry (columnSum a N) (N-4)=1 ∧
         backCarry (columnSum a N) N (N-3)=0 ∧
         backCarry (columnSum a N) N (N-4)=0 ∧
         ((columnSum a N 1=6 ∧ columnSum a N (N-2)=6 ∧
           carry (columnSum a N) 2=0 ∧ backCarry (columnSum a N) N 1=0 ∧
           carry (columnSum a N) (N-1)=0 ∧
           backCarry (columnSum a N) N (N-2)=0) ∨
          (columnSum a N 1=15 ∧ columnSum a N (N-2)=15 ∧
           carry (columnSum a N) 2=1 ∧ backCarry (columnSum a N) N 1=1 ∧
           carry (columnSum a N) (N-1)=1 ∧
           backCarry (columnSum a N) N (N-2)=1)) ∧
        ∃ (b : Nat→Nat) (K : Nat),
          Canonical (orbit 196 (t-8)) b K ∧
          29≤K ∧ Admissible K (columnSum b K) ∧
          nextWidth (columnSum b K) K=N ∧ K=N ∧
          carry (columnSum b K) K=0 ∧
          (∀ i, i<N → nextColumns (columnSum b K) K i=columnSum a N i) ∧
          (t-8)+11≤4*K ∧ 2*K≤(t-8)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            14≤j ∧ K=2*j+2 ∧
              ((columnSum b K j=8 ∧ carry (columnSum b K) j=1 ∧
                carry (columnSum b K) (j+1)=0 ∧
                carry (columnSum b K) (j+2)=0) ∨
               (columnSum b K j=18 ∧ carry (columnSum b K) j=0 ∧
                carry (columnSum b K) (j+1)=1 ∧
                carry (columnSum b K) (j+2)=1)))
    ) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L ∧
        j+1<N ∧ j≤L-3-j ∧
        columnSum a N (j+1)=columnSum a N (L-3-j) ∧
        backCarry (columnSum a N) N (j+1)=carry (columnSum a N) (L-2-j) ∧
        carry (columnSum a N) (j+2)=(columnSum a N (j+1)+1)/10 ∧
        backCarry (columnSum a N) N (j+1)=
          (columnSum a N (j+1)+backCarry (columnSum a N) N (j+2))/10 ∧
        columnSum p L (j+1)=columnSum p L j+
          output (columnSum a N) (j+1)+backCarry (columnSum a N) N (j+1) ∧
        columnSum p L j≤columnSum p L (j+1) ∧
        columnSum p L (j+1)≤columnSum p L j+10 ∧
        columnSum p L j≠6 ∧
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8) ∧
        (columnSum p L j=7 → L=2*j+3 →
          N=2*j+2 ∧
          (columnSum a N) j=17 ∧ (columnSum a N) (j+1)=17 ∧ output (columnSum a N) (j+1)=8 ∧
          carry (columnSum a N) (j+2)=1 ∧ backCarry (columnSum a N) N (j+1)=1 ∧ backCarry (columnSum a N) N (j+2)=0 ∧
          (columnSum p L) (j+1)=16 ∧ T (columnSum p L) L j=16 ∧ R (columnSum p L) L j=13 ∧ (columnSum g W) j=6 ∧
          T (columnSum p L) L (j+1)=12 ∧ R (columnSum p L) L (j+1)=6 ∧ (columnSum g W) (j+1)=14 ∧
          carry (columnSum p L) (j+2)=1 ∧
          carry (T (columnSum p L) L) (j+1)=1 ∧ carry (T (columnSum p L) L) (j+2)=1 ∧
          carry (R (columnSum p L) L) (j+1)=1 ∧ carry (R (columnSum p L) L) (j+2)=0 ∧
          backCarry (columnSum p L) L (j+1)=1 ∧ backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=0 ∧
          (columnSum e ell) j=16 ∧ (columnSum e ell) (j+1)=11 ∧ (columnSum e ell) (j+2)=11 ∧
          carry (columnSum g W) (j+1)=0 ∧ carry (columnSum g W) (j+2)=1 ∧
          backCarry (columnSum g W) L j=0 ∧ backCarry (columnSum g W) L (j+1)=1 ∧
          carry (columnSum e ell) (j+1)=1 ∧ carry (columnSum e ell) (j+2)=1 ∧ carry (columnSum e ell) (j+3)=1 ∧
          (nextColumns (columnSum e ell) ell) j=13 ∧ (nextColumns (columnSum e ell) ell) (j+1)=4 ∧ (nextColumns (columnSum e ell) ell) (j+2)=4 ∧
          carry (nextColumns (columnSum e ell) ell) (j+1)=1 ∧ carry (nextColumns (columnSum e ell) ell) (j+2)=0 ∧ carry (nextColumns (columnSum e ell) ell) (j+3)=0 ∧
          backCarry (columnSum e ell) ell (j+2)=1 ∧ backCarry (nextColumns (columnSum e ell) ell) ell (j+2)=0 ∧
          DoubleLowGuard 11 2 1 ∧
          (∀ k, 3≤k → k≤N-4 → k≠j → k≠j+1 → (columnSum a N) k=9)) ∧
         4≤N ∧
         columnSum p L 0=1 ∧ columnSum p L 1=7 ∧
         columnSum a N 0=10 ∧ carry (columnSum a N) 1=1 ∧
         columnSum a N (N-1)=10 ∧
         columnSum a N (N-3)=4 ∧ columnSum a N (N-4)=9 ∧
         backCarry (columnSum a N) N (N-1)=1 ∧
         carry (columnSum a N) (N-2)=0 ∧
         carry (columnSum a N) (N-3)=1 ∧ carry (columnSum a N) (N-4)=1 ∧
         backCarry (columnSum a N) N (N-3)=0 ∧
         backCarry (columnSum a N) N (N-4)=0 ∧
         ((columnSum a N 1=6 ∧ columnSum a N (N-2)=6 ∧
           carry (columnSum a N) 2=0 ∧ backCarry (columnSum a N) N 1=0 ∧
           carry (columnSum a N) (N-1)=0 ∧
           backCarry (columnSum a N) N (N-2)=0) ∨
          (columnSum a N 1=15 ∧ columnSum a N (N-2)=15 ∧
           carry (columnSum a N) 2=1 ∧ backCarry (columnSum a N) N 1=1 ∧
           carry (columnSum a N) (N-1)=1 ∧
           backCarry (columnSum a N) N (N-2)=1)) ∧
        ∃ (b : Nat→Nat) (K : Nat),
          Canonical (orbit 196 (t-8)) b K ∧
          29≤K ∧ Admissible K (columnSum b K) ∧
          nextWidth (columnSum b K) K=N ∧ K=N ∧
          carry (columnSum b K) K=0 ∧
          (∀ i, i<N → nextColumns (columnSum b K) K i=columnSum a N i) ∧
          (t-8)+11≤4*K ∧ 2*K≤(t-8)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            14≤j ∧ K=2*j+2 ∧
              ((columnSum b K j=8 ∧ carry (columnSum b K) j=1 ∧
                carry (columnSum b K) (j+1)=0 ∧
                carry (columnSum b K) (j+2)=0) ∨
               (columnSum b K j=18 ∧ carry (columnSum b K) j=0 ∧
                carry (columnSum b K) (j+1)=1 ∧
                carry (columnSum b K) (j+2)=1))) ∧
             carry (columnSum b K) K=0 ∧ (columnSum b K) 0=5 ∧ carry (columnSum b K) 1=0 ∧ carry (columnSum b K) 2=0 ∧
      backCarry (columnSum b K) K 1=0 ∧ backCarry (columnSum b K) K 3=0 ∧
      ((columnSum a N 1=6 ∧ (columnSum b K) 1=3 ∧ (columnSum b K) 2=2 ∧ (columnSum b K) 3=4 ∧
        carry (columnSum b K) 3=0 ∧ carry (columnSum b K) 4=0 ∧
        backCarry (columnSum b K) K 2=0 ∧ backCarry (columnSum b K) K 4=1) ∨
       (columnSum a N 1=15 ∧ (columnSum b K) 1=7 ∧ (columnSum b K) 2=12 ∧ (columnSum b K) 3=4 ∧
        carry (columnSum b K) 3=1 ∧ carry (columnSum b K) 4=0 ∧
        backCarry (columnSum b K) K 2=1 ∧ backCarry (columnSum b K) K 4=0) ∨
       (columnSum a N 1=15 ∧ (columnSum b K) 1=7 ∧ (columnSum b K) 2=12 ∧ (columnSum b K) 3=9 ∧
        carry (columnSum b K) 3=1 ∧ carry (columnSum b K) 4=1 ∧
        backCarry (columnSum b K) K 2=1 ∧ backCarry (columnSum b K) K 4=0))) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L ∧
        j+1<N ∧ j≤L-3-j ∧
        columnSum a N (j+1)=columnSum a N (L-3-j) ∧
        backCarry (columnSum a N) N (j+1)=carry (columnSum a N) (L-2-j) ∧
        carry (columnSum a N) (j+2)=(columnSum a N (j+1)+1)/10 ∧
        backCarry (columnSum a N) N (j+1)=
          (columnSum a N (j+1)+backCarry (columnSum a N) N (j+2))/10 ∧
        columnSum p L (j+1)=columnSum p L j+
          output (columnSum a N) (j+1)+backCarry (columnSum a N) N (j+1) ∧
        columnSum p L j≤columnSum p L (j+1) ∧
        columnSum p L (j+1)≤columnSum p L j+10 ∧
        columnSum p L j≠6 ∧
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8) ∧
        (columnSum p L j=7 → L=2*j+3 →
          N=2*j+2 ∧
          (columnSum a N) j=17 ∧ (columnSum a N) (j+1)=17 ∧ output (columnSum a N) (j+1)=8 ∧
          carry (columnSum a N) (j+2)=1 ∧ backCarry (columnSum a N) N (j+1)=1 ∧ backCarry (columnSum a N) N (j+2)=0 ∧
          (columnSum p L) (j+1)=16 ∧ T (columnSum p L) L j=16 ∧ R (columnSum p L) L j=13 ∧ (columnSum g W) j=6 ∧
          T (columnSum p L) L (j+1)=12 ∧ R (columnSum p L) L (j+1)=6 ∧ (columnSum g W) (j+1)=14 ∧
          carry (columnSum p L) (j+2)=1 ∧
          carry (T (columnSum p L) L) (j+1)=1 ∧ carry (T (columnSum p L) L) (j+2)=1 ∧
          carry (R (columnSum p L) L) (j+1)=1 ∧ carry (R (columnSum p L) L) (j+2)=0 ∧
          backCarry (columnSum p L) L (j+1)=1 ∧ backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=0 ∧
          (columnSum e ell) j=16 ∧ (columnSum e ell) (j+1)=11 ∧ (columnSum e ell) (j+2)=11 ∧
          carry (columnSum g W) (j+1)=0 ∧ carry (columnSum g W) (j+2)=1 ∧
          backCarry (columnSum g W) L j=0 ∧ backCarry (columnSum g W) L (j+1)=1 ∧
          carry (columnSum e ell) (j+1)=1 ∧ carry (columnSum e ell) (j+2)=1 ∧ carry (columnSum e ell) (j+3)=1 ∧
          (nextColumns (columnSum e ell) ell) j=13 ∧ (nextColumns (columnSum e ell) ell) (j+1)=4 ∧ (nextColumns (columnSum e ell) ell) (j+2)=4 ∧
          carry (nextColumns (columnSum e ell) ell) (j+1)=1 ∧ carry (nextColumns (columnSum e ell) ell) (j+2)=0 ∧ carry (nextColumns (columnSum e ell) ell) (j+3)=0 ∧
          backCarry (columnSum e ell) ell (j+2)=1 ∧ backCarry (nextColumns (columnSum e ell) ell) ell (j+2)=0 ∧
          DoubleLowGuard 11 2 1 ∧
          (∀ k, 3≤k → k≤N-4 → k≠j → k≠j+1 → (columnSum a N) k=9)) ∧
         4≤N ∧
         columnSum p L 0=1 ∧ columnSum p L 1=7 ∧
         columnSum a N 0=10 ∧ carry (columnSum a N) 1=1 ∧
         columnSum a N (N-1)=10 ∧
         columnSum a N (N-3)=4 ∧ columnSum a N (N-4)=9 ∧
         backCarry (columnSum a N) N (N-1)=1 ∧
         carry (columnSum a N) (N-2)=0 ∧
         carry (columnSum a N) (N-3)=1 ∧ carry (columnSum a N) (N-4)=1 ∧
         backCarry (columnSum a N) N (N-3)=0 ∧
         backCarry (columnSum a N) N (N-4)=0 ∧
         ((columnSum a N 1=6 ∧ columnSum a N (N-2)=6 ∧
           carry (columnSum a N) 2=0 ∧ backCarry (columnSum a N) N 1=0 ∧
           carry (columnSum a N) (N-1)=0 ∧
           backCarry (columnSum a N) N (N-2)=0) ∨
          (columnSum a N 1=15 ∧ columnSum a N (N-2)=15 ∧
           carry (columnSum a N) 2=1 ∧ backCarry (columnSum a N) N 1=1 ∧
           carry (columnSum a N) (N-1)=1 ∧
           backCarry (columnSum a N) N (N-2)=1)) ∧
        ∃ (b : Nat→Nat) (K : Nat),
          Canonical (orbit 196 (t-8)) b K ∧
          29≤K ∧ Admissible K (columnSum b K) ∧
          nextWidth (columnSum b K) K=N ∧ K=N ∧
          carry (columnSum b K) K=0 ∧
          (∀ i, i<N → nextColumns (columnSum b K) K i=columnSum a N i) ∧
          (t-8)+11≤4*K ∧ 2*K≤(t-8)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            14≤j ∧ K=2*j+2 ∧
              ((columnSum b K j=8 ∧ carry (columnSum b K) j=1 ∧
                carry (columnSum b K) (j+1)=0 ∧
                carry (columnSum b K) (j+2)=0) ∨
               (columnSum b K j=18 ∧ carry (columnSum b K) j=0 ∧
                carry (columnSum b K) (j+1)=1 ∧
                carry (columnSum b K) (j+2)=1))) ∧
             carry (columnSum b K) K=0 ∧ (columnSum b K) 0=5 ∧ carry (columnSum b K) 1=0 ∧ carry (columnSum b K) 2=0 ∧
      backCarry (columnSum b K) K 1=0 ∧ backCarry (columnSum b K) K 3=0 ∧
      ((columnSum a N 1=6 ∧ (columnSum b K) 1=3 ∧ (columnSum b K) 2=2 ∧ (columnSum b K) 3=4 ∧
        carry (columnSum b K) 3=0 ∧ carry (columnSum b K) 4=0 ∧
        backCarry (columnSum b K) K 2=0 ∧ backCarry (columnSum b K) K 4=1) ∨
       (columnSum a N 1=15 ∧ (columnSum b K) 1=7 ∧ (columnSum b K) 2=12 ∧ (columnSum b K) 3=4 ∧
        carry (columnSum b K) 3=1 ∧ carry (columnSum b K) 4=0 ∧
        backCarry (columnSum b K) K 2=1 ∧ backCarry (columnSum b K) K 4=0) ∨
       (columnSum a N 1=15 ∧ (columnSum b K) 1=7 ∧ (columnSum b K) 2=12 ∧ (columnSum b K) 3=9 ∧
        carry (columnSum b K) 3=1 ∧ carry (columnSum b K) 4=1 ∧
        backCarry (columnSum b K) K 2=1 ∧ backCarry (columnSum b K) K 4=0))
      ∧ (∀ k, 3≤k → k<j →
        carry (columnSum b K) k+backCarry (columnSum b K) K (k+1)=1 ∧
          (((columnSum b K) k=4 ∧ carry (columnSum b K) (k+1)=0 ∧
              backCarry (columnSum b K) K k=0) ∨
           ((columnSum b K) k=9 ∧ carry (columnSum b K) (k+1)=carry (columnSum b K) k ∧
              backCarry (columnSum b K) K k=backCarry (columnSum b K) K (k+1)) ∨
           ((columnSum b K) k=14 ∧ carry (columnSum b K) (k+1)=1 ∧
              backCarry (columnSum b K) K k=1)))
      ∧ (columnSum p L j=7 → L=2*j+3 →
        (((columnSum b K) j=8 ∧ carry (columnSum b K) (j-1)=1 ∧
           (((columnSum b K) (j-1)=9 ∧ backCarry (columnSum b K) K (j-1)=0) ∨
            ((columnSum b K) (j-1)=14 ∧ backCarry (columnSum b K) K (j-1)=1))) ∨
         ((columnSum b K) j=18 ∧ carry (columnSum b K) (j-1)=0 ∧
           (((columnSum b K) (j-1)=4 ∧ backCarry (columnSum b K) K (j-1)=0) ∨
            ((columnSum b K) (j-1)=9 ∧ backCarry (columnSum b K) K (j-1)=1)))))) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L ∧
        j+1<N ∧ j≤L-3-j ∧
        columnSum a N (j+1)=columnSum a N (L-3-j) ∧
        backCarry (columnSum a N) N (j+1)=carry (columnSum a N) (L-2-j) ∧
        carry (columnSum a N) (j+2)=(columnSum a N (j+1)+1)/10 ∧
        backCarry (columnSum a N) N (j+1)=
          (columnSum a N (j+1)+backCarry (columnSum a N) N (j+2))/10 ∧
        columnSum p L (j+1)=columnSum p L j+
          output (columnSum a N) (j+1)+backCarry (columnSum a N) N (j+1) ∧
        columnSum p L j≤columnSum p L (j+1) ∧
        columnSum p L (j+1)≤columnSum p L j+10 ∧
        columnSum p L j≠6 ∧
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8) ∧
        (columnSum p L j=7 → L=2*j+3 →
          N=2*j+2 ∧
          (columnSum a N) j=17 ∧ (columnSum a N) (j+1)=17 ∧ output (columnSum a N) (j+1)=8 ∧
          carry (columnSum a N) (j+2)=1 ∧ backCarry (columnSum a N) N (j+1)=1 ∧ backCarry (columnSum a N) N (j+2)=0 ∧
          (columnSum p L) (j+1)=16 ∧ T (columnSum p L) L j=16 ∧ R (columnSum p L) L j=13 ∧ (columnSum g W) j=6 ∧
          T (columnSum p L) L (j+1)=12 ∧ R (columnSum p L) L (j+1)=6 ∧ (columnSum g W) (j+1)=14 ∧
          carry (columnSum p L) (j+2)=1 ∧
          carry (T (columnSum p L) L) (j+1)=1 ∧ carry (T (columnSum p L) L) (j+2)=1 ∧
          carry (R (columnSum p L) L) (j+1)=1 ∧ carry (R (columnSum p L) L) (j+2)=0 ∧
          backCarry (columnSum p L) L (j+1)=1 ∧ backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=0 ∧
          (columnSum e ell) j=16 ∧ (columnSum e ell) (j+1)=11 ∧ (columnSum e ell) (j+2)=11 ∧
          carry (columnSum g W) (j+1)=0 ∧ carry (columnSum g W) (j+2)=1 ∧
          backCarry (columnSum g W) L j=0 ∧ backCarry (columnSum g W) L (j+1)=1 ∧
          carry (columnSum e ell) (j+1)=1 ∧ carry (columnSum e ell) (j+2)=1 ∧ carry (columnSum e ell) (j+3)=1 ∧
          (nextColumns (columnSum e ell) ell) j=13 ∧ (nextColumns (columnSum e ell) ell) (j+1)=4 ∧ (nextColumns (columnSum e ell) ell) (j+2)=4 ∧
          carry (nextColumns (columnSum e ell) ell) (j+1)=1 ∧ carry (nextColumns (columnSum e ell) ell) (j+2)=0 ∧ carry (nextColumns (columnSum e ell) ell) (j+3)=0 ∧
          backCarry (columnSum e ell) ell (j+2)=1 ∧ backCarry (nextColumns (columnSum e ell) ell) ell (j+2)=0 ∧
          DoubleLowGuard 11 2 1 ∧
          (∀ k, 3≤k → k≤N-4 → k≠j → k≠j+1 → (columnSum a N) k=9)) ∧
         4≤N ∧
         columnSum p L 0=1 ∧ columnSum p L 1=7 ∧
         columnSum a N 0=10 ∧ carry (columnSum a N) 1=1 ∧
         columnSum a N (N-1)=10 ∧
         columnSum a N (N-3)=4 ∧ columnSum a N (N-4)=9 ∧
         backCarry (columnSum a N) N (N-1)=1 ∧
         carry (columnSum a N) (N-2)=0 ∧
         carry (columnSum a N) (N-3)=1 ∧ carry (columnSum a N) (N-4)=1 ∧
         backCarry (columnSum a N) N (N-3)=0 ∧
         backCarry (columnSum a N) N (N-4)=0 ∧
         ((columnSum a N 1=6 ∧ columnSum a N (N-2)=6 ∧
           carry (columnSum a N) 2=0 ∧ backCarry (columnSum a N) N 1=0 ∧
           carry (columnSum a N) (N-1)=0 ∧
           backCarry (columnSum a N) N (N-2)=0) ∨
          (columnSum a N 1=15 ∧ columnSum a N (N-2)=15 ∧
           carry (columnSum a N) 2=1 ∧ backCarry (columnSum a N) N 1=1 ∧
           carry (columnSum a N) (N-1)=1 ∧
           backCarry (columnSum a N) N (N-2)=1)) ∧
        ∃ (b : Nat→Nat) (K : Nat),
          Canonical (orbit 196 (t-8)) b K ∧
          29≤K ∧ Admissible K (columnSum b K) ∧
          nextWidth (columnSum b K) K=N ∧ K=N ∧
          carry (columnSum b K) K=0 ∧
          (∀ i, i<N → nextColumns (columnSum b K) K i=columnSum a N i) ∧
          (t-8)+11≤4*K ∧ 2*K≤(t-8)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            14≤j ∧ K=2*j+2 ∧
              ((columnSum b K j=8 ∧ carry (columnSum b K) j=1 ∧
                carry (columnSum b K) (j+1)=0 ∧
                carry (columnSum b K) (j+2)=0) ∨
               (columnSum b K j=18 ∧ carry (columnSum b K) j=0 ∧
                carry (columnSum b K) (j+1)=1 ∧
                carry (columnSum b K) (j+2)=1))) ∧
             carry (columnSum b K) K=0 ∧ (columnSum b K) 0=5 ∧ carry (columnSum b K) 1=0 ∧ carry (columnSum b K) 2=0 ∧
      backCarry (columnSum b K) K 1=0 ∧ backCarry (columnSum b K) K 3=0 ∧
      ((columnSum a N 1=6 ∧ (columnSum b K) 1=3 ∧ (columnSum b K) 2=2 ∧ (columnSum b K) 3=4 ∧
        carry (columnSum b K) 3=0 ∧ carry (columnSum b K) 4=0 ∧
        backCarry (columnSum b K) K 2=0 ∧ backCarry (columnSum b K) K 4=1) ∨
       (columnSum a N 1=15 ∧ (columnSum b K) 1=7 ∧ (columnSum b K) 2=12 ∧ (columnSum b K) 3=4 ∧
        carry (columnSum b K) 3=1 ∧ carry (columnSum b K) 4=0 ∧
        backCarry (columnSum b K) K 2=1 ∧ backCarry (columnSum b K) K 4=0) ∨
       (columnSum a N 1=15 ∧ (columnSum b K) 1=7 ∧ (columnSum b K) 2=12 ∧ (columnSum b K) 3=9 ∧
        carry (columnSum b K) 3=1 ∧ carry (columnSum b K) 4=1 ∧
        backCarry (columnSum b K) K 2=1 ∧ backCarry (columnSum b K) K 4=0))
      ∧ (∀ k, 3≤k → k<j →
        carry (columnSum b K) k+backCarry (columnSum b K) K (k+1)=1 ∧
          (((columnSum b K) k=4 ∧ carry (columnSum b K) (k+1)=0 ∧
              backCarry (columnSum b K) K k=0) ∨
           ((columnSum b K) k=9 ∧ carry (columnSum b K) (k+1)=carry (columnSum b K) k ∧
              backCarry (columnSum b K) K k=backCarry (columnSum b K) K (k+1)) ∨
           ((columnSum b K) k=14 ∧ carry (columnSum b K) (k+1)=1 ∧
              backCarry (columnSum b K) K k=1)))
      ∧ (columnSum p L j=7 → L=2*j+3 →
        (((columnSum b K) j=8 ∧ carry (columnSum b K) (j-1)=1 ∧
           (((columnSum b K) (j-1)=9 ∧ backCarry (columnSum b K) K (j-1)=0) ∨
            ((columnSum b K) (j-1)=14 ∧ backCarry (columnSum b K) K (j-1)=1))) ∨
         ((columnSum b K) j=18 ∧ carry (columnSum b K) (j-1)=0 ∧
           (((columnSum b K) (j-1)=4 ∧ backCarry (columnSum b K) K (j-1)=0) ∨
            ((columnSum b K) (j-1)=9 ∧ backCarry (columnSum b K) K (j-1)=1))))) ∧
        (columnSum p L j=7 → L=2*j+3 →
          ((columnSum b K 0=5 ∧ columnSum b K 1=3 ∧ columnSum b K 2=2 ∧ columnSum b K 3=4 ∧ columnSum b K 4=9 ∧
            carry (columnSum b K) 5=0 ∧ backCarry (columnSum b K) K 5=1) ∨
           (columnSum b K 0=5 ∧ columnSum b K 1=3 ∧ columnSum b K 2=2 ∧ columnSum b K 3=4 ∧ columnSum b K 4=14 ∧
            carry (columnSum b K) 5=1 ∧ backCarry (columnSum b K) K 5=1) ∨
           (columnSum b K 0=5 ∧ columnSum b K 1=7 ∧ columnSum b K 2=12 ∧ columnSum b K 3=4 ∧ columnSum b K 4=4 ∧
            carry (columnSum b K) 5=0 ∧ backCarry (columnSum b K) K 5=1) ∨
           (columnSum b K 0=5 ∧ columnSum b K 1=7 ∧ columnSum b K 2=12 ∧ columnSum b K 3=9 ∧ columnSum b K 4=4 ∧
            carry (columnSum b K) 5=0 ∧ backCarry (columnSum b K) K 5=0) ∨
           (columnSum b K 0=5 ∧ columnSum b K 1=7 ∧ columnSum b K 2=12 ∧ columnSum b K 3=9 ∧ columnSum b K 4=9 ∧
            carry (columnSum b K) 5=1 ∧ backCarry (columnSum b K) K 5=0)))) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L ∧
        j+1<N ∧ j≤L-3-j ∧
        columnSum a N (j+1)=columnSum a N (L-3-j) ∧
        backCarry (columnSum a N) N (j+1)=carry (columnSum a N) (L-2-j) ∧
        carry (columnSum a N) (j+2)=(columnSum a N (j+1)+1)/10 ∧
        backCarry (columnSum a N) N (j+1)=
          (columnSum a N (j+1)+backCarry (columnSum a N) N (j+2))/10 ∧
        columnSum p L (j+1)=columnSum p L j+
          output (columnSum a N) (j+1)+backCarry (columnSum a N) N (j+1) ∧
        columnSum p L j≤columnSum p L (j+1) ∧
        columnSum p L (j+1)≤columnSum p L j+10 ∧
        columnSum p L j≠6 ∧
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8) ∧
        (columnSum p L j=7 → L=2*j+3 →
          N=2*j+2 ∧
          (columnSum a N) j=17 ∧ (columnSum a N) (j+1)=17 ∧ output (columnSum a N) (j+1)=8 ∧
          carry (columnSum a N) (j+2)=1 ∧ backCarry (columnSum a N) N (j+1)=1 ∧ backCarry (columnSum a N) N (j+2)=0 ∧
          (columnSum p L) (j+1)=16 ∧ T (columnSum p L) L j=16 ∧ R (columnSum p L) L j=13 ∧ (columnSum g W) j=6 ∧
          T (columnSum p L) L (j+1)=12 ∧ R (columnSum p L) L (j+1)=6 ∧ (columnSum g W) (j+1)=14 ∧
          carry (columnSum p L) (j+2)=1 ∧
          carry (T (columnSum p L) L) (j+1)=1 ∧ carry (T (columnSum p L) L) (j+2)=1 ∧
          carry (R (columnSum p L) L) (j+1)=1 ∧ carry (R (columnSum p L) L) (j+2)=0 ∧
          backCarry (columnSum p L) L (j+1)=1 ∧ backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=0 ∧
          (columnSum e ell) j=16 ∧ (columnSum e ell) (j+1)=11 ∧ (columnSum e ell) (j+2)=11 ∧
          carry (columnSum g W) (j+1)=0 ∧ carry (columnSum g W) (j+2)=1 ∧
          backCarry (columnSum g W) L j=0 ∧ backCarry (columnSum g W) L (j+1)=1 ∧
          carry (columnSum e ell) (j+1)=1 ∧ carry (columnSum e ell) (j+2)=1 ∧ carry (columnSum e ell) (j+3)=1 ∧
          (nextColumns (columnSum e ell) ell) j=13 ∧ (nextColumns (columnSum e ell) ell) (j+1)=4 ∧ (nextColumns (columnSum e ell) ell) (j+2)=4 ∧
          carry (nextColumns (columnSum e ell) ell) (j+1)=1 ∧ carry (nextColumns (columnSum e ell) ell) (j+2)=0 ∧ carry (nextColumns (columnSum e ell) ell) (j+3)=0 ∧
          backCarry (columnSum e ell) ell (j+2)=1 ∧ backCarry (nextColumns (columnSum e ell) ell) ell (j+2)=0 ∧
          DoubleLowGuard 11 2 1 ∧
          (∀ k, 3≤k → k≤N-4 → k≠j → k≠j+1 → (columnSum a N) k=9)) ∧
         4≤N ∧
         columnSum p L 0=1 ∧ columnSum p L 1=7 ∧
         columnSum a N 0=10 ∧ carry (columnSum a N) 1=1 ∧
         columnSum a N (N-1)=10 ∧
         columnSum a N (N-3)=4 ∧ columnSum a N (N-4)=9 ∧
         backCarry (columnSum a N) N (N-1)=1 ∧
         carry (columnSum a N) (N-2)=0 ∧
         carry (columnSum a N) (N-3)=1 ∧ carry (columnSum a N) (N-4)=1 ∧
         backCarry (columnSum a N) N (N-3)=0 ∧
         backCarry (columnSum a N) N (N-4)=0 ∧
         ((columnSum a N 1=6 ∧ columnSum a N (N-2)=6 ∧
           carry (columnSum a N) 2=0 ∧ backCarry (columnSum a N) N 1=0 ∧
           carry (columnSum a N) (N-1)=0 ∧
           backCarry (columnSum a N) N (N-2)=0) ∨
          (columnSum a N 1=15 ∧ columnSum a N (N-2)=15 ∧
           carry (columnSum a N) 2=1 ∧ backCarry (columnSum a N) N 1=1 ∧
           carry (columnSum a N) (N-1)=1 ∧
           backCarry (columnSum a N) N (N-2)=1)) ∧
        ∃ (b : Nat→Nat) (K : Nat),
          Canonical (orbit 196 (t-8)) b K ∧
          29≤K ∧ Admissible K (columnSum b K) ∧
          nextWidth (columnSum b K) K=N ∧ K=N ∧
          carry (columnSum b K) K=0 ∧
          (∀ i, i<N → nextColumns (columnSum b K) K i=columnSum a N i) ∧
          (t-8)+11≤4*K ∧ 2*K≤(t-8)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            14≤j ∧ K=2*j+2 ∧
              ((columnSum b K j=8 ∧ carry (columnSum b K) j=1 ∧
                carry (columnSum b K) (j+1)=0 ∧
                carry (columnSum b K) (j+2)=0) ∨
               (columnSum b K j=18 ∧ carry (columnSum b K) j=0 ∧
                carry (columnSum b K) (j+1)=1 ∧
                carry (columnSum b K) (j+2)=1))) ∧
             carry (columnSum b K) K=0 ∧ (columnSum b K) 0=5 ∧ carry (columnSum b K) 1=0 ∧ carry (columnSum b K) 2=0 ∧
      backCarry (columnSum b K) K 1=0 ∧ backCarry (columnSum b K) K 3=0 ∧
      ((columnSum a N 1=6 ∧ (columnSum b K) 1=3 ∧ (columnSum b K) 2=2 ∧ (columnSum b K) 3=4 ∧
        carry (columnSum b K) 3=0 ∧ carry (columnSum b K) 4=0 ∧
        backCarry (columnSum b K) K 2=0 ∧ backCarry (columnSum b K) K 4=1) ∨
       (columnSum a N 1=15 ∧ (columnSum b K) 1=7 ∧ (columnSum b K) 2=12 ∧ (columnSum b K) 3=4 ∧
        carry (columnSum b K) 3=1 ∧ carry (columnSum b K) 4=0 ∧
        backCarry (columnSum b K) K 2=1 ∧ backCarry (columnSum b K) K 4=0) ∨
       (columnSum a N 1=15 ∧ (columnSum b K) 1=7 ∧ (columnSum b K) 2=12 ∧ (columnSum b K) 3=9 ∧
        carry (columnSum b K) 3=1 ∧ carry (columnSum b K) 4=1 ∧
        backCarry (columnSum b K) K 2=1 ∧ backCarry (columnSum b K) K 4=0))
      ∧ (∀ k, 3≤k → k<j →
        carry (columnSum b K) k+backCarry (columnSum b K) K (k+1)=1 ∧
          (((columnSum b K) k=4 ∧ carry (columnSum b K) (k+1)=0 ∧
              backCarry (columnSum b K) K k=0) ∨
           ((columnSum b K) k=9 ∧ carry (columnSum b K) (k+1)=carry (columnSum b K) k ∧
              backCarry (columnSum b K) K k=backCarry (columnSum b K) K (k+1)) ∨
           ((columnSum b K) k=14 ∧ carry (columnSum b K) (k+1)=1 ∧
              backCarry (columnSum b K) K k=1)))
      ∧ (columnSum p L j=7 → L=2*j+3 →
        (((columnSum b K) j=8 ∧ carry (columnSum b K) (j-1)=1 ∧
           (((columnSum b K) (j-1)=9 ∧ backCarry (columnSum b K) K (j-1)=0) ∨
            ((columnSum b K) (j-1)=14 ∧ backCarry (columnSum b K) K (j-1)=1))) ∨
         ((columnSum b K) j=18 ∧ carry (columnSum b K) (j-1)=0 ∧
           (((columnSum b K) (j-1)=4 ∧ backCarry (columnSum b K) K (j-1)=0) ∨
            ((columnSum b K) (j-1)=9 ∧ backCarry (columnSum b K) K (j-1)=1))))) ∧
        (columnSum p L j=7 → L=2*j+3 →
          ((columnSum b K 0=5 ∧ columnSum b K 1=3 ∧ columnSum b K 2=2 ∧ columnSum b K 3=4 ∧ columnSum b K 4=9 ∧
            carry (columnSum b K) 5=0 ∧ backCarry (columnSum b K) K 5=1) ∨
           (columnSum b K 0=5 ∧ columnSum b K 1=3 ∧ columnSum b K 2=2 ∧ columnSum b K 3=4 ∧ columnSum b K 4=14 ∧
            carry (columnSum b K) 5=1 ∧ backCarry (columnSum b K) K 5=1) ∨
           (columnSum b K 0=5 ∧ columnSum b K 1=7 ∧ columnSum b K 2=12 ∧ columnSum b K 3=4 ∧ columnSum b K 4=4 ∧
            carry (columnSum b K) 5=0 ∧ backCarry (columnSum b K) K 5=1) ∨
           (columnSum b K 0=5 ∧ columnSum b K 1=7 ∧ columnSum b K 2=12 ∧ columnSum b K 3=9 ∧ columnSum b K 4=4 ∧
            carry (columnSum b K) 5=0 ∧ backCarry (columnSum b K) K 5=0) ∨
           (columnSum b K 0=5 ∧ columnSum b K 1=7 ∧ columnSum b K 2=12 ∧ columnSum b K 3=9 ∧ columnSum b K 4=9 ∧
            carry (columnSum b K) 5=1 ∧ backCarry (columnSum b K) K 5=0))) ∧
        (columnSum p L j=7 → L=2*j+3 →
          (columnSum b K 0=5 ∧ columnSum b K 1=7 ∧
           columnSum b K 2=12 ∧ columnSum b K 3=9 ∧
           ((columnSum b K 4=4 ∧ carry (columnSum b K) 5=0 ∧
             backCarry (columnSum b K) K 5=0) ∨
            (columnSum b K 4=9 ∧ carry (columnSum b K) 5=1 ∧
             backCarry (columnSum b K) K 5=0))) ∧
          (columnSum a N 1=15 ∧ carry (columnSum b K) 3=1 ∧
           carry (columnSum b K) 4=1 ∧
           backCarry (columnSum b K) K 2=1 ∧
           backCarry (columnSum b K) K 4=0)) := by
  have hParent := Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierFiveWords.global_not_nine_three_nongrowing_zero_ten_earlier_five_words
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hGTen
  obtain ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,hALowThree,
    hALowFour,hABTwo,hABThree,hABFour,j,hj4,hjL,hNot,hPrefix,
    hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,hUL,hUB,hTL,
    hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,hGNot3,hGNot8,hGNot12,hGuard,hENot3,
    hENot8,hENot13,hENot18,hHalf,hNextN,hMirrorOrder,hMirror,hABNextIndex,hALowNext,
    hABNextRec,hIncoming,hLower,hUpper,hNoSix,hRemaining,hSevenMid,hN4,hUZero,
    hUOne,hAZero,hALowOne,hMirrorZero,hMirrorTwo,hMirrorThree,hBackLast,hLowLastTwo,hLowLastThree,
    hLowLastFour,hBackLastThree,hBackLastFour,hFringePhases,b,K,hb,hK29,hB,
    hNextWidth,hKN,hZeroB,hBToA,hKLower,hKUpper,hMidB,hBTerminal,hBZero,
    hBLowOne,hBLowTwo,hBBackOne,hBBackThree,hBFringeRows,hBNineStrip,hBCenterNeighbors,hBFiveWords⟩ :=
    hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen
  refine ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,hALowThree,
    hALowFour,hABTwo,hABThree,hABFour,j,hj4,hjL,hNot,hPrefix,
    hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,hUL,hUB,hTL,
    hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,hGNot3,hGNot8,hGNot12,hGuard,hENot3,
    hENot8,hENot13,hENot18,hHalf,hNextN,hMirrorOrder,hMirror,hABNextIndex,hALowNext,
    hABNextRec,hIncoming,hLower,hUpper,hNoSix,hRemaining,hSevenMid,hN4,hUZero,
    hUOne,hAZero,hALowOne,hMirrorZero,hMirrorTwo,hMirrorThree,hBackLast,hLowLastTwo,hLowLastThree,
    hLowLastFour,hBackLastThree,hBackLastFour,hFringePhases,b,K,hb,hK29,hB,
    hNextWidth,hKN,hZeroB,hBToA,hKLower,hKUpper,hMidB,hBTerminal,hBZero,
    hBLowOne,hBLowTwo,hBBackOne,hBBackThree,hBFringeRows,hBNineStrip,hBCenterNeighbors,hBFiveWords,?_⟩
  intro hSeven hMinimal
  obtain ⟨hRankFirst,hRankSecond,hRankThird⟩ := rank_lookups
  have hTwo :
      columnSum b K 0=5 ∧ columnSum b K 1=7 ∧
      columnSum b K 2=12 ∧ columnSum b K 3=9 ∧
      ((columnSum b K 4=4 ∧ carry (columnSum b K) 5=0 ∧
        backCarry (columnSum b K) K 5=0) ∨
       (columnSum b K 4=9 ∧ carry (columnSum b K) 5=1 ∧
        backCarry (columnSum b K) K 5=0)) := by
    rcases hBFiveWords hSeven hMinimal with
      ⟨h0,h1,h2,h3,h4,_hLow5,_hBack5⟩ |
      ⟨h0,h1,h2,h3,h4,_hLow5,_hBack5⟩ |
      ⟨h0,h1,h2,h3,h4,_hLow5,_hBack5⟩ |
      ⟨h0,h1,h2,h3,h4,hLow5,hBack5⟩ |
      ⟨h0,h1,h2,h3,h4,hLow5,hBack5⟩
    · have hWord : wordPrefix (columnSum b K) 5=[5,3,2,4,9] := by
        change [columnSum b K 0,columnSum b K 1,columnSum b K 2,
          columnSum b K 3,columnSum b K 4]=[5,3,2,4,9]
        rw [h0,h1,h2,h3,h4]
      exact False.elim (actual_prefix_not_ranked t K b hb hCommon.1 hK29
        [5,3,2,4,9] 2 hRankFirst (by decide : 2≤4) hWord)
    · have hWord : wordPrefix (columnSum b K) 5=[5,3,2,4,14] := by
        change [columnSum b K 0,columnSum b K 1,columnSum b K 2,
          columnSum b K 3,columnSum b K 4]=[5,3,2,4,14]
        rw [h0,h1,h2,h3,h4]
      exact False.elim (actual_prefix_not_ranked t K b hb hCommon.1 hK29
        [5,3,2,4,14] 2 hRankSecond (by decide : 2≤4) hWord)
    · have hWord : wordPrefix (columnSum b K) 5=[5,7,12,4,4] := by
        change [columnSum b K 0,columnSum b K 1,columnSum b K 2,
          columnSum b K 3,columnSum b K 4]=[5,7,12,4,4]
        rw [h0,h1,h2,h3,h4]
      exact False.elim (actual_prefix_not_ranked t K b hb hCommon.1 hK29
        [5,7,12,4,4] 4 hRankThird (by decide : 4≤4) hWord)
    · exact ⟨h0,h1,h2,h3,Or.inl ⟨h4,hLow5,hBack5⟩⟩
    · exact ⟨h0,h1,h2,h3,Or.inr ⟨h4,hLow5,hBack5⟩⟩
  have hThree : columnSum b K 3=9 := hTwo.2.2.2.1
  have hPhase :
      columnSum a N 1=15 ∧ carry (columnSum b K) 3=1 ∧
      carry (columnSum b K) 4=1 ∧
      backCarry (columnSum b K) K 2=1 ∧
      backCarry (columnSum b K) K 4=0 := by
    rcases hBFringeRows with
      ⟨_hAOne,_hBOne,_hBTwo,hBThree,_hLowThree,_hLowFour,_hBackTwo,_hBackFour⟩ |
      ⟨_hAOne,_hBOne,_hBTwo,hBThree,_hLowThree,_hLowFour,_hBackTwo,_hBackFour⟩ |
      ⟨hAOne,_hBOne,_hBTwo,_hBThree,hLowThree,hLowFour,hBackTwo,hBackFour⟩
    · exact False.elim ((by decide : (4:Nat)≠9) (hBThree.symm.trans hThree))
    · exact False.elim ((by decide : (4:Nat)≠9) (hBThree.symm.trans hThree))
    · exact ⟨hAOne,hLowThree,hLowFour,hBackTwo,hBackFour⟩
  exact ⟨hTwo,hPhase⟩

#print axioms global_not_nine_three_nongrowing_zero_ten_earlier_two_words
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierTwoWords
