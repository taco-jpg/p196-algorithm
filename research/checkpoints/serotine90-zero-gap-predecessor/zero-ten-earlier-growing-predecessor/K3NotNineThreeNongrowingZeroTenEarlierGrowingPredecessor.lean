import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierTwoWords
import P196.Direct196Nongrowth.TwoEarlierPrefixesForcedGrowing

/-!
SOURCE_ONLY_UNCOMPILED.
Retain the entire actual two-word result and all SAME99 returned fields.
Attach a canonical predecessor C at t-9 using the existing numeric width
bounds. In the existing seven/minimal-width subcase, its forced-growing
prefix is correlated with SAME B; the odd center and reflected carries
use the same C and j. No new original-domain caller premise is added.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierGrowingPredecessor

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

private theorem ninth_clock (t : Nat) (ht : 110≤t) :
    3≤t-8 ∧ (t-8)-1=t-9 := by
  omega

private theorem ninth_width (t M : Nat)
    (ht : 110≤t) (hLower : (t-9)+11≤4*M) : 28≤M := by
  omega

private theorem odd_center_indices (M K j : Nat)
    (hWidth : K=M+1) (hMiddle : K=2*j+2) :
    M=2*j+1 ∧ j<M ∧ j=M-1-j ∧ M-j=j+1 ∧ M-(j+1)=j := by
  omega

theorem global_not_nine_three_nongrowing_zero_ten_earlier_growing_predecessor (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (((    ((   ((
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
           backCarry (columnSum b K) K 4=0))) ∧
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
           backCarry (columnSum b K) K 4=0)) ∧
        ∃ (c : Nat→Nat) (M : Nat),
          Canonical (orbit 196 (t-9)) c M ∧ 28≤M ∧
          Admissible M (columnSum c M) ∧
          (t-9)+11≤4*M ∧ 2*M≤(t-9)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum c M) M = 1 ∧ K = M + 1 ∧
    (∀ i, i < K → nextColumns (columnSum c M) M i = columnSum b K i) ∧
    columnSum c M 0 = 14 ∧ columnSum c M 1 = 2 ∧
    columnSum c M 2 = 9 ∧ columnSum c M 3 = 9 ∧
    ((columnSum b K 4 = 4 ∧ columnSum c M 4 = 14) ∨
      (columnSum b K 4 = 9 ∧ columnSum c M 4 = 9)) ∧
    carry (columnSum c M) 3 = 0 ∧ backCarry (columnSum c M) M 3 = 1 ∧
    backCarry (columnSum b K) K 3 = 0 ∧
    nextColumns (columnSum b K) K 3 ≠ 0) ∧
            M=2*j+1 ∧ columnSum c M j % 2=0 ∧
            backCarry (columnSum c M) M j=carry (columnSum c M) (j+1) ∧
            backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j) := by
  have hParent := Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierTwoWords.global_not_nine_three_nongrowing_zero_ten_earlier_two_words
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
    hBLowOne,hBLowTwo,hBBackOne,hBBackThree,hBFringeRows,hBNineStrip,hBCenterNeighbors,hBFiveWords,hBTwoWords⟩ :=
    hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen
  obtain ⟨c,M,hc,hCLower,hCUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-9)
  have hM28 : 28≤M := ninth_width t M hCommon.1 hCLower
  have hC : Admissible M (columnSum c M) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-9)) c M hc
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
    hBLowOne,hBLowTwo,hBBackOne,hBBackThree,hBFringeRows,hBNineStrip,hBCenterNeighbors,hBFiveWords,hBTwoWords,c,M,hc,hM28,hC,hCLower,hCUpper,?_⟩
  intro hSeven hMinimal
  have hClock := ninth_clock t hCommon.1
  have hcPrevious : Canonical (orbit 196 ((t-8)-1)) c M := by
    rw [hClock.2]
    exact hc
  have hBTwo := hBTwoWords hSeven hMinimal
  obtain ⟨h0,h1,h2,h3,hFour⟩ := hBTwo.1
  have hWords : wordPrefix (columnSum b K) 5=[5,7,12,9,4] ∨
      wordPrefix (columnSum b K) 5=[5,7,12,9,9] := by
    rcases hFour with ⟨h4,_hLow5,_hBack5⟩ | ⟨h4,_hLow5,_hBack5⟩
    · left
      change [columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4]=[5,7,12,9,4]
      rw [h0,h1,h2,h3,h4]
    · right
      change [columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4]=[5,7,12,9,9]
      rw [h0,h1,h2,h3,h4]
  have hCore :=
    P196.Direct196Nongrowth.TwoEarlierPrefixesForcedGrowing.two_earlier_prefixes_forced_growing
      196 (t-8) (by decide : 0<196) hClock.1 c b M K hcPrevious hb
      (Nat.le_trans (by decide : 6≤28) hM28) hWords
  have hKMiddle : K=2*j+2 := (hMidB hSeven hMinimal).2.1
  obtain ⟨hMForm,hjM,hjFixed,hjReflection,hjNextReflection⟩ :=
    odd_center_indices M K j hCore.2.1 hKMiddle
  have hCenterEven : columnSum c M j % 2=0 :=
    hC.2.2.2.2 j hjM hjFixed
  have hBackCenter :
      backCarry (columnSum c M) M j=carry (columnSum c M) (j+1) := by
    change carry (columnSum c M) (M-j)=carry (columnSum c M) (j+1)
    rw [hjReflection]
  have hBackNext :
      backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j := by
    change carry (columnSum c M) (M-(j+1))=carry (columnSum c M) j
    rw [hjNextReflection]
  exact ⟨hCore,hMForm,hCenterEven,hBackCenter,hBackNext⟩

#print axioms global_not_nine_three_nongrowing_zero_ten_earlier_growing_predecessor
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierGrowingPredecessor
