import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSixteenthSeventeenthAncestors

namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSixteenthSeventeenthAncestors.ImportedFullAudit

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


example (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ((((((((((    ((   ((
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
            backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j)) ∧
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
            backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j) ∧
          (columnSum p L j=7 → L=2*j+3 →
          (carry (columnSum c M) (j-1)≤1 ∧ (columnSum c M) j%2=0 ∧ (columnSum c M) (j+1)=(columnSum c M) (j-1) ∧
    backCarry (columnSum c M) M (j-1)=carry (columnSum c M) (j+2) ∧
    backCarry (columnSum c M) M j=carry (columnSum c M) (j+1) ∧
    backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j ∧
    backCarry (columnSum c M) M (j+2)=carry (columnSum c M) (j-1) ∧
    ((columnSum b K j=8 ∧
       (((columnSum c M) j≤8 ∧ (columnSum c M) (j-1)+(columnSum c M) j=8 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=18 ∧ carry (columnSum c M) (j-1)=0 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1) ∨
        ((columnSum c M) j≤6 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=1) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=26 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1))) ∨
     (columnSum b K j=18 ∧
       (((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=8 ∧ carry (columnSum c M) (j-1)=1 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=18 ∧ (columnSum c M) j=18 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1))))))) ∧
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
            backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j) ∧
          (columnSum p L j=7 → L=2*j+3 →
          (carry (columnSum c M) (j-1)≤1 ∧ (columnSum c M) j%2=0 ∧ (columnSum c M) (j+1)=(columnSum c M) (j-1) ∧
    backCarry (columnSum c M) M (j-1)=carry (columnSum c M) (j+2) ∧
    backCarry (columnSum c M) M j=carry (columnSum c M) (j+1) ∧
    backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j ∧
    backCarry (columnSum c M) M (j+2)=carry (columnSum c M) (j-1) ∧
    ((columnSum b K j=8 ∧
       (((columnSum c M) j≤8 ∧ (columnSum c M) (j-1)+(columnSum c M) j=8 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=18 ∧ carry (columnSum c M) (j-1)=0 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1) ∨
        ((columnSum c M) j≤6 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=1) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=26 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1))) ∨
     (columnSum b K j=18 ∧
       (((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=8 ∧ carry (columnSum c M) (j-1)=1 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=18 ∧ (columnSum c M) j=18 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1)))))) ∧
        ∃ (f : Nat→Nat) (J : Nat),
          Canonical (orbit 196 (t-10)) f J ∧ 28≤J ∧
          Admissible J (columnSum f J) ∧
          (t-10)+11≤4*J ∧ 2*J≤(t-10)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum f J) J = 0 ∧ M = J ∧
    (∀ i, i < M → nextColumns (columnSum f J) J i = columnSum c M i) ∧
    columnSum f J 0 = 7 ∧ columnSum f J 1 = 1 ∧
    columnSum f J 2 = 4 ∧ columnSum f J 3 = 9 ∧
    carry (columnSum f J) 1 = 0 ∧ carry (columnSum f J) 2 = 0 ∧
    carry (columnSum f J) 3 = 0 ∧ carry (columnSum f J) 4 = 0 ∧
    backCarry (columnSum f J) J 1 = 0 ∧ backCarry (columnSum f J) J 2 = 0 ∧
    backCarry (columnSum f J) J 3 = 1 ∧ backCarry (columnSum f J) J 4 = 1 ∧
    ((columnSum c M 4 = 14 ∧ columnSum f J 4 = 17 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 0) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 9 ∧
        carry (columnSum f J) 5 = 0 ∧ backCarry (columnSum f J) J 5 = 1) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 14 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 1))) ∧
            J=2*j+1 ∧ columnSum f J j % 2=0 ∧
            backCarry (columnSum f J) J j=carry (columnSum f J) (j+1) ∧
            backCarry (columnSum f J) J (j+1)=carry (columnSum f J) j)) ∧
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
            backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j) ∧
          (columnSum p L j=7 → L=2*j+3 →
          (carry (columnSum c M) (j-1)≤1 ∧ (columnSum c M) j%2=0 ∧ (columnSum c M) (j+1)=(columnSum c M) (j-1) ∧
    backCarry (columnSum c M) M (j-1)=carry (columnSum c M) (j+2) ∧
    backCarry (columnSum c M) M j=carry (columnSum c M) (j+1) ∧
    backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j ∧
    backCarry (columnSum c M) M (j+2)=carry (columnSum c M) (j-1) ∧
    ((columnSum b K j=8 ∧
       (((columnSum c M) j≤8 ∧ (columnSum c M) (j-1)+(columnSum c M) j=8 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=18 ∧ carry (columnSum c M) (j-1)=0 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1) ∨
        ((columnSum c M) j≤6 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=1) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=26 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1))) ∨
     (columnSum b K j=18 ∧
       (((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=8 ∧ carry (columnSum c M) (j-1)=1 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=18 ∧ (columnSum c M) j=18 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1)))))) ∧
        ∃ (f : Nat→Nat) (J : Nat),
          Canonical (orbit 196 (t-10)) f J ∧ 28≤J ∧
          Admissible J (columnSum f J) ∧
          (t-10)+11≤4*J ∧ 2*J≤(t-10)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum f J) J = 0 ∧ M = J ∧
    (∀ i, i < M → nextColumns (columnSum f J) J i = columnSum c M i) ∧
    columnSum f J 0 = 7 ∧ columnSum f J 1 = 1 ∧
    columnSum f J 2 = 4 ∧ columnSum f J 3 = 9 ∧
    carry (columnSum f J) 1 = 0 ∧ carry (columnSum f J) 2 = 0 ∧
    carry (columnSum f J) 3 = 0 ∧ carry (columnSum f J) 4 = 0 ∧
    backCarry (columnSum f J) J 1 = 0 ∧ backCarry (columnSum f J) J 2 = 0 ∧
    backCarry (columnSum f J) J 3 = 1 ∧ backCarry (columnSum f J) J 4 = 1 ∧
    ((columnSum c M 4 = 14 ∧ columnSum f J 4 = 17 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 0) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 9 ∧
        carry (columnSum f J) 5 = 0 ∧ backCarry (columnSum f J) J 5 = 1) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 14 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 1))) ∧
            J=2*j+1 ∧ columnSum f J j % 2=0 ∧
            backCarry (columnSum f J) J j=carry (columnSum f J) (j+1) ∧
            backCarry (columnSum f J) J (j+1)=carry (columnSum f J) j)
        ∧ ∃ (earlierDigit : Nat→Nat) (V : Nat),
          Canonical (orbit 196 (t-11)) earlierDigit V ∧ 28≤V ∧
          Admissible V (columnSum earlierDigit V) ∧
          (t-11)+11≤4*V ∧ 2*V≤(t-11)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum earlierDigit V) V = 0 ∧ J = V ∧
    (∀ i, i < J → nextColumns (columnSum earlierDigit V) V i = columnSum f J i) ∧
    (columnSum earlierDigit V) 0 = 3 ∧ (columnSum earlierDigit V) 1 = 10 ∧ (columnSum earlierDigit V) 2 = 11 ∧ (columnSum earlierDigit V) 3 = 14 ∧
    carry (columnSum earlierDigit V) 1 = 0 ∧ carry (columnSum earlierDigit V) 2 = 1 ∧ carry (columnSum earlierDigit V) 3 = 1 ∧ carry (columnSum earlierDigit V) 4 = 1 ∧
    backCarry (columnSum earlierDigit V) V 1 = 1 ∧ backCarry (columnSum earlierDigit V) V 2 = 1 ∧
    backCarry (columnSum earlierDigit V) V 3 = 1 ∧ backCarry (columnSum earlierDigit V) V 4 = 0 ∧
    ((columnSum f J 4 = 17 ∧ (columnSum earlierDigit V) 4 = 8 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 4 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 9 ∧
        carry (columnSum earlierDigit V) 5 = 1 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 14 ∧ (columnSum earlierDigit V) 4 = 6 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 1))) ∧
            V=2*j+1 ∧ columnSum earlierDigit V j % 2=0 ∧
            backCarry (columnSum earlierDigit V) V j=carry (columnSum earlierDigit V) (j+1) ∧
            backCarry (columnSum earlierDigit V) V (j+1)=carry (columnSum earlierDigit V) j)) ∧    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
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
            backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j) ∧
          (columnSum p L j=7 → L=2*j+3 →
          (carry (columnSum c M) (j-1)≤1 ∧ (columnSum c M) j%2=0 ∧ (columnSum c M) (j+1)=(columnSum c M) (j-1) ∧
    backCarry (columnSum c M) M (j-1)=carry (columnSum c M) (j+2) ∧
    backCarry (columnSum c M) M j=carry (columnSum c M) (j+1) ∧
    backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j ∧
    backCarry (columnSum c M) M (j+2)=carry (columnSum c M) (j-1) ∧
    ((columnSum b K j=8 ∧
       (((columnSum c M) j≤8 ∧ (columnSum c M) (j-1)+(columnSum c M) j=8 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=18 ∧ carry (columnSum c M) (j-1)=0 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1) ∨
        ((columnSum c M) j≤6 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=1) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=26 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1))) ∨
     (columnSum b K j=18 ∧
       (((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=8 ∧ carry (columnSum c M) (j-1)=1 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=18 ∧ (columnSum c M) j=18 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1)))))) ∧
        ∃ (f : Nat→Nat) (J : Nat),
          Canonical (orbit 196 (t-10)) f J ∧ 28≤J ∧
          Admissible J (columnSum f J) ∧
          (t-10)+11≤4*J ∧ 2*J≤(t-10)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum f J) J = 0 ∧ M = J ∧
    (∀ i, i < M → nextColumns (columnSum f J) J i = columnSum c M i) ∧
    columnSum f J 0 = 7 ∧ columnSum f J 1 = 1 ∧
    columnSum f J 2 = 4 ∧ columnSum f J 3 = 9 ∧
    carry (columnSum f J) 1 = 0 ∧ carry (columnSum f J) 2 = 0 ∧
    carry (columnSum f J) 3 = 0 ∧ carry (columnSum f J) 4 = 0 ∧
    backCarry (columnSum f J) J 1 = 0 ∧ backCarry (columnSum f J) J 2 = 0 ∧
    backCarry (columnSum f J) J 3 = 1 ∧ backCarry (columnSum f J) J 4 = 1 ∧
    ((columnSum c M 4 = 14 ∧ columnSum f J 4 = 17 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 0) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 9 ∧
        carry (columnSum f J) 5 = 0 ∧ backCarry (columnSum f J) J 5 = 1) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 14 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 1))) ∧
            J=2*j+1 ∧ columnSum f J j % 2=0 ∧
            backCarry (columnSum f J) J j=carry (columnSum f J) (j+1) ∧
            backCarry (columnSum f J) J (j+1)=carry (columnSum f J) j)
        ∧ ∃ (earlierDigit : Nat→Nat) (V : Nat),
          Canonical (orbit 196 (t-11)) earlierDigit V ∧ 28≤V ∧
          Admissible V (columnSum earlierDigit V) ∧
          (t-11)+11≤4*V ∧ 2*V≤(t-11)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum earlierDigit V) V = 0 ∧ J = V ∧
    (∀ i, i < J → nextColumns (columnSum earlierDigit V) V i = columnSum f J i) ∧
    (columnSum earlierDigit V) 0 = 3 ∧ (columnSum earlierDigit V) 1 = 10 ∧ (columnSum earlierDigit V) 2 = 11 ∧ (columnSum earlierDigit V) 3 = 14 ∧
    carry (columnSum earlierDigit V) 1 = 0 ∧ carry (columnSum earlierDigit V) 2 = 1 ∧ carry (columnSum earlierDigit V) 3 = 1 ∧ carry (columnSum earlierDigit V) 4 = 1 ∧
    backCarry (columnSum earlierDigit V) V 1 = 1 ∧ backCarry (columnSum earlierDigit V) V 2 = 1 ∧
    backCarry (columnSum earlierDigit V) V 3 = 1 ∧ backCarry (columnSum earlierDigit V) V 4 = 0 ∧
    ((columnSum f J 4 = 17 ∧ (columnSum earlierDigit V) 4 = 8 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 4 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 9 ∧
        carry (columnSum earlierDigit V) 5 = 1 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 14 ∧ (columnSum earlierDigit V) 4 = 6 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 1))) ∧
            V=2*j+1 ∧ columnSum earlierDigit V j % 2=0 ∧
            backCarry (columnSum earlierDigit V) V j=carry (columnSum earlierDigit V) (j+1) ∧
            backCarry (columnSum earlierDigit V) V (j+1)=carry (columnSum earlierDigit V) j)
        ∧ ∃ (twelfthDigit : Nat→Nat) (Z : Nat),
          Canonical (orbit 196 (t-12)) twelfthDigit Z ∧ 28≤Z ∧
          Admissible Z (columnSum twelfthDigit Z) ∧
          (t-12)+11≤4*Z ∧ 2*Z≤(t-12)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (8 ≤ Z ∧ carry (columnSum twelfthDigit Z) Z = 1 ∧ V = Z + 1 ∧
      (∀ i, i < V → nextColumns (columnSum twelfthDigit Z) Z i = columnSum earlierDigit V i) ∧
      (columnSum twelfthDigit Z) 0 = 12 ∧ (columnSum twelfthDigit Z) 2 = 4 ∧ (columnSum twelfthDigit Z) 3 = 9 ∧
      carry (columnSum twelfthDigit Z) 1 = 1 ∧ carry (columnSum twelfthDigit Z) 3 = 0 ∧ carry (columnSum twelfthDigit Z) 4 = 0 ∧
      backCarry (columnSum twelfthDigit Z) Z 2 = 0 ∧ backCarry (columnSum twelfthDigit Z) Z 3 = 1 ∧
      backCarry (columnSum twelfthDigit Z) Z 4 = 1 ∧ backCarry (columnSum twelfthDigit Z) Z 5 ≤ 1 ∧
      (((columnSum twelfthDigit Z) 1 = 7 ∧ carry (columnSum twelfthDigit Z) 2 = 0 ∧ backCarry (columnSum twelfthDigit Z) Z 1 = 0) ∨
       ((columnSum twelfthDigit Z) 1 = 16 ∧ carry (columnSum twelfthDigit Z) 2 = 1 ∧ backCarry (columnSum twelfthDigit Z) Z 1 = 1)) ∧
      ((columnSum earlierDigit V 4 = 8 ∧ (columnSum twelfthDigit Z) 4 = 18 ∧ carry (columnSum twelfthDigit Z) 5 = 1) ∨
       (columnSum earlierDigit V 4 = 4 ∧ (columnSum twelfthDigit Z) 4 = 14 ∧ carry (columnSum twelfthDigit Z) 5 = 1) ∨
       (columnSum earlierDigit V 4 = 9 ∧ (columnSum twelfthDigit Z) 4 = 9 ∧ carry (columnSum twelfthDigit Z) 5 = 0 ∧
         backCarry (columnSum twelfthDigit Z) Z 5 = 1) ∨
       (columnSum earlierDigit V 4 = 6 ∧ (columnSum twelfthDigit Z) 4 = 16 ∧ carry (columnSum twelfthDigit Z) 5 = 1))) ∧
            Z=2*j ∧
            columnSum twelfthDigit Z (j-1)=columnSum twelfthDigit Z j ∧
            backCarry (columnSum twelfthDigit Z) Z j=carry (columnSum twelfthDigit Z) j ∧
            backCarry (columnSum twelfthDigit Z) Z (j-1)=carry (columnSum twelfthDigit Z) (j+1) ∧
            backCarry (columnSum twelfthDigit Z) Z (j+1)=carry (columnSum twelfthDigit Z) (j-1))) ∧    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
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
            backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j) ∧
          (columnSum p L j=7 → L=2*j+3 →
          (carry (columnSum c M) (j-1)≤1 ∧ (columnSum c M) j%2=0 ∧ (columnSum c M) (j+1)=(columnSum c M) (j-1) ∧
    backCarry (columnSum c M) M (j-1)=carry (columnSum c M) (j+2) ∧
    backCarry (columnSum c M) M j=carry (columnSum c M) (j+1) ∧
    backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j ∧
    backCarry (columnSum c M) M (j+2)=carry (columnSum c M) (j-1) ∧
    ((columnSum b K j=8 ∧
       (((columnSum c M) j≤8 ∧ (columnSum c M) (j-1)+(columnSum c M) j=8 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=18 ∧ carry (columnSum c M) (j-1)=0 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1) ∨
        ((columnSum c M) j≤6 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=1) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=26 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1))) ∨
     (columnSum b K j=18 ∧
       (((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=8 ∧ carry (columnSum c M) (j-1)=1 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=18 ∧ (columnSum c M) j=18 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1)))))) ∧
        ∃ (f : Nat→Nat) (J : Nat),
          Canonical (orbit 196 (t-10)) f J ∧ 28≤J ∧
          Admissible J (columnSum f J) ∧
          (t-10)+11≤4*J ∧ 2*J≤(t-10)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum f J) J = 0 ∧ M = J ∧
    (∀ i, i < M → nextColumns (columnSum f J) J i = columnSum c M i) ∧
    columnSum f J 0 = 7 ∧ columnSum f J 1 = 1 ∧
    columnSum f J 2 = 4 ∧ columnSum f J 3 = 9 ∧
    carry (columnSum f J) 1 = 0 ∧ carry (columnSum f J) 2 = 0 ∧
    carry (columnSum f J) 3 = 0 ∧ carry (columnSum f J) 4 = 0 ∧
    backCarry (columnSum f J) J 1 = 0 ∧ backCarry (columnSum f J) J 2 = 0 ∧
    backCarry (columnSum f J) J 3 = 1 ∧ backCarry (columnSum f J) J 4 = 1 ∧
    ((columnSum c M 4 = 14 ∧ columnSum f J 4 = 17 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 0) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 9 ∧
        carry (columnSum f J) 5 = 0 ∧ backCarry (columnSum f J) J 5 = 1) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 14 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 1))) ∧
            J=2*j+1 ∧ columnSum f J j % 2=0 ∧
            backCarry (columnSum f J) J j=carry (columnSum f J) (j+1) ∧
            backCarry (columnSum f J) J (j+1)=carry (columnSum f J) j)
        ∧ ∃ (earlierDigit : Nat→Nat) (V : Nat),
          Canonical (orbit 196 (t-11)) earlierDigit V ∧ 28≤V ∧
          Admissible V (columnSum earlierDigit V) ∧
          (t-11)+11≤4*V ∧ 2*V≤(t-11)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum earlierDigit V) V = 0 ∧ J = V ∧
    (∀ i, i < J → nextColumns (columnSum earlierDigit V) V i = columnSum f J i) ∧
    (columnSum earlierDigit V) 0 = 3 ∧ (columnSum earlierDigit V) 1 = 10 ∧ (columnSum earlierDigit V) 2 = 11 ∧ (columnSum earlierDigit V) 3 = 14 ∧
    carry (columnSum earlierDigit V) 1 = 0 ∧ carry (columnSum earlierDigit V) 2 = 1 ∧ carry (columnSum earlierDigit V) 3 = 1 ∧ carry (columnSum earlierDigit V) 4 = 1 ∧
    backCarry (columnSum earlierDigit V) V 1 = 1 ∧ backCarry (columnSum earlierDigit V) V 2 = 1 ∧
    backCarry (columnSum earlierDigit V) V 3 = 1 ∧ backCarry (columnSum earlierDigit V) V 4 = 0 ∧
    ((columnSum f J 4 = 17 ∧ (columnSum earlierDigit V) 4 = 8 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 4 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 9 ∧
        carry (columnSum earlierDigit V) 5 = 1 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 14 ∧ (columnSum earlierDigit V) 4 = 6 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 1))) ∧
            V=2*j+1 ∧ columnSum earlierDigit V j % 2=0 ∧
            backCarry (columnSum earlierDigit V) V j=carry (columnSum earlierDigit V) (j+1) ∧
            backCarry (columnSum earlierDigit V) V (j+1)=carry (columnSum earlierDigit V) j)
        ∧ ∃ (twelfthDigit : Nat→Nat) (Z : Nat),
          Canonical (orbit 196 (t-12)) twelfthDigit Z ∧ 28≤Z ∧
          Admissible Z (columnSum twelfthDigit Z) ∧
          (t-12)+11≤4*Z ∧ 2*Z≤(t-12)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (8 ≤ Z ∧ carry (columnSum twelfthDigit Z) Z = 1 ∧ V = Z + 1 ∧
      (∀ i, i < V → nextColumns (columnSum twelfthDigit Z) Z i = columnSum earlierDigit V i) ∧
      (columnSum twelfthDigit Z) 0 = 12 ∧ (columnSum twelfthDigit Z) 2 = 4 ∧ (columnSum twelfthDigit Z) 3 = 9 ∧
      carry (columnSum twelfthDigit Z) 1 = 1 ∧ carry (columnSum twelfthDigit Z) 3 = 0 ∧ carry (columnSum twelfthDigit Z) 4 = 0 ∧
      backCarry (columnSum twelfthDigit Z) Z 2 = 0 ∧ backCarry (columnSum twelfthDigit Z) Z 3 = 1 ∧
      backCarry (columnSum twelfthDigit Z) Z 4 = 1 ∧ backCarry (columnSum twelfthDigit Z) Z 5 ≤ 1 ∧
      (((columnSum twelfthDigit Z) 1 = 7 ∧ carry (columnSum twelfthDigit Z) 2 = 0 ∧ backCarry (columnSum twelfthDigit Z) Z 1 = 0) ∨
       ((columnSum twelfthDigit Z) 1 = 16 ∧ carry (columnSum twelfthDigit Z) 2 = 1 ∧ backCarry (columnSum twelfthDigit Z) Z 1 = 1)) ∧
      ((columnSum earlierDigit V 4 = 8 ∧ (columnSum twelfthDigit Z) 4 = 18 ∧ carry (columnSum twelfthDigit Z) 5 = 1) ∨
       (columnSum earlierDigit V 4 = 4 ∧ (columnSum twelfthDigit Z) 4 = 14 ∧ carry (columnSum twelfthDigit Z) 5 = 1) ∨
       (columnSum earlierDigit V 4 = 9 ∧ (columnSum twelfthDigit Z) 4 = 9 ∧ carry (columnSum twelfthDigit Z) 5 = 0 ∧
         backCarry (columnSum twelfthDigit Z) Z 5 = 1) ∨
       (columnSum earlierDigit V 4 = 6 ∧ (columnSum twelfthDigit Z) 4 = 16 ∧ carry (columnSum twelfthDigit Z) 5 = 1))) ∧
            Z=2*j ∧
            columnSum twelfthDigit Z (j-1)=columnSum twelfthDigit Z j ∧
            backCarry (columnSum twelfthDigit Z) Z j=carry (columnSum twelfthDigit Z) j ∧
            backCarry (columnSum twelfthDigit Z) Z (j-1)=carry (columnSum twelfthDigit Z) (j+1) ∧
            backCarry (columnSum twelfthDigit Z) Z (j+1)=carry (columnSum twelfthDigit Z) (j-1))
        ∧ ∃ (thirteenthDigit : Nat→Nat) (Y : Nat),
          Canonical (orbit 196 (t-13)) thirteenthDigit Y ∧ 27≤Y ∧
          Admissible Y (columnSum thirteenthDigit Y) ∧
          (t-13)+11≤4*Y ∧ 2*Y≤(t-13)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (8 ≤ Y ∧ carry (columnSum thirteenthDigit Y) Y = 0 ∧ Y = Z ∧
      (∀ i, i < Z → nextColumns (columnSum thirteenthDigit Y) Y i = columnSum twelfthDigit Z i) ∧
      (columnSum thirteenthDigit Y) 0 = 6 ∧ carry (columnSum thirteenthDigit Y) 1 = 0 ∧ carry (columnSum thirteenthDigit Y) 2 = 0 ∧
      backCarry (columnSum thirteenthDigit Y) Y 1 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 3 = 0 ∧
      ((columnSum twelfthDigit Z 1 = 7 ∧ (columnSum thirteenthDigit Y) 1 = 3 ∧ (columnSum thirteenthDigit Y) 2 = 12 ∧
        carry (columnSum thirteenthDigit Y) 3 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 2 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 4 = 0 ∧
        (((columnSum thirteenthDigit Y) 3 = 4 ∧ carry (columnSum thirteenthDigit Y) 4 = 0 ∧
          ((columnSum twelfthDigit Z 4 = 18 ∧ (columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 14 ∧ (columnSum thirteenthDigit Y) 4 = 7 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 4 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 16 ∧ (columnSum thirteenthDigit Y) 4 = 8 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0))) ∨
         ((columnSum thirteenthDigit Y) 3 = 9 ∧ carry (columnSum thirteenthDigit Y) 4 = 1 ∧
          ((columnSum twelfthDigit Z 4 = 18 ∧ (columnSum thirteenthDigit Y) 4 = 8 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 14 ∧ (columnSum thirteenthDigit Y) 4 = 6 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 4 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 16 ∧ (columnSum thirteenthDigit Y) 4 = 7 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1))))) ∨
       (columnSum twelfthDigit Z 1 = 16 ∧ columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 1 = 8 ∧ (columnSum thirteenthDigit Y) 2 = 2 ∧ (columnSum thirteenthDigit Y) 3 = 4 ∧
        carry (columnSum thirteenthDigit Y) 3 = 0 ∧ carry (columnSum thirteenthDigit Y) 4 = 0 ∧
        backCarry (columnSum thirteenthDigit Y) Y 2 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 4 = 1 ∧
        (((columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
         ((columnSum thirteenthDigit Y) 4 = 14 ∧ carry (columnSum thirteenthDigit Y) 5 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1))))) ∧ 28≤Y ∧ Y=2*j ∧
            columnSum thirteenthDigit Y (j-1)=columnSum thirteenthDigit Y j ∧
            backCarry (columnSum thirteenthDigit Y) Y j=carry (columnSum thirteenthDigit Y) j ∧
            backCarry (columnSum thirteenthDigit Y) Y (j-1)=carry (columnSum thirteenthDigit Y) (j+1) ∧
            backCarry (columnSum thirteenthDigit Y) Y (j+1)=carry (columnSum thirteenthDigit Y) (j-1) ∧
            wordPrefix (columnSum thirteenthDigit Y) 5≠[6,8,2,4,14])) ∧    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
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
            backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j) ∧
          (columnSum p L j=7 → L=2*j+3 →
          (carry (columnSum c M) (j-1)≤1 ∧ (columnSum c M) j%2=0 ∧ (columnSum c M) (j+1)=(columnSum c M) (j-1) ∧
    backCarry (columnSum c M) M (j-1)=carry (columnSum c M) (j+2) ∧
    backCarry (columnSum c M) M j=carry (columnSum c M) (j+1) ∧
    backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j ∧
    backCarry (columnSum c M) M (j+2)=carry (columnSum c M) (j-1) ∧
    ((columnSum b K j=8 ∧
       (((columnSum c M) j≤8 ∧ (columnSum c M) (j-1)+(columnSum c M) j=8 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=18 ∧ carry (columnSum c M) (j-1)=0 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1) ∨
        ((columnSum c M) j≤6 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=1) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=26 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1))) ∨
     (columnSum b K j=18 ∧
       (((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=8 ∧ carry (columnSum c M) (j-1)=1 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=18 ∧ (columnSum c M) j=18 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1)))))) ∧
        ∃ (f : Nat→Nat) (J : Nat),
          Canonical (orbit 196 (t-10)) f J ∧ 28≤J ∧
          Admissible J (columnSum f J) ∧
          (t-10)+11≤4*J ∧ 2*J≤(t-10)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum f J) J = 0 ∧ M = J ∧
    (∀ i, i < M → nextColumns (columnSum f J) J i = columnSum c M i) ∧
    columnSum f J 0 = 7 ∧ columnSum f J 1 = 1 ∧
    columnSum f J 2 = 4 ∧ columnSum f J 3 = 9 ∧
    carry (columnSum f J) 1 = 0 ∧ carry (columnSum f J) 2 = 0 ∧
    carry (columnSum f J) 3 = 0 ∧ carry (columnSum f J) 4 = 0 ∧
    backCarry (columnSum f J) J 1 = 0 ∧ backCarry (columnSum f J) J 2 = 0 ∧
    backCarry (columnSum f J) J 3 = 1 ∧ backCarry (columnSum f J) J 4 = 1 ∧
    ((columnSum c M 4 = 14 ∧ columnSum f J 4 = 17 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 0) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 9 ∧
        carry (columnSum f J) 5 = 0 ∧ backCarry (columnSum f J) J 5 = 1) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 14 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 1))) ∧
            J=2*j+1 ∧ columnSum f J j % 2=0 ∧
            backCarry (columnSum f J) J j=carry (columnSum f J) (j+1) ∧
            backCarry (columnSum f J) J (j+1)=carry (columnSum f J) j)
        ∧ ∃ (earlierDigit : Nat→Nat) (V : Nat),
          Canonical (orbit 196 (t-11)) earlierDigit V ∧ 28≤V ∧
          Admissible V (columnSum earlierDigit V) ∧
          (t-11)+11≤4*V ∧ 2*V≤(t-11)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum earlierDigit V) V = 0 ∧ J = V ∧
    (∀ i, i < J → nextColumns (columnSum earlierDigit V) V i = columnSum f J i) ∧
    (columnSum earlierDigit V) 0 = 3 ∧ (columnSum earlierDigit V) 1 = 10 ∧ (columnSum earlierDigit V) 2 = 11 ∧ (columnSum earlierDigit V) 3 = 14 ∧
    carry (columnSum earlierDigit V) 1 = 0 ∧ carry (columnSum earlierDigit V) 2 = 1 ∧ carry (columnSum earlierDigit V) 3 = 1 ∧ carry (columnSum earlierDigit V) 4 = 1 ∧
    backCarry (columnSum earlierDigit V) V 1 = 1 ∧ backCarry (columnSum earlierDigit V) V 2 = 1 ∧
    backCarry (columnSum earlierDigit V) V 3 = 1 ∧ backCarry (columnSum earlierDigit V) V 4 = 0 ∧
    ((columnSum f J 4 = 17 ∧ (columnSum earlierDigit V) 4 = 8 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 4 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 9 ∧
        carry (columnSum earlierDigit V) 5 = 1 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 14 ∧ (columnSum earlierDigit V) 4 = 6 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 1))) ∧
            V=2*j+1 ∧ columnSum earlierDigit V j % 2=0 ∧
            backCarry (columnSum earlierDigit V) V j=carry (columnSum earlierDigit V) (j+1) ∧
            backCarry (columnSum earlierDigit V) V (j+1)=carry (columnSum earlierDigit V) j)
        ∧ ∃ (twelfthDigit : Nat→Nat) (Z : Nat),
          Canonical (orbit 196 (t-12)) twelfthDigit Z ∧ 28≤Z ∧
          Admissible Z (columnSum twelfthDigit Z) ∧
          (t-12)+11≤4*Z ∧ 2*Z≤(t-12)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (8 ≤ Z ∧ carry (columnSum twelfthDigit Z) Z = 1 ∧ V = Z + 1 ∧
      (∀ i, i < V → nextColumns (columnSum twelfthDigit Z) Z i = columnSum earlierDigit V i) ∧
      (columnSum twelfthDigit Z) 0 = 12 ∧ (columnSum twelfthDigit Z) 2 = 4 ∧ (columnSum twelfthDigit Z) 3 = 9 ∧
      carry (columnSum twelfthDigit Z) 1 = 1 ∧ carry (columnSum twelfthDigit Z) 3 = 0 ∧ carry (columnSum twelfthDigit Z) 4 = 0 ∧
      backCarry (columnSum twelfthDigit Z) Z 2 = 0 ∧ backCarry (columnSum twelfthDigit Z) Z 3 = 1 ∧
      backCarry (columnSum twelfthDigit Z) Z 4 = 1 ∧ backCarry (columnSum twelfthDigit Z) Z 5 ≤ 1 ∧
      (((columnSum twelfthDigit Z) 1 = 7 ∧ carry (columnSum twelfthDigit Z) 2 = 0 ∧ backCarry (columnSum twelfthDigit Z) Z 1 = 0) ∨
       ((columnSum twelfthDigit Z) 1 = 16 ∧ carry (columnSum twelfthDigit Z) 2 = 1 ∧ backCarry (columnSum twelfthDigit Z) Z 1 = 1)) ∧
      ((columnSum earlierDigit V 4 = 8 ∧ (columnSum twelfthDigit Z) 4 = 18 ∧ carry (columnSum twelfthDigit Z) 5 = 1) ∨
       (columnSum earlierDigit V 4 = 4 ∧ (columnSum twelfthDigit Z) 4 = 14 ∧ carry (columnSum twelfthDigit Z) 5 = 1) ∨
       (columnSum earlierDigit V 4 = 9 ∧ (columnSum twelfthDigit Z) 4 = 9 ∧ carry (columnSum twelfthDigit Z) 5 = 0 ∧
         backCarry (columnSum twelfthDigit Z) Z 5 = 1) ∨
       (columnSum earlierDigit V 4 = 6 ∧ (columnSum twelfthDigit Z) 4 = 16 ∧ carry (columnSum twelfthDigit Z) 5 = 1))) ∧
            Z=2*j ∧
            columnSum twelfthDigit Z (j-1)=columnSum twelfthDigit Z j ∧
            backCarry (columnSum twelfthDigit Z) Z j=carry (columnSum twelfthDigit Z) j ∧
            backCarry (columnSum twelfthDigit Z) Z (j-1)=carry (columnSum twelfthDigit Z) (j+1) ∧
            backCarry (columnSum twelfthDigit Z) Z (j+1)=carry (columnSum twelfthDigit Z) (j-1))
        ∧ ∃ (thirteenthDigit : Nat→Nat) (Y : Nat),
          Canonical (orbit 196 (t-13)) thirteenthDigit Y ∧ 27≤Y ∧
          Admissible Y (columnSum thirteenthDigit Y) ∧
          (t-13)+11≤4*Y ∧ 2*Y≤(t-13)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (8 ≤ Y ∧ carry (columnSum thirteenthDigit Y) Y = 0 ∧ Y = Z ∧
      (∀ i, i < Z → nextColumns (columnSum thirteenthDigit Y) Y i = columnSum twelfthDigit Z i) ∧
      (columnSum thirteenthDigit Y) 0 = 6 ∧ carry (columnSum thirteenthDigit Y) 1 = 0 ∧ carry (columnSum thirteenthDigit Y) 2 = 0 ∧
      backCarry (columnSum thirteenthDigit Y) Y 1 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 3 = 0 ∧
      ((columnSum twelfthDigit Z 1 = 7 ∧ (columnSum thirteenthDigit Y) 1 = 3 ∧ (columnSum thirteenthDigit Y) 2 = 12 ∧
        carry (columnSum thirteenthDigit Y) 3 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 2 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 4 = 0 ∧
        (((columnSum thirteenthDigit Y) 3 = 4 ∧ carry (columnSum thirteenthDigit Y) 4 = 0 ∧
          ((columnSum twelfthDigit Z 4 = 18 ∧ (columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 14 ∧ (columnSum thirteenthDigit Y) 4 = 7 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 4 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 16 ∧ (columnSum thirteenthDigit Y) 4 = 8 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0))) ∨
         ((columnSum thirteenthDigit Y) 3 = 9 ∧ carry (columnSum thirteenthDigit Y) 4 = 1 ∧
          ((columnSum twelfthDigit Z 4 = 18 ∧ (columnSum thirteenthDigit Y) 4 = 8 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 14 ∧ (columnSum thirteenthDigit Y) 4 = 6 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 4 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 16 ∧ (columnSum thirteenthDigit Y) 4 = 7 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1))))) ∨
       (columnSum twelfthDigit Z 1 = 16 ∧ columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 1 = 8 ∧ (columnSum thirteenthDigit Y) 2 = 2 ∧ (columnSum thirteenthDigit Y) 3 = 4 ∧
        carry (columnSum thirteenthDigit Y) 3 = 0 ∧ carry (columnSum thirteenthDigit Y) 4 = 0 ∧
        backCarry (columnSum thirteenthDigit Y) Y 2 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 4 = 1 ∧
        (((columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
         ((columnSum thirteenthDigit Y) 4 = 14 ∧ carry (columnSum thirteenthDigit Y) 5 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1))))) ∧ 28≤Y ∧ Y=2*j ∧
            columnSum thirteenthDigit Y (j-1)=columnSum thirteenthDigit Y j ∧
            backCarry (columnSum thirteenthDigit Y) Y j=carry (columnSum thirteenthDigit Y) j ∧
            backCarry (columnSum thirteenthDigit Y) Y (j-1)=carry (columnSum thirteenthDigit Y) (j+1) ∧
            backCarry (columnSum thirteenthDigit Y) Y (j+1)=carry (columnSum thirteenthDigit Y) (j-1) ∧
            wordPrefix (columnSum thirteenthDigit Y) 5≠[6,8,2,4,14])
        ∧ ∃ (fourteenthDigit : Nat→Nat) (X : Nat),
          Canonical (orbit 196 (t-14)) fourteenthDigit X ∧ 27≤X ∧
          Admissible X (columnSum fourteenthDigit X) ∧
          (t-14)+11≤4*X ∧ 2*X≤(t-14)+7 ∧
          (columnSum p L j=7 → L=2*j+3 → columnSum twelfthDigit Z 1=16 →
            ((10≤Y ∧ 9≤X ∧ nextWidth (columnSum fourteenthDigit X) X=Y ∧
      (∀ i, i<Y → nextColumns (columnSum fourteenthDigit X) X i=columnSum thirteenthDigit Y i) ∧
      backCarry (columnSum fourteenthDigit X) X 5≤1 ∧
      ((carry (columnSum fourteenthDigit X) X=0 ∧ X=Y ∧ (columnSum fourteenthDigit X) 0=3 ∧ (columnSum fourteenthDigit X) 1=4 ∧ (columnSum fourteenthDigit X) 2=1 ∧ (columnSum fourteenthDigit X) 3=2 ∧ (columnSum fourteenthDigit X) 4=4 ∧
      carry (columnSum fourteenthDigit X) 1=0 ∧ carry (columnSum fourteenthDigit X) 2=0 ∧ carry (columnSum fourteenthDigit X) 3=0 ∧ carry (columnSum fourteenthDigit X) 4=0 ∧ carry (columnSum fourteenthDigit X) 5=0 ∧
      backCarry (columnSum fourteenthDigit X) X 1=0 ∧ backCarry (columnSum fourteenthDigit X) X 2=0 ∧ backCarry (columnSum fourteenthDigit X) X 3=0 ∧
      backCarry (columnSum fourteenthDigit X) X 4=0 ∧ backCarry (columnSum fourteenthDigit X) X 5=1) ∨
       (carry (columnSum fourteenthDigit X) X=1 ∧ Y=X+1 ∧ (columnSum fourteenthDigit X) 0=15 ∧ carry (columnSum fourteenthDigit X) 1=1 ∧ (((columnSum fourteenthDigit X) 1=2 ∧ carry (columnSum fourteenthDigit X) 2=0 ∧ backCarry (columnSum fourteenthDigit X) X 1=0 ∧
        (columnSum fourteenthDigit X) 2=0 ∧ carry (columnSum fourteenthDigit X) 3=0 ∧ backCarry (columnSum fourteenthDigit X) X 2=0 ∧ (((columnSum fourteenthDigit X) 3=4 ∧ carry (columnSum fourteenthDigit X) 4=0 ∧ backCarry (columnSum fourteenthDigit X) X 3=0) ∨
       ((columnSum fourteenthDigit X) 3=13 ∧ carry (columnSum fourteenthDigit X) 4=1 ∧ backCarry (columnSum fourteenthDigit X) X 3=1))) ∨
      ((columnSum fourteenthDigit X) 1=11 ∧ carry (columnSum fourteenthDigit X) 2=1 ∧ backCarry (columnSum fourteenthDigit X) X 1=1 ∧
        (columnSum fourteenthDigit X) 2=0 ∧ carry (columnSum fourteenthDigit X) 3=0 ∧ backCarry (columnSum fourteenthDigit X) X 2=0 ∧ (((columnSum fourteenthDigit X) 3=4 ∧ carry (columnSum fourteenthDigit X) 4=0 ∧ backCarry (columnSum fourteenthDigit X) X 3=0) ∨
       ((columnSum fourteenthDigit X) 3=13 ∧ carry (columnSum fourteenthDigit X) 4=1 ∧ backCarry (columnSum fourteenthDigit X) X 3=1))) ∨
      ((columnSum fourteenthDigit X) 1=11 ∧ carry (columnSum fourteenthDigit X) 2=1 ∧ backCarry (columnSum fourteenthDigit X) X 1=1 ∧
        (columnSum fourteenthDigit X) 2=9 ∧ carry (columnSum fourteenthDigit X) 3=1 ∧ backCarry (columnSum fourteenthDigit X) X 2=1 ∧
        (columnSum fourteenthDigit X) 3=13 ∧ carry (columnSum fourteenthDigit X) 4=1 ∧ backCarry (columnSum fourteenthDigit X) X 3=1)) ∧ (((columnSum fourteenthDigit X) 4=5 ∧ carry (columnSum fourteenthDigit X) 5=0 ∧ backCarry (columnSum fourteenthDigit X) X 4=0) ∨
       ((columnSum fourteenthDigit X) 4=14 ∧ carry (columnSum fourteenthDigit X) 5=1 ∧ backCarry (columnSum fourteenthDigit X) X 4=1))))) ∧
    carry (columnSum fourteenthDigit X) X = 1 ∧ Y = X + 1 ∧
      columnSum fourteenthDigit X 0 = 15 ∧ columnSum fourteenthDigit X 1 = 11 ∧
      columnSum fourteenthDigit X 2 = 9 ∧ columnSum fourteenthDigit X 3 = 13 ∧
      carry (columnSum fourteenthDigit X) 1 = 1 ∧ carry (columnSum fourteenthDigit X) 2 = 1 ∧
      carry (columnSum fourteenthDigit X) 3 = 1 ∧ carry (columnSum fourteenthDigit X) 4 = 1 ∧
      backCarry (columnSum fourteenthDigit X) X 1 = 1 ∧
      backCarry (columnSum fourteenthDigit X) X 2 = 1 ∧
      backCarry (columnSum fourteenthDigit X) X 3 = 1 ∧
      ((columnSum fourteenthDigit X 4 = 5 ∧ carry (columnSum fourteenthDigit X) 5 = 0 ∧
         backCarry (columnSum fourteenthDigit X) X 4 = 0) ∨
       (columnSum fourteenthDigit X 4 = 14 ∧ carry (columnSum fourteenthDigit X) 5 = 1 ∧
         backCarry (columnSum fourteenthDigit X) X 4 = 1)) ∧
      backCarry (columnSum fourteenthDigit X) X 5 ≤ 1) ∧ 8≤t-14 ∧ X=2*j-1 ∧
            columnSum fourteenthDigit X (j-1)%2=0 ∧
            backCarry (columnSum fourteenthDigit X) X (j-1)=carry (columnSum fourteenthDigit X) j ∧
            backCarry (columnSum fourteenthDigit X) X j=carry (columnSum fourteenthDigit X) (j-1))
        ∧ ∃ (fifteenthDigit : Nat→Nat) (S : Nat),
          Canonical (orbit 196 (t-15)) fifteenthDigit S ∧ 27≤S ∧
          Admissible S (columnSum fifteenthDigit S) ∧
          (t-15)+11≤4*S ∧ 2*S≤(t-15)+7 ∧
          (columnSum p L j=7 → L=2*j+3 → columnSum twelfthDigit Z 1=16 →
            (10 ≤ X ∧ 10 ≤ S ∧ carry (columnSum fifteenthDigit S) S = 0 ∧ S = X ∧
      (∀ k, k < X → nextColumns (columnSum fifteenthDigit S) S k = columnSum fourteenthDigit X k) ∧
      (columnSum fifteenthDigit S) 0 = 7 ∧ (columnSum fifteenthDigit S) 1 = 15 ∧ (columnSum fifteenthDigit S) 2 = 14 ∧ (columnSum fifteenthDigit S) 3 = 6 ∧
      carry (columnSum fifteenthDigit S) 1 = 0 ∧ carry (columnSum fifteenthDigit S) 2 = 1 ∧ carry (columnSum fifteenthDigit S) 3 = 1 ∧
      carry (columnSum fifteenthDigit S) 4 = 0 ∧ carry (columnSum fifteenthDigit S) 5 = 0 ∧
      backCarry (columnSum fifteenthDigit S) S 1 = 1 ∧ backCarry (columnSum fifteenthDigit S) S 2 = 1 ∧
      backCarry (columnSum fifteenthDigit S) S 3 = 0 ∧ backCarry (columnSum fifteenthDigit S) S 4 = 0 ∧
      ((columnSum fourteenthDigit X 4 = 5 ∧ (columnSum fifteenthDigit S) 4 = 2 ∧ backCarry (columnSum fifteenthDigit S) S 5 = 1) ∨
       (columnSum fourteenthDigit X 4 = 14 ∧ (columnSum fifteenthDigit S) 4 = 7 ∧ backCarry (columnSum fifteenthDigit S) S 5 = 0))) ∧ 7≤t-15 ∧ S=2*j-1 ∧
            columnSum fifteenthDigit S (j-1)%2=0 ∧
            backCarry (columnSum fifteenthDigit S) S (j-1)=carry (columnSum fifteenthDigit S) j ∧
            backCarry (columnSum fifteenthDigit S) S j=carry (columnSum fifteenthDigit S) (j-1))) ∧    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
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
            backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j) ∧
          (columnSum p L j=7 → L=2*j+3 →
          (carry (columnSum c M) (j-1)≤1 ∧ (columnSum c M) j%2=0 ∧ (columnSum c M) (j+1)=(columnSum c M) (j-1) ∧
    backCarry (columnSum c M) M (j-1)=carry (columnSum c M) (j+2) ∧
    backCarry (columnSum c M) M j=carry (columnSum c M) (j+1) ∧
    backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j ∧
    backCarry (columnSum c M) M (j+2)=carry (columnSum c M) (j-1) ∧
    ((columnSum b K j=8 ∧
       (((columnSum c M) j≤8 ∧ (columnSum c M) (j-1)+(columnSum c M) j=8 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=18 ∧ carry (columnSum c M) (j-1)=0 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1) ∨
        ((columnSum c M) j≤6 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=1) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=26 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1))) ∨
     (columnSum b K j=18 ∧
       (((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=8 ∧ carry (columnSum c M) (j-1)=1 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=18 ∧ (columnSum c M) j=18 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1)))))) ∧
        ∃ (f : Nat→Nat) (J : Nat),
          Canonical (orbit 196 (t-10)) f J ∧ 28≤J ∧
          Admissible J (columnSum f J) ∧
          (t-10)+11≤4*J ∧ 2*J≤(t-10)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum f J) J = 0 ∧ M = J ∧
    (∀ i, i < M → nextColumns (columnSum f J) J i = columnSum c M i) ∧
    columnSum f J 0 = 7 ∧ columnSum f J 1 = 1 ∧
    columnSum f J 2 = 4 ∧ columnSum f J 3 = 9 ∧
    carry (columnSum f J) 1 = 0 ∧ carry (columnSum f J) 2 = 0 ∧
    carry (columnSum f J) 3 = 0 ∧ carry (columnSum f J) 4 = 0 ∧
    backCarry (columnSum f J) J 1 = 0 ∧ backCarry (columnSum f J) J 2 = 0 ∧
    backCarry (columnSum f J) J 3 = 1 ∧ backCarry (columnSum f J) J 4 = 1 ∧
    ((columnSum c M 4 = 14 ∧ columnSum f J 4 = 17 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 0) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 9 ∧
        carry (columnSum f J) 5 = 0 ∧ backCarry (columnSum f J) J 5 = 1) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 14 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 1))) ∧
            J=2*j+1 ∧ columnSum f J j % 2=0 ∧
            backCarry (columnSum f J) J j=carry (columnSum f J) (j+1) ∧
            backCarry (columnSum f J) J (j+1)=carry (columnSum f J) j)
        ∧ ∃ (earlierDigit : Nat→Nat) (V : Nat),
          Canonical (orbit 196 (t-11)) earlierDigit V ∧ 28≤V ∧
          Admissible V (columnSum earlierDigit V) ∧
          (t-11)+11≤4*V ∧ 2*V≤(t-11)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum earlierDigit V) V = 0 ∧ J = V ∧
    (∀ i, i < J → nextColumns (columnSum earlierDigit V) V i = columnSum f J i) ∧
    (columnSum earlierDigit V) 0 = 3 ∧ (columnSum earlierDigit V) 1 = 10 ∧ (columnSum earlierDigit V) 2 = 11 ∧ (columnSum earlierDigit V) 3 = 14 ∧
    carry (columnSum earlierDigit V) 1 = 0 ∧ carry (columnSum earlierDigit V) 2 = 1 ∧ carry (columnSum earlierDigit V) 3 = 1 ∧ carry (columnSum earlierDigit V) 4 = 1 ∧
    backCarry (columnSum earlierDigit V) V 1 = 1 ∧ backCarry (columnSum earlierDigit V) V 2 = 1 ∧
    backCarry (columnSum earlierDigit V) V 3 = 1 ∧ backCarry (columnSum earlierDigit V) V 4 = 0 ∧
    ((columnSum f J 4 = 17 ∧ (columnSum earlierDigit V) 4 = 8 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 4 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 9 ∧
        carry (columnSum earlierDigit V) 5 = 1 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 14 ∧ (columnSum earlierDigit V) 4 = 6 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 1))) ∧
            V=2*j+1 ∧ columnSum earlierDigit V j % 2=0 ∧
            backCarry (columnSum earlierDigit V) V j=carry (columnSum earlierDigit V) (j+1) ∧
            backCarry (columnSum earlierDigit V) V (j+1)=carry (columnSum earlierDigit V) j)
        ∧ ∃ (twelfthDigit : Nat→Nat) (Z : Nat),
          Canonical (orbit 196 (t-12)) twelfthDigit Z ∧ 28≤Z ∧
          Admissible Z (columnSum twelfthDigit Z) ∧
          (t-12)+11≤4*Z ∧ 2*Z≤(t-12)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (8 ≤ Z ∧ carry (columnSum twelfthDigit Z) Z = 1 ∧ V = Z + 1 ∧
      (∀ i, i < V → nextColumns (columnSum twelfthDigit Z) Z i = columnSum earlierDigit V i) ∧
      (columnSum twelfthDigit Z) 0 = 12 ∧ (columnSum twelfthDigit Z) 2 = 4 ∧ (columnSum twelfthDigit Z) 3 = 9 ∧
      carry (columnSum twelfthDigit Z) 1 = 1 ∧ carry (columnSum twelfthDigit Z) 3 = 0 ∧ carry (columnSum twelfthDigit Z) 4 = 0 ∧
      backCarry (columnSum twelfthDigit Z) Z 2 = 0 ∧ backCarry (columnSum twelfthDigit Z) Z 3 = 1 ∧
      backCarry (columnSum twelfthDigit Z) Z 4 = 1 ∧ backCarry (columnSum twelfthDigit Z) Z 5 ≤ 1 ∧
      (((columnSum twelfthDigit Z) 1 = 7 ∧ carry (columnSum twelfthDigit Z) 2 = 0 ∧ backCarry (columnSum twelfthDigit Z) Z 1 = 0) ∨
       ((columnSum twelfthDigit Z) 1 = 16 ∧ carry (columnSum twelfthDigit Z) 2 = 1 ∧ backCarry (columnSum twelfthDigit Z) Z 1 = 1)) ∧
      ((columnSum earlierDigit V 4 = 8 ∧ (columnSum twelfthDigit Z) 4 = 18 ∧ carry (columnSum twelfthDigit Z) 5 = 1) ∨
       (columnSum earlierDigit V 4 = 4 ∧ (columnSum twelfthDigit Z) 4 = 14 ∧ carry (columnSum twelfthDigit Z) 5 = 1) ∨
       (columnSum earlierDigit V 4 = 9 ∧ (columnSum twelfthDigit Z) 4 = 9 ∧ carry (columnSum twelfthDigit Z) 5 = 0 ∧
         backCarry (columnSum twelfthDigit Z) Z 5 = 1) ∨
       (columnSum earlierDigit V 4 = 6 ∧ (columnSum twelfthDigit Z) 4 = 16 ∧ carry (columnSum twelfthDigit Z) 5 = 1))) ∧
            Z=2*j ∧
            columnSum twelfthDigit Z (j-1)=columnSum twelfthDigit Z j ∧
            backCarry (columnSum twelfthDigit Z) Z j=carry (columnSum twelfthDigit Z) j ∧
            backCarry (columnSum twelfthDigit Z) Z (j-1)=carry (columnSum twelfthDigit Z) (j+1) ∧
            backCarry (columnSum twelfthDigit Z) Z (j+1)=carry (columnSum twelfthDigit Z) (j-1))
        ∧ ∃ (thirteenthDigit : Nat→Nat) (Y : Nat),
          Canonical (orbit 196 (t-13)) thirteenthDigit Y ∧ 27≤Y ∧
          Admissible Y (columnSum thirteenthDigit Y) ∧
          (t-13)+11≤4*Y ∧ 2*Y≤(t-13)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (8 ≤ Y ∧ carry (columnSum thirteenthDigit Y) Y = 0 ∧ Y = Z ∧
      (∀ i, i < Z → nextColumns (columnSum thirteenthDigit Y) Y i = columnSum twelfthDigit Z i) ∧
      (columnSum thirteenthDigit Y) 0 = 6 ∧ carry (columnSum thirteenthDigit Y) 1 = 0 ∧ carry (columnSum thirteenthDigit Y) 2 = 0 ∧
      backCarry (columnSum thirteenthDigit Y) Y 1 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 3 = 0 ∧
      ((columnSum twelfthDigit Z 1 = 7 ∧ (columnSum thirteenthDigit Y) 1 = 3 ∧ (columnSum thirteenthDigit Y) 2 = 12 ∧
        carry (columnSum thirteenthDigit Y) 3 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 2 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 4 = 0 ∧
        (((columnSum thirteenthDigit Y) 3 = 4 ∧ carry (columnSum thirteenthDigit Y) 4 = 0 ∧
          ((columnSum twelfthDigit Z 4 = 18 ∧ (columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 14 ∧ (columnSum thirteenthDigit Y) 4 = 7 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 4 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 16 ∧ (columnSum thirteenthDigit Y) 4 = 8 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0))) ∨
         ((columnSum thirteenthDigit Y) 3 = 9 ∧ carry (columnSum thirteenthDigit Y) 4 = 1 ∧
          ((columnSum twelfthDigit Z 4 = 18 ∧ (columnSum thirteenthDigit Y) 4 = 8 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 14 ∧ (columnSum thirteenthDigit Y) 4 = 6 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 4 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 16 ∧ (columnSum thirteenthDigit Y) 4 = 7 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1))))) ∨
       (columnSum twelfthDigit Z 1 = 16 ∧ columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 1 = 8 ∧ (columnSum thirteenthDigit Y) 2 = 2 ∧ (columnSum thirteenthDigit Y) 3 = 4 ∧
        carry (columnSum thirteenthDigit Y) 3 = 0 ∧ carry (columnSum thirteenthDigit Y) 4 = 0 ∧
        backCarry (columnSum thirteenthDigit Y) Y 2 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 4 = 1 ∧
        (((columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
         ((columnSum thirteenthDigit Y) 4 = 14 ∧ carry (columnSum thirteenthDigit Y) 5 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1))))) ∧ 28≤Y ∧ Y=2*j ∧
            columnSum thirteenthDigit Y (j-1)=columnSum thirteenthDigit Y j ∧
            backCarry (columnSum thirteenthDigit Y) Y j=carry (columnSum thirteenthDigit Y) j ∧
            backCarry (columnSum thirteenthDigit Y) Y (j-1)=carry (columnSum thirteenthDigit Y) (j+1) ∧
            backCarry (columnSum thirteenthDigit Y) Y (j+1)=carry (columnSum thirteenthDigit Y) (j-1) ∧
            wordPrefix (columnSum thirteenthDigit Y) 5≠[6,8,2,4,14])
        ∧ ∃ (fourteenthDigit : Nat→Nat) (X : Nat),
          Canonical (orbit 196 (t-14)) fourteenthDigit X ∧ 27≤X ∧
          Admissible X (columnSum fourteenthDigit X) ∧
          (t-14)+11≤4*X ∧ 2*X≤(t-14)+7 ∧
          (columnSum p L j=7 → L=2*j+3 → columnSum twelfthDigit Z 1=16 →
            ((10≤Y ∧ 9≤X ∧ nextWidth (columnSum fourteenthDigit X) X=Y ∧
      (∀ i, i<Y → nextColumns (columnSum fourteenthDigit X) X i=columnSum thirteenthDigit Y i) ∧
      backCarry (columnSum fourteenthDigit X) X 5≤1 ∧
      ((carry (columnSum fourteenthDigit X) X=0 ∧ X=Y ∧ (columnSum fourteenthDigit X) 0=3 ∧ (columnSum fourteenthDigit X) 1=4 ∧ (columnSum fourteenthDigit X) 2=1 ∧ (columnSum fourteenthDigit X) 3=2 ∧ (columnSum fourteenthDigit X) 4=4 ∧
      carry (columnSum fourteenthDigit X) 1=0 ∧ carry (columnSum fourteenthDigit X) 2=0 ∧ carry (columnSum fourteenthDigit X) 3=0 ∧ carry (columnSum fourteenthDigit X) 4=0 ∧ carry (columnSum fourteenthDigit X) 5=0 ∧
      backCarry (columnSum fourteenthDigit X) X 1=0 ∧ backCarry (columnSum fourteenthDigit X) X 2=0 ∧ backCarry (columnSum fourteenthDigit X) X 3=0 ∧
      backCarry (columnSum fourteenthDigit X) X 4=0 ∧ backCarry (columnSum fourteenthDigit X) X 5=1) ∨
       (carry (columnSum fourteenthDigit X) X=1 ∧ Y=X+1 ∧ (columnSum fourteenthDigit X) 0=15 ∧ carry (columnSum fourteenthDigit X) 1=1 ∧ (((columnSum fourteenthDigit X) 1=2 ∧ carry (columnSum fourteenthDigit X) 2=0 ∧ backCarry (columnSum fourteenthDigit X) X 1=0 ∧
        (columnSum fourteenthDigit X) 2=0 ∧ carry (columnSum fourteenthDigit X) 3=0 ∧ backCarry (columnSum fourteenthDigit X) X 2=0 ∧ (((columnSum fourteenthDigit X) 3=4 ∧ carry (columnSum fourteenthDigit X) 4=0 ∧ backCarry (columnSum fourteenthDigit X) X 3=0) ∨
       ((columnSum fourteenthDigit X) 3=13 ∧ carry (columnSum fourteenthDigit X) 4=1 ∧ backCarry (columnSum fourteenthDigit X) X 3=1))) ∨
      ((columnSum fourteenthDigit X) 1=11 ∧ carry (columnSum fourteenthDigit X) 2=1 ∧ backCarry (columnSum fourteenthDigit X) X 1=1 ∧
        (columnSum fourteenthDigit X) 2=0 ∧ carry (columnSum fourteenthDigit X) 3=0 ∧ backCarry (columnSum fourteenthDigit X) X 2=0 ∧ (((columnSum fourteenthDigit X) 3=4 ∧ carry (columnSum fourteenthDigit X) 4=0 ∧ backCarry (columnSum fourteenthDigit X) X 3=0) ∨
       ((columnSum fourteenthDigit X) 3=13 ∧ carry (columnSum fourteenthDigit X) 4=1 ∧ backCarry (columnSum fourteenthDigit X) X 3=1))) ∨
      ((columnSum fourteenthDigit X) 1=11 ∧ carry (columnSum fourteenthDigit X) 2=1 ∧ backCarry (columnSum fourteenthDigit X) X 1=1 ∧
        (columnSum fourteenthDigit X) 2=9 ∧ carry (columnSum fourteenthDigit X) 3=1 ∧ backCarry (columnSum fourteenthDigit X) X 2=1 ∧
        (columnSum fourteenthDigit X) 3=13 ∧ carry (columnSum fourteenthDigit X) 4=1 ∧ backCarry (columnSum fourteenthDigit X) X 3=1)) ∧ (((columnSum fourteenthDigit X) 4=5 ∧ carry (columnSum fourteenthDigit X) 5=0 ∧ backCarry (columnSum fourteenthDigit X) X 4=0) ∨
       ((columnSum fourteenthDigit X) 4=14 ∧ carry (columnSum fourteenthDigit X) 5=1 ∧ backCarry (columnSum fourteenthDigit X) X 4=1))))) ∧
    carry (columnSum fourteenthDigit X) X = 1 ∧ Y = X + 1 ∧
      columnSum fourteenthDigit X 0 = 15 ∧ columnSum fourteenthDigit X 1 = 11 ∧
      columnSum fourteenthDigit X 2 = 9 ∧ columnSum fourteenthDigit X 3 = 13 ∧
      carry (columnSum fourteenthDigit X) 1 = 1 ∧ carry (columnSum fourteenthDigit X) 2 = 1 ∧
      carry (columnSum fourteenthDigit X) 3 = 1 ∧ carry (columnSum fourteenthDigit X) 4 = 1 ∧
      backCarry (columnSum fourteenthDigit X) X 1 = 1 ∧
      backCarry (columnSum fourteenthDigit X) X 2 = 1 ∧
      backCarry (columnSum fourteenthDigit X) X 3 = 1 ∧
      ((columnSum fourteenthDigit X 4 = 5 ∧ carry (columnSum fourteenthDigit X) 5 = 0 ∧
         backCarry (columnSum fourteenthDigit X) X 4 = 0) ∨
       (columnSum fourteenthDigit X 4 = 14 ∧ carry (columnSum fourteenthDigit X) 5 = 1 ∧
         backCarry (columnSum fourteenthDigit X) X 4 = 1)) ∧
      backCarry (columnSum fourteenthDigit X) X 5 ≤ 1) ∧ 8≤t-14 ∧ X=2*j-1 ∧
            columnSum fourteenthDigit X (j-1)%2=0 ∧
            backCarry (columnSum fourteenthDigit X) X (j-1)=carry (columnSum fourteenthDigit X) j ∧
            backCarry (columnSum fourteenthDigit X) X j=carry (columnSum fourteenthDigit X) (j-1))
        ∧ ∃ (fifteenthDigit : Nat→Nat) (S : Nat),
          Canonical (orbit 196 (t-15)) fifteenthDigit S ∧ 27≤S ∧
          Admissible S (columnSum fifteenthDigit S) ∧
          (t-15)+11≤4*S ∧ 2*S≤(t-15)+7 ∧
          (columnSum p L j=7 → L=2*j+3 → columnSum twelfthDigit Z 1=16 →
            (10 ≤ X ∧ 10 ≤ S ∧ carry (columnSum fifteenthDigit S) S = 0 ∧ S = X ∧
      (∀ k, k < X → nextColumns (columnSum fifteenthDigit S) S k = columnSum fourteenthDigit X k) ∧
      (columnSum fifteenthDigit S) 0 = 7 ∧ (columnSum fifteenthDigit S) 1 = 15 ∧ (columnSum fifteenthDigit S) 2 = 14 ∧ (columnSum fifteenthDigit S) 3 = 6 ∧
      carry (columnSum fifteenthDigit S) 1 = 0 ∧ carry (columnSum fifteenthDigit S) 2 = 1 ∧ carry (columnSum fifteenthDigit S) 3 = 1 ∧
      carry (columnSum fifteenthDigit S) 4 = 0 ∧ carry (columnSum fifteenthDigit S) 5 = 0 ∧
      backCarry (columnSum fifteenthDigit S) S 1 = 1 ∧ backCarry (columnSum fifteenthDigit S) S 2 = 1 ∧
      backCarry (columnSum fifteenthDigit S) S 3 = 0 ∧ backCarry (columnSum fifteenthDigit S) S 4 = 0 ∧
      ((columnSum fourteenthDigit X 4 = 5 ∧ (columnSum fifteenthDigit S) 4 = 2 ∧ backCarry (columnSum fifteenthDigit S) S 5 = 1) ∨
       (columnSum fourteenthDigit X 4 = 14 ∧ (columnSum fifteenthDigit S) 4 = 7 ∧ backCarry (columnSum fifteenthDigit S) S 5 = 0))) ∧ 7≤t-15 ∧ S=2*j-1 ∧
            columnSum fifteenthDigit S (j-1)%2=0 ∧
            backCarry (columnSum fifteenthDigit S) S (j-1)=carry (columnSum fifteenthDigit S) j ∧
            backCarry (columnSum fifteenthDigit S) S j=carry (columnSum fifteenthDigit S) (j-1))
        ∧ ∃ (sixteenthDigit : Nat→Nat) (R16 : Nat),
          Canonical (orbit 196 (t-16)) sixteenthDigit R16 ∧ 27≤R16 ∧
          Admissible R16 (columnSum sixteenthDigit R16) ∧
          (t-16)+11≤4*R16 ∧ 2*R16≤(t-16)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            columnSum twelfthDigit Z 1=16 →
            ((9 ≤ S ∧ 8 ≤ R16 ∧
      nextWidth (columnSum sixteenthDigit R16) R16 = S ∧
      (∀ k, k < S → nextColumns (columnSum sixteenthDigit R16) R16 k = columnSum fifteenthDigit S k) ∧
      backCarry (columnSum sixteenthDigit R16) R16 5 ≤ 1 ∧
      ((carry (columnSum sixteenthDigit R16) R16 = 0 ∧ R16 = S ∧
        ((columnSum sixteenthDigit R16) 0 = 3 ∧ (columnSum sixteenthDigit R16) 1 = 17 ∧ (columnSum sixteenthDigit R16) 2 = 16 ∧ (columnSum sixteenthDigit R16) 3 = 12 ∧
      carry (columnSum sixteenthDigit R16) 1 = 0 ∧ carry (columnSum sixteenthDigit R16) 2 = 1 ∧ carry (columnSum sixteenthDigit R16) 3 = 1 ∧
      carry (columnSum sixteenthDigit R16) 4 = 1 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧
      backCarry (columnSum sixteenthDigit R16) R16 1 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 2 = 1 ∧
      backCarry (columnSum sixteenthDigit R16) R16 3 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 4 = 1 ∧
      ((columnSum fifteenthDigit S 4 = 2 ∧ (columnSum sixteenthDigit R16) 4 = 10 ∧ backCarry (columnSum sixteenthDigit R16) R16 5 = 1) ∨
       (columnSum fifteenthDigit S 4 = 7 ∧ (columnSum sixteenthDigit R16) 4 = 13 ∧ backCarry (columnSum sixteenthDigit R16) R16 5 = 0)))) ∨
       (carry (columnSum sixteenthDigit R16) R16 = 1 ∧ S = R16 + 1 ∧
        ((columnSum sixteenthDigit R16) 0 = 16 ∧ carry (columnSum sixteenthDigit R16) 1 = 1 ∧
      (((columnSum sixteenthDigit R16) 1 = 8 ∧ carry (columnSum sixteenthDigit R16) 2 = 0 ∧ backCarry (columnSum sixteenthDigit R16) R16 1 = 0) ∨
       ((columnSum sixteenthDigit R16) 1 = 17 ∧ carry (columnSum sixteenthDigit R16) 2 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 1 = 1)) ∧
      (((((columnSum sixteenthDigit R16) 2 = 6 ∧ carry (columnSum sixteenthDigit R16) 3 = 0 ∧ backCarry (columnSum sixteenthDigit R16) R16 2 = 0) ∨
         ((columnSum sixteenthDigit R16) 2 = 15 ∧ carry (columnSum sixteenthDigit R16) 3 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 2 = 1)) ∧
        (columnSum sixteenthDigit R16) 3 = 0 ∧ carry (columnSum sixteenthDigit R16) 4 = 0 ∧ backCarry (columnSum sixteenthDigit R16) R16 3 = 0 ∧
        ((columnSum fifteenthDigit S 4 = 2 ∧
          (((columnSum sixteenthDigit R16) 4 = 2 ∧ carry (columnSum sixteenthDigit R16) 5 = 0 ∧ backCarry (columnSum sixteenthDigit R16) R16 4 = 0) ∨
           ((columnSum sixteenthDigit R16) 4 = 11 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 4 = 1))) ∨
        (columnSum fifteenthDigit S 4 = 7 ∧
          (((columnSum sixteenthDigit R16) 4 = 7 ∧ carry (columnSum sixteenthDigit R16) 5 = 0 ∧ backCarry (columnSum sixteenthDigit R16) R16 4 = 0) ∨
           ((columnSum sixteenthDigit R16) 4 = 16 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 4 = 1))))) ∨
       ((columnSum sixteenthDigit R16) 2 = 15 ∧ carry (columnSum sixteenthDigit R16) 3 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 2 = 1 ∧
        (columnSum sixteenthDigit R16) 3 = 9 ∧ carry (columnSum sixteenthDigit R16) 4 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 3 = 1 ∧
        backCarry (columnSum sixteenthDigit R16) R16 4 = 1 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧
        ((columnSum fifteenthDigit S 4 = 2 ∧ (columnSum sixteenthDigit R16) 4 = 11) ∨ (columnSum fifteenthDigit S 4 = 7 ∧ (columnSum sixteenthDigit R16) 4 = 16)))))))) ∧
    carry (columnSum sixteenthDigit R16) R16 = 1 ∧ S = R16 + 1 ∧
      columnSum sixteenthDigit R16 0 = 16 ∧ columnSum sixteenthDigit R16 1 = 17 ∧ columnSum sixteenthDigit R16 2 = 15 ∧
      carry (columnSum sixteenthDigit R16) 1 = 1 ∧ carry (columnSum sixteenthDigit R16) 2 = 1 ∧
      carry (columnSum sixteenthDigit R16) 3 = 1 ∧
      backCarry (columnSum sixteenthDigit R16) R16 1 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 2 = 1 ∧
      (((columnSum sixteenthDigit R16 3 = 0 ∧ carry (columnSum sixteenthDigit R16) 4 = 0 ∧
          backCarry (columnSum sixteenthDigit R16) R16 3 = 0 ∧
          ((columnSum fifteenthDigit S 4 = 2 ∧
            ((columnSum sixteenthDigit R16 4 = 2 ∧ carry (columnSum sixteenthDigit R16) 5 = 0 ∧
               backCarry (columnSum sixteenthDigit R16) R16 4 = 0) ∨
             (columnSum sixteenthDigit R16 4 = 11 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧
               backCarry (columnSum sixteenthDigit R16) R16 4 = 1))) ∨
           (columnSum fifteenthDigit S 4 = 7 ∧
            ((columnSum sixteenthDigit R16 4 = 7 ∧ carry (columnSum sixteenthDigit R16) 5 = 0 ∧
               backCarry (columnSum sixteenthDigit R16) R16 4 = 0) ∨
             (columnSum sixteenthDigit R16 4 = 16 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧
               backCarry (columnSum sixteenthDigit R16) R16 4 = 1))))) ∨
        (columnSum sixteenthDigit R16 3 = 9 ∧ carry (columnSum sixteenthDigit R16) 4 = 1 ∧
          backCarry (columnSum sixteenthDigit R16) R16 3 = 1 ∧
          backCarry (columnSum sixteenthDigit R16) R16 4 = 1 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧
          ((columnSum fifteenthDigit S 4 = 2 ∧ columnSum sixteenthDigit R16 4 = 11) ∨
           (columnSum fifteenthDigit S 4 = 7 ∧ columnSum sixteenthDigit R16 4 = 16))))) ∧
      backCarry (columnSum sixteenthDigit R16) R16 5 ≤ 1) ∧ 6≤t-16 ∧ 15≤j ∧ 28≤R16 ∧ R16=2*j-2 ∧
            columnSum sixteenthDigit R16 (j-2)=columnSum sixteenthDigit R16 (j-1) ∧
            backCarry (columnSum sixteenthDigit R16) R16 (j-1)=carry (columnSum sixteenthDigit R16) (j-1) ∧
            backCarry (columnSum sixteenthDigit R16) R16 (j-2)=carry (columnSum sixteenthDigit R16) j ∧
            backCarry (columnSum sixteenthDigit R16) R16 j=carry (columnSum sixteenthDigit R16) (j-2))
        ∧ ∃ (seventeenthDigit : Nat→Nat) (R17 : Nat),
          Canonical (orbit 196 (t-17)) seventeenthDigit R17 ∧ 26≤R17 ∧
          Admissible R17 (columnSum seventeenthDigit R17) ∧
          (t-17)+11≤4*R17 ∧ 2*R17≤(t-17)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            columnSum twelfthDigit Z 1=16 →
            (5 ≤ R17 ∧ carry (columnSum seventeenthDigit R17) R17 = 0 ∧ R17 = R16 ∧
      nextWidth (columnSum seventeenthDigit R17) R17 = R16 ∧
      (∀ a, a < R16 → nextColumns (columnSum seventeenthDigit R17) R17 a = columnSum sixteenthDigit R16 a) ∧
      (columnSum seventeenthDigit R17) 0 = 8 ∧ (columnSum seventeenthDigit R17) 1 = 8 ∧ (columnSum seventeenthDigit R17) 2 = 17 ∧
      carry (columnSum seventeenthDigit R17) 1 = 0 ∧ carry (columnSum seventeenthDigit R17) 2 = 0 ∧ carry (columnSum seventeenthDigit R17) 3 = 1 ∧ carry (columnSum seventeenthDigit R17) 4 = 1 ∧
      backCarry (columnSum seventeenthDigit R17) R17 1 = 0 ∧ backCarry (columnSum seventeenthDigit R17) R17 2 = 1 ∧ backCarry (columnSum seventeenthDigit R17) R17 3 = 1 ∧
      ((columnSum sixteenthDigit R16 3 = 0 ∧ (columnSum seventeenthDigit R17) 3 = 9 ∧ backCarry (columnSum seventeenthDigit R17) R17 4 = 1 ∧
         carry (columnSum seventeenthDigit R17) 5 = 1 ∧
         ((columnSum sixteenthDigit R16 4 = 2 ∧ (columnSum seventeenthDigit R17) 4 = 10 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 1) ∨
          (columnSum sixteenthDigit R16 4 = 11 ∧ (columnSum seventeenthDigit R17) 4 = 15 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 0) ∨
          (columnSum sixteenthDigit R16 4 = 7 ∧ (columnSum seventeenthDigit R17) 4 = 13 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 0) ∨
          (columnSum sixteenthDigit R16 4 = 16 ∧ (columnSum seventeenthDigit R17) 4 = 17 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 1))) ∨
       (columnSum sixteenthDigit R16 3 = 9 ∧ (columnSum seventeenthDigit R17) 3 = 14 ∧ backCarry (columnSum seventeenthDigit R17) R17 4 = 0 ∧
         carry (columnSum seventeenthDigit R17) 5 = 0 ∧
         ((columnSum sixteenthDigit R16 4 = 11 ∧ (columnSum seventeenthDigit R17) 4 = 5 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 0) ∨
          (columnSum sixteenthDigit R16 4 = 16 ∧ (columnSum seventeenthDigit R17) 4 = 7 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 1))))) ∧ 5≤t-17 ∧ 15≤j ∧ 28≤R17 ∧ R17=2*j-2 ∧
            columnSum seventeenthDigit R17 (j-2)=columnSum seventeenthDigit R17 (j-1) ∧
            backCarry (columnSum seventeenthDigit R17) R17 (j-1)=carry (columnSum seventeenthDigit R17) (j-1) ∧
            backCarry (columnSum seventeenthDigit R17) R17 (j-2)=carry (columnSum seventeenthDigit R17) j ∧
            backCarry (columnSum seventeenthDigit R17) R17 j=carry (columnSum seventeenthDigit R17) (j-2)) := by
  exact Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSixteenthSeventeenthAncestors.global_not_nine_three_nongrowing_zero_ten_sixteenth_seventeenth_ancestors
    t ell W d e g hCommon hK3

example (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)
    (p : Nat→Nat) (L : Nat)
    (hHistory : EarlierHistory t W g p L)
    (hEleven : columnSum g W 0=11)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hZero : columnSum g W 1=0)
    (hGTen : columnSum g W 2=10) :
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
            backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j) ∧
          (columnSum p L j=7 → L=2*j+3 →
          (carry (columnSum c M) (j-1)≤1 ∧ (columnSum c M) j%2=0 ∧ (columnSum c M) (j+1)=(columnSum c M) (j-1) ∧
    backCarry (columnSum c M) M (j-1)=carry (columnSum c M) (j+2) ∧
    backCarry (columnSum c M) M j=carry (columnSum c M) (j+1) ∧
    backCarry (columnSum c M) M (j+1)=carry (columnSum c M) j ∧
    backCarry (columnSum c M) M (j+2)=carry (columnSum c M) (j-1) ∧
    ((columnSum b K j=8 ∧
       (((columnSum c M) j≤8 ∧ (columnSum c M) (j-1)+(columnSum c M) j=8 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=18 ∧ carry (columnSum c M) (j-1)=0 ∧
          carry (columnSum c M) j=0 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1) ∨
        ((columnSum c M) j≤6 ∧ (columnSum c M) (j-1)+(columnSum c M) j=17 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=1) ∨
        (10≤(columnSum c M) j ∧ (columnSum c M) j≤16 ∧ (columnSum c M) (j-1)+(columnSum c M) j=26 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1))) ∨
     (columnSum b K j=18 ∧
       (((columnSum c M) (j-1)=9 ∧ (columnSum c M) j=8 ∧ carry (columnSum c M) (j-1)=1 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=0 ∧ carry (columnSum c M) (j+2)=0) ∨
        ((columnSum c M) (j-1)=18 ∧ (columnSum c M) j=18 ∧
          carry (columnSum c M) j=1 ∧ carry (columnSum c M) (j+1)=1 ∧ carry (columnSum c M) (j+2)=1)))))) ∧
        ∃ (f : Nat→Nat) (J : Nat),
          Canonical (orbit 196 (t-10)) f J ∧ 28≤J ∧
          Admissible J (columnSum f J) ∧
          (t-10)+11≤4*J ∧ 2*J≤(t-10)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum f J) J = 0 ∧ M = J ∧
    (∀ i, i < M → nextColumns (columnSum f J) J i = columnSum c M i) ∧
    columnSum f J 0 = 7 ∧ columnSum f J 1 = 1 ∧
    columnSum f J 2 = 4 ∧ columnSum f J 3 = 9 ∧
    carry (columnSum f J) 1 = 0 ∧ carry (columnSum f J) 2 = 0 ∧
    carry (columnSum f J) 3 = 0 ∧ carry (columnSum f J) 4 = 0 ∧
    backCarry (columnSum f J) J 1 = 0 ∧ backCarry (columnSum f J) J 2 = 0 ∧
    backCarry (columnSum f J) J 3 = 1 ∧ backCarry (columnSum f J) J 4 = 1 ∧
    ((columnSum c M 4 = 14 ∧ columnSum f J 4 = 17 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 0) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 9 ∧
        carry (columnSum f J) 5 = 0 ∧ backCarry (columnSum f J) J 5 = 1) ∨
      (columnSum c M 4 = 9 ∧ columnSum f J 4 = 14 ∧
        carry (columnSum f J) 5 = 1 ∧ backCarry (columnSum f J) J 5 = 1))) ∧
            J=2*j+1 ∧ columnSum f J j % 2=0 ∧
            backCarry (columnSum f J) J j=carry (columnSum f J) (j+1) ∧
            backCarry (columnSum f J) J (j+1)=carry (columnSum f J) j)
        ∧ ∃ (earlierDigit : Nat→Nat) (V : Nat),
          Canonical (orbit 196 (t-11)) earlierDigit V ∧ 28≤V ∧
          Admissible V (columnSum earlierDigit V) ∧
          (t-11)+11≤4*V ∧ 2*V≤(t-11)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (carry (columnSum earlierDigit V) V = 0 ∧ J = V ∧
    (∀ i, i < J → nextColumns (columnSum earlierDigit V) V i = columnSum f J i) ∧
    (columnSum earlierDigit V) 0 = 3 ∧ (columnSum earlierDigit V) 1 = 10 ∧ (columnSum earlierDigit V) 2 = 11 ∧ (columnSum earlierDigit V) 3 = 14 ∧
    carry (columnSum earlierDigit V) 1 = 0 ∧ carry (columnSum earlierDigit V) 2 = 1 ∧ carry (columnSum earlierDigit V) 3 = 1 ∧ carry (columnSum earlierDigit V) 4 = 1 ∧
    backCarry (columnSum earlierDigit V) V 1 = 1 ∧ backCarry (columnSum earlierDigit V) V 2 = 1 ∧
    backCarry (columnSum earlierDigit V) V 3 = 1 ∧ backCarry (columnSum earlierDigit V) V 4 = 0 ∧
    ((columnSum f J 4 = 17 ∧ (columnSum earlierDigit V) 4 = 8 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 4 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 9 ∧ (columnSum earlierDigit V) 4 = 9 ∧
        carry (columnSum earlierDigit V) 5 = 1 ∧ backCarry (columnSum earlierDigit V) V 5 = 0) ∨
      (columnSum f J 4 = 14 ∧ (columnSum earlierDigit V) 4 = 6 ∧
        carry (columnSum earlierDigit V) 5 = 0 ∧ backCarry (columnSum earlierDigit V) V 5 = 1))) ∧
            V=2*j+1 ∧ columnSum earlierDigit V j % 2=0 ∧
            backCarry (columnSum earlierDigit V) V j=carry (columnSum earlierDigit V) (j+1) ∧
            backCarry (columnSum earlierDigit V) V (j+1)=carry (columnSum earlierDigit V) j)
        ∧ ∃ (twelfthDigit : Nat→Nat) (Z : Nat),
          Canonical (orbit 196 (t-12)) twelfthDigit Z ∧ 28≤Z ∧
          Admissible Z (columnSum twelfthDigit Z) ∧
          (t-12)+11≤4*Z ∧ 2*Z≤(t-12)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (8 ≤ Z ∧ carry (columnSum twelfthDigit Z) Z = 1 ∧ V = Z + 1 ∧
      (∀ i, i < V → nextColumns (columnSum twelfthDigit Z) Z i = columnSum earlierDigit V i) ∧
      (columnSum twelfthDigit Z) 0 = 12 ∧ (columnSum twelfthDigit Z) 2 = 4 ∧ (columnSum twelfthDigit Z) 3 = 9 ∧
      carry (columnSum twelfthDigit Z) 1 = 1 ∧ carry (columnSum twelfthDigit Z) 3 = 0 ∧ carry (columnSum twelfthDigit Z) 4 = 0 ∧
      backCarry (columnSum twelfthDigit Z) Z 2 = 0 ∧ backCarry (columnSum twelfthDigit Z) Z 3 = 1 ∧
      backCarry (columnSum twelfthDigit Z) Z 4 = 1 ∧ backCarry (columnSum twelfthDigit Z) Z 5 ≤ 1 ∧
      (((columnSum twelfthDigit Z) 1 = 7 ∧ carry (columnSum twelfthDigit Z) 2 = 0 ∧ backCarry (columnSum twelfthDigit Z) Z 1 = 0) ∨
       ((columnSum twelfthDigit Z) 1 = 16 ∧ carry (columnSum twelfthDigit Z) 2 = 1 ∧ backCarry (columnSum twelfthDigit Z) Z 1 = 1)) ∧
      ((columnSum earlierDigit V 4 = 8 ∧ (columnSum twelfthDigit Z) 4 = 18 ∧ carry (columnSum twelfthDigit Z) 5 = 1) ∨
       (columnSum earlierDigit V 4 = 4 ∧ (columnSum twelfthDigit Z) 4 = 14 ∧ carry (columnSum twelfthDigit Z) 5 = 1) ∨
       (columnSum earlierDigit V 4 = 9 ∧ (columnSum twelfthDigit Z) 4 = 9 ∧ carry (columnSum twelfthDigit Z) 5 = 0 ∧
         backCarry (columnSum twelfthDigit Z) Z 5 = 1) ∨
       (columnSum earlierDigit V 4 = 6 ∧ (columnSum twelfthDigit Z) 4 = 16 ∧ carry (columnSum twelfthDigit Z) 5 = 1))) ∧
            Z=2*j ∧
            columnSum twelfthDigit Z (j-1)=columnSum twelfthDigit Z j ∧
            backCarry (columnSum twelfthDigit Z) Z j=carry (columnSum twelfthDigit Z) j ∧
            backCarry (columnSum twelfthDigit Z) Z (j-1)=carry (columnSum twelfthDigit Z) (j+1) ∧
            backCarry (columnSum twelfthDigit Z) Z (j+1)=carry (columnSum twelfthDigit Z) (j-1))
        ∧ ∃ (thirteenthDigit : Nat→Nat) (Y : Nat),
          Canonical (orbit 196 (t-13)) thirteenthDigit Y ∧ 27≤Y ∧
          Admissible Y (columnSum thirteenthDigit Y) ∧
          (t-13)+11≤4*Y ∧ 2*Y≤(t-13)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            (8 ≤ Y ∧ carry (columnSum thirteenthDigit Y) Y = 0 ∧ Y = Z ∧
      (∀ i, i < Z → nextColumns (columnSum thirteenthDigit Y) Y i = columnSum twelfthDigit Z i) ∧
      (columnSum thirteenthDigit Y) 0 = 6 ∧ carry (columnSum thirteenthDigit Y) 1 = 0 ∧ carry (columnSum thirteenthDigit Y) 2 = 0 ∧
      backCarry (columnSum thirteenthDigit Y) Y 1 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 3 = 0 ∧
      ((columnSum twelfthDigit Z 1 = 7 ∧ (columnSum thirteenthDigit Y) 1 = 3 ∧ (columnSum thirteenthDigit Y) 2 = 12 ∧
        carry (columnSum thirteenthDigit Y) 3 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 2 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 4 = 0 ∧
        (((columnSum thirteenthDigit Y) 3 = 4 ∧ carry (columnSum thirteenthDigit Y) 4 = 0 ∧
          ((columnSum twelfthDigit Z 4 = 18 ∧ (columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 14 ∧ (columnSum thirteenthDigit Y) 4 = 7 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 4 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 16 ∧ (columnSum thirteenthDigit Y) 4 = 8 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0))) ∨
         ((columnSum thirteenthDigit Y) 3 = 9 ∧ carry (columnSum thirteenthDigit Y) 4 = 1 ∧
          ((columnSum twelfthDigit Z 4 = 18 ∧ (columnSum thirteenthDigit Y) 4 = 8 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 14 ∧ (columnSum thirteenthDigit Y) 4 = 6 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 4 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 0) ∨
           (columnSum twelfthDigit Z 4 = 16 ∧ (columnSum thirteenthDigit Y) 4 = 7 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1))))) ∨
       (columnSum twelfthDigit Z 1 = 16 ∧ columnSum twelfthDigit Z 4 = 9 ∧ (columnSum thirteenthDigit Y) 1 = 8 ∧ (columnSum thirteenthDigit Y) 2 = 2 ∧ (columnSum thirteenthDigit Y) 3 = 4 ∧
        carry (columnSum thirteenthDigit Y) 3 = 0 ∧ carry (columnSum thirteenthDigit Y) 4 = 0 ∧
        backCarry (columnSum thirteenthDigit Y) Y 2 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 4 = 1 ∧
        (((columnSum thirteenthDigit Y) 4 = 9 ∧ carry (columnSum thirteenthDigit Y) 5 = 0 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1) ∨
         ((columnSum thirteenthDigit Y) 4 = 14 ∧ carry (columnSum thirteenthDigit Y) 5 = 1 ∧ backCarry (columnSum thirteenthDigit Y) Y 5 = 1))))) ∧ 28≤Y ∧ Y=2*j ∧
            columnSum thirteenthDigit Y (j-1)=columnSum thirteenthDigit Y j ∧
            backCarry (columnSum thirteenthDigit Y) Y j=carry (columnSum thirteenthDigit Y) j ∧
            backCarry (columnSum thirteenthDigit Y) Y (j-1)=carry (columnSum thirteenthDigit Y) (j+1) ∧
            backCarry (columnSum thirteenthDigit Y) Y (j+1)=carry (columnSum thirteenthDigit Y) (j-1) ∧
            wordPrefix (columnSum thirteenthDigit Y) 5≠[6,8,2,4,14])
        ∧ ∃ (fourteenthDigit : Nat→Nat) (X : Nat),
          Canonical (orbit 196 (t-14)) fourteenthDigit X ∧ 27≤X ∧
          Admissible X (columnSum fourteenthDigit X) ∧
          (t-14)+11≤4*X ∧ 2*X≤(t-14)+7 ∧
          (columnSum p L j=7 → L=2*j+3 → columnSum twelfthDigit Z 1=16 →
            ((10≤Y ∧ 9≤X ∧ nextWidth (columnSum fourteenthDigit X) X=Y ∧
      (∀ i, i<Y → nextColumns (columnSum fourteenthDigit X) X i=columnSum thirteenthDigit Y i) ∧
      backCarry (columnSum fourteenthDigit X) X 5≤1 ∧
      ((carry (columnSum fourteenthDigit X) X=0 ∧ X=Y ∧ (columnSum fourteenthDigit X) 0=3 ∧ (columnSum fourteenthDigit X) 1=4 ∧ (columnSum fourteenthDigit X) 2=1 ∧ (columnSum fourteenthDigit X) 3=2 ∧ (columnSum fourteenthDigit X) 4=4 ∧
      carry (columnSum fourteenthDigit X) 1=0 ∧ carry (columnSum fourteenthDigit X) 2=0 ∧ carry (columnSum fourteenthDigit X) 3=0 ∧ carry (columnSum fourteenthDigit X) 4=0 ∧ carry (columnSum fourteenthDigit X) 5=0 ∧
      backCarry (columnSum fourteenthDigit X) X 1=0 ∧ backCarry (columnSum fourteenthDigit X) X 2=0 ∧ backCarry (columnSum fourteenthDigit X) X 3=0 ∧
      backCarry (columnSum fourteenthDigit X) X 4=0 ∧ backCarry (columnSum fourteenthDigit X) X 5=1) ∨
       (carry (columnSum fourteenthDigit X) X=1 ∧ Y=X+1 ∧ (columnSum fourteenthDigit X) 0=15 ∧ carry (columnSum fourteenthDigit X) 1=1 ∧ (((columnSum fourteenthDigit X) 1=2 ∧ carry (columnSum fourteenthDigit X) 2=0 ∧ backCarry (columnSum fourteenthDigit X) X 1=0 ∧
        (columnSum fourteenthDigit X) 2=0 ∧ carry (columnSum fourteenthDigit X) 3=0 ∧ backCarry (columnSum fourteenthDigit X) X 2=0 ∧ (((columnSum fourteenthDigit X) 3=4 ∧ carry (columnSum fourteenthDigit X) 4=0 ∧ backCarry (columnSum fourteenthDigit X) X 3=0) ∨
       ((columnSum fourteenthDigit X) 3=13 ∧ carry (columnSum fourteenthDigit X) 4=1 ∧ backCarry (columnSum fourteenthDigit X) X 3=1))) ∨
      ((columnSum fourteenthDigit X) 1=11 ∧ carry (columnSum fourteenthDigit X) 2=1 ∧ backCarry (columnSum fourteenthDigit X) X 1=1 ∧
        (columnSum fourteenthDigit X) 2=0 ∧ carry (columnSum fourteenthDigit X) 3=0 ∧ backCarry (columnSum fourteenthDigit X) X 2=0 ∧ (((columnSum fourteenthDigit X) 3=4 ∧ carry (columnSum fourteenthDigit X) 4=0 ∧ backCarry (columnSum fourteenthDigit X) X 3=0) ∨
       ((columnSum fourteenthDigit X) 3=13 ∧ carry (columnSum fourteenthDigit X) 4=1 ∧ backCarry (columnSum fourteenthDigit X) X 3=1))) ∨
      ((columnSum fourteenthDigit X) 1=11 ∧ carry (columnSum fourteenthDigit X) 2=1 ∧ backCarry (columnSum fourteenthDigit X) X 1=1 ∧
        (columnSum fourteenthDigit X) 2=9 ∧ carry (columnSum fourteenthDigit X) 3=1 ∧ backCarry (columnSum fourteenthDigit X) X 2=1 ∧
        (columnSum fourteenthDigit X) 3=13 ∧ carry (columnSum fourteenthDigit X) 4=1 ∧ backCarry (columnSum fourteenthDigit X) X 3=1)) ∧ (((columnSum fourteenthDigit X) 4=5 ∧ carry (columnSum fourteenthDigit X) 5=0 ∧ backCarry (columnSum fourteenthDigit X) X 4=0) ∨
       ((columnSum fourteenthDigit X) 4=14 ∧ carry (columnSum fourteenthDigit X) 5=1 ∧ backCarry (columnSum fourteenthDigit X) X 4=1))))) ∧
    carry (columnSum fourteenthDigit X) X = 1 ∧ Y = X + 1 ∧
      columnSum fourteenthDigit X 0 = 15 ∧ columnSum fourteenthDigit X 1 = 11 ∧
      columnSum fourteenthDigit X 2 = 9 ∧ columnSum fourteenthDigit X 3 = 13 ∧
      carry (columnSum fourteenthDigit X) 1 = 1 ∧ carry (columnSum fourteenthDigit X) 2 = 1 ∧
      carry (columnSum fourteenthDigit X) 3 = 1 ∧ carry (columnSum fourteenthDigit X) 4 = 1 ∧
      backCarry (columnSum fourteenthDigit X) X 1 = 1 ∧
      backCarry (columnSum fourteenthDigit X) X 2 = 1 ∧
      backCarry (columnSum fourteenthDigit X) X 3 = 1 ∧
      ((columnSum fourteenthDigit X 4 = 5 ∧ carry (columnSum fourteenthDigit X) 5 = 0 ∧
         backCarry (columnSum fourteenthDigit X) X 4 = 0) ∨
       (columnSum fourteenthDigit X 4 = 14 ∧ carry (columnSum fourteenthDigit X) 5 = 1 ∧
         backCarry (columnSum fourteenthDigit X) X 4 = 1)) ∧
      backCarry (columnSum fourteenthDigit X) X 5 ≤ 1) ∧ 8≤t-14 ∧ X=2*j-1 ∧
            columnSum fourteenthDigit X (j-1)%2=0 ∧
            backCarry (columnSum fourteenthDigit X) X (j-1)=carry (columnSum fourteenthDigit X) j ∧
            backCarry (columnSum fourteenthDigit X) X j=carry (columnSum fourteenthDigit X) (j-1))
        ∧ ∃ (fifteenthDigit : Nat→Nat) (S : Nat),
          Canonical (orbit 196 (t-15)) fifteenthDigit S ∧ 27≤S ∧
          Admissible S (columnSum fifteenthDigit S) ∧
          (t-15)+11≤4*S ∧ 2*S≤(t-15)+7 ∧
          (columnSum p L j=7 → L=2*j+3 → columnSum twelfthDigit Z 1=16 →
            (10 ≤ X ∧ 10 ≤ S ∧ carry (columnSum fifteenthDigit S) S = 0 ∧ S = X ∧
      (∀ k, k < X → nextColumns (columnSum fifteenthDigit S) S k = columnSum fourteenthDigit X k) ∧
      (columnSum fifteenthDigit S) 0 = 7 ∧ (columnSum fifteenthDigit S) 1 = 15 ∧ (columnSum fifteenthDigit S) 2 = 14 ∧ (columnSum fifteenthDigit S) 3 = 6 ∧
      carry (columnSum fifteenthDigit S) 1 = 0 ∧ carry (columnSum fifteenthDigit S) 2 = 1 ∧ carry (columnSum fifteenthDigit S) 3 = 1 ∧
      carry (columnSum fifteenthDigit S) 4 = 0 ∧ carry (columnSum fifteenthDigit S) 5 = 0 ∧
      backCarry (columnSum fifteenthDigit S) S 1 = 1 ∧ backCarry (columnSum fifteenthDigit S) S 2 = 1 ∧
      backCarry (columnSum fifteenthDigit S) S 3 = 0 ∧ backCarry (columnSum fifteenthDigit S) S 4 = 0 ∧
      ((columnSum fourteenthDigit X 4 = 5 ∧ (columnSum fifteenthDigit S) 4 = 2 ∧ backCarry (columnSum fifteenthDigit S) S 5 = 1) ∨
       (columnSum fourteenthDigit X 4 = 14 ∧ (columnSum fifteenthDigit S) 4 = 7 ∧ backCarry (columnSum fifteenthDigit S) S 5 = 0))) ∧ 7≤t-15 ∧ S=2*j-1 ∧
            columnSum fifteenthDigit S (j-1)%2=0 ∧
            backCarry (columnSum fifteenthDigit S) S (j-1)=carry (columnSum fifteenthDigit S) j ∧
            backCarry (columnSum fifteenthDigit S) S j=carry (columnSum fifteenthDigit S) (j-1))
        ∧ ∃ (sixteenthDigit : Nat→Nat) (R16 : Nat),
          Canonical (orbit 196 (t-16)) sixteenthDigit R16 ∧ 27≤R16 ∧
          Admissible R16 (columnSum sixteenthDigit R16) ∧
          (t-16)+11≤4*R16 ∧ 2*R16≤(t-16)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            columnSum twelfthDigit Z 1=16 →
            ((9 ≤ S ∧ 8 ≤ R16 ∧
      nextWidth (columnSum sixteenthDigit R16) R16 = S ∧
      (∀ k, k < S → nextColumns (columnSum sixteenthDigit R16) R16 k = columnSum fifteenthDigit S k) ∧
      backCarry (columnSum sixteenthDigit R16) R16 5 ≤ 1 ∧
      ((carry (columnSum sixteenthDigit R16) R16 = 0 ∧ R16 = S ∧
        ((columnSum sixteenthDigit R16) 0 = 3 ∧ (columnSum sixteenthDigit R16) 1 = 17 ∧ (columnSum sixteenthDigit R16) 2 = 16 ∧ (columnSum sixteenthDigit R16) 3 = 12 ∧
      carry (columnSum sixteenthDigit R16) 1 = 0 ∧ carry (columnSum sixteenthDigit R16) 2 = 1 ∧ carry (columnSum sixteenthDigit R16) 3 = 1 ∧
      carry (columnSum sixteenthDigit R16) 4 = 1 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧
      backCarry (columnSum sixteenthDigit R16) R16 1 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 2 = 1 ∧
      backCarry (columnSum sixteenthDigit R16) R16 3 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 4 = 1 ∧
      ((columnSum fifteenthDigit S 4 = 2 ∧ (columnSum sixteenthDigit R16) 4 = 10 ∧ backCarry (columnSum sixteenthDigit R16) R16 5 = 1) ∨
       (columnSum fifteenthDigit S 4 = 7 ∧ (columnSum sixteenthDigit R16) 4 = 13 ∧ backCarry (columnSum sixteenthDigit R16) R16 5 = 0)))) ∨
       (carry (columnSum sixteenthDigit R16) R16 = 1 ∧ S = R16 + 1 ∧
        ((columnSum sixteenthDigit R16) 0 = 16 ∧ carry (columnSum sixteenthDigit R16) 1 = 1 ∧
      (((columnSum sixteenthDigit R16) 1 = 8 ∧ carry (columnSum sixteenthDigit R16) 2 = 0 ∧ backCarry (columnSum sixteenthDigit R16) R16 1 = 0) ∨
       ((columnSum sixteenthDigit R16) 1 = 17 ∧ carry (columnSum sixteenthDigit R16) 2 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 1 = 1)) ∧
      (((((columnSum sixteenthDigit R16) 2 = 6 ∧ carry (columnSum sixteenthDigit R16) 3 = 0 ∧ backCarry (columnSum sixteenthDigit R16) R16 2 = 0) ∨
         ((columnSum sixteenthDigit R16) 2 = 15 ∧ carry (columnSum sixteenthDigit R16) 3 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 2 = 1)) ∧
        (columnSum sixteenthDigit R16) 3 = 0 ∧ carry (columnSum sixteenthDigit R16) 4 = 0 ∧ backCarry (columnSum sixteenthDigit R16) R16 3 = 0 ∧
        ((columnSum fifteenthDigit S 4 = 2 ∧
          (((columnSum sixteenthDigit R16) 4 = 2 ∧ carry (columnSum sixteenthDigit R16) 5 = 0 ∧ backCarry (columnSum sixteenthDigit R16) R16 4 = 0) ∨
           ((columnSum sixteenthDigit R16) 4 = 11 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 4 = 1))) ∨
        (columnSum fifteenthDigit S 4 = 7 ∧
          (((columnSum sixteenthDigit R16) 4 = 7 ∧ carry (columnSum sixteenthDigit R16) 5 = 0 ∧ backCarry (columnSum sixteenthDigit R16) R16 4 = 0) ∨
           ((columnSum sixteenthDigit R16) 4 = 16 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 4 = 1))))) ∨
       ((columnSum sixteenthDigit R16) 2 = 15 ∧ carry (columnSum sixteenthDigit R16) 3 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 2 = 1 ∧
        (columnSum sixteenthDigit R16) 3 = 9 ∧ carry (columnSum sixteenthDigit R16) 4 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 3 = 1 ∧
        backCarry (columnSum sixteenthDigit R16) R16 4 = 1 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧
        ((columnSum fifteenthDigit S 4 = 2 ∧ (columnSum sixteenthDigit R16) 4 = 11) ∨ (columnSum fifteenthDigit S 4 = 7 ∧ (columnSum sixteenthDigit R16) 4 = 16)))))))) ∧
    carry (columnSum sixteenthDigit R16) R16 = 1 ∧ S = R16 + 1 ∧
      columnSum sixteenthDigit R16 0 = 16 ∧ columnSum sixteenthDigit R16 1 = 17 ∧ columnSum sixteenthDigit R16 2 = 15 ∧
      carry (columnSum sixteenthDigit R16) 1 = 1 ∧ carry (columnSum sixteenthDigit R16) 2 = 1 ∧
      carry (columnSum sixteenthDigit R16) 3 = 1 ∧
      backCarry (columnSum sixteenthDigit R16) R16 1 = 1 ∧ backCarry (columnSum sixteenthDigit R16) R16 2 = 1 ∧
      (((columnSum sixteenthDigit R16 3 = 0 ∧ carry (columnSum sixteenthDigit R16) 4 = 0 ∧
          backCarry (columnSum sixteenthDigit R16) R16 3 = 0 ∧
          ((columnSum fifteenthDigit S 4 = 2 ∧
            ((columnSum sixteenthDigit R16 4 = 2 ∧ carry (columnSum sixteenthDigit R16) 5 = 0 ∧
               backCarry (columnSum sixteenthDigit R16) R16 4 = 0) ∨
             (columnSum sixteenthDigit R16 4 = 11 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧
               backCarry (columnSum sixteenthDigit R16) R16 4 = 1))) ∨
           (columnSum fifteenthDigit S 4 = 7 ∧
            ((columnSum sixteenthDigit R16 4 = 7 ∧ carry (columnSum sixteenthDigit R16) 5 = 0 ∧
               backCarry (columnSum sixteenthDigit R16) R16 4 = 0) ∨
             (columnSum sixteenthDigit R16 4 = 16 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧
               backCarry (columnSum sixteenthDigit R16) R16 4 = 1))))) ∨
        (columnSum sixteenthDigit R16 3 = 9 ∧ carry (columnSum sixteenthDigit R16) 4 = 1 ∧
          backCarry (columnSum sixteenthDigit R16) R16 3 = 1 ∧
          backCarry (columnSum sixteenthDigit R16) R16 4 = 1 ∧ carry (columnSum sixteenthDigit R16) 5 = 1 ∧
          ((columnSum fifteenthDigit S 4 = 2 ∧ columnSum sixteenthDigit R16 4 = 11) ∨
           (columnSum fifteenthDigit S 4 = 7 ∧ columnSum sixteenthDigit R16 4 = 16))))) ∧
      backCarry (columnSum sixteenthDigit R16) R16 5 ≤ 1) ∧ 6≤t-16 ∧ 15≤j ∧ 28≤R16 ∧ R16=2*j-2 ∧
            columnSum sixteenthDigit R16 (j-2)=columnSum sixteenthDigit R16 (j-1) ∧
            backCarry (columnSum sixteenthDigit R16) R16 (j-1)=carry (columnSum sixteenthDigit R16) (j-1) ∧
            backCarry (columnSum sixteenthDigit R16) R16 (j-2)=carry (columnSum sixteenthDigit R16) j ∧
            backCarry (columnSum sixteenthDigit R16) R16 j=carry (columnSum sixteenthDigit R16) (j-2))
        ∧ ∃ (seventeenthDigit : Nat→Nat) (R17 : Nat),
          Canonical (orbit 196 (t-17)) seventeenthDigit R17 ∧ 26≤R17 ∧
          Admissible R17 (columnSum seventeenthDigit R17) ∧
          (t-17)+11≤4*R17 ∧ 2*R17≤(t-17)+7 ∧
          (columnSum p L j=7 → L=2*j+3 →
            columnSum twelfthDigit Z 1=16 →
            (5 ≤ R17 ∧ carry (columnSum seventeenthDigit R17) R17 = 0 ∧ R17 = R16 ∧
      nextWidth (columnSum seventeenthDigit R17) R17 = R16 ∧
      (∀ a, a < R16 → nextColumns (columnSum seventeenthDigit R17) R17 a = columnSum sixteenthDigit R16 a) ∧
      (columnSum seventeenthDigit R17) 0 = 8 ∧ (columnSum seventeenthDigit R17) 1 = 8 ∧ (columnSum seventeenthDigit R17) 2 = 17 ∧
      carry (columnSum seventeenthDigit R17) 1 = 0 ∧ carry (columnSum seventeenthDigit R17) 2 = 0 ∧ carry (columnSum seventeenthDigit R17) 3 = 1 ∧ carry (columnSum seventeenthDigit R17) 4 = 1 ∧
      backCarry (columnSum seventeenthDigit R17) R17 1 = 0 ∧ backCarry (columnSum seventeenthDigit R17) R17 2 = 1 ∧ backCarry (columnSum seventeenthDigit R17) R17 3 = 1 ∧
      ((columnSum sixteenthDigit R16 3 = 0 ∧ (columnSum seventeenthDigit R17) 3 = 9 ∧ backCarry (columnSum seventeenthDigit R17) R17 4 = 1 ∧
         carry (columnSum seventeenthDigit R17) 5 = 1 ∧
         ((columnSum sixteenthDigit R16 4 = 2 ∧ (columnSum seventeenthDigit R17) 4 = 10 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 1) ∨
          (columnSum sixteenthDigit R16 4 = 11 ∧ (columnSum seventeenthDigit R17) 4 = 15 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 0) ∨
          (columnSum sixteenthDigit R16 4 = 7 ∧ (columnSum seventeenthDigit R17) 4 = 13 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 0) ∨
          (columnSum sixteenthDigit R16 4 = 16 ∧ (columnSum seventeenthDigit R17) 4 = 17 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 1))) ∨
       (columnSum sixteenthDigit R16 3 = 9 ∧ (columnSum seventeenthDigit R17) 3 = 14 ∧ backCarry (columnSum seventeenthDigit R17) R17 4 = 0 ∧
         carry (columnSum seventeenthDigit R17) 5 = 0 ∧
         ((columnSum sixteenthDigit R16 4 = 11 ∧ (columnSum seventeenthDigit R17) 4 = 5 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 0) ∨
          (columnSum sixteenthDigit R16 4 = 16 ∧ (columnSum seventeenthDigit R17) 4 = 7 ∧ backCarry (columnSum seventeenthDigit R17) R17 5 = 1))))) ∧ 5≤t-17 ∧ 15≤j ∧ 28≤R17 ∧ R17=2*j-2 ∧
            columnSum seventeenthDigit R17 (j-2)=columnSum seventeenthDigit R17 (j-1) ∧
            backCarry (columnSum seventeenthDigit R17) R17 (j-1)=carry (columnSum seventeenthDigit R17) (j-1) ∧
            backCarry (columnSum seventeenthDigit R17) R17 (j-2)=carry (columnSum seventeenthDigit R17) j ∧
            backCarry (columnSum seventeenthDigit R17) R17 j=carry (columnSum seventeenthDigit R17) (j-2)) := by
  exact (Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSixteenthSeventeenthAncestors.global_not_nine_three_nongrowing_zero_ten_sixteenth_seventeenth_ancestors
    t ell W d e g hCommon hK3).2
    p L hHistory hEleven hcU hcT hcR hZero hGTen

#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSixteenthSeventeenthAncestors.global_not_nine_three_nongrowing_zero_ten_sixteenth_seventeenth_ancestors
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSixteenthSeventeenthAncestors.ImportedFullAudit
