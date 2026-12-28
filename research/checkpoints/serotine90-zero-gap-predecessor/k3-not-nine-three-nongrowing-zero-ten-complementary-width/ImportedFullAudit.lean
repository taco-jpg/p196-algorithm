import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenComplementaryWidth

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFirstDeparture
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenDepartureHalfWidth
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourFollowingProfile
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEightMidpointExclusion

open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenComplementaryWidth
set_option autoImplicit false
set_option Elab.async false

/-! Full8 and full17 exact imported applications. SOURCE_ONLY_UNCOMPILED. -/
example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (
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
        (columnSum p L j=4 →
          2*j+4≤L ∧
          (columnSum p L (j+1)=4 ∨ columnSum p L (j+1)=7 ∨
            columnSum p L (j+1)=8 ∨ columnSum p L (j+1)=9) ∧
          ZeroTenFourFollowingRows
            (columnSum p L (j+1)) (T (columnSum p L) L (j+1))
            (R (columnSum p L) L (j+1)) (columnSum g W (j+1))
            (backCarry (columnSum p L) L (j+2))
            (backCarry (T (columnSum p L) L) L (j+2))
            (backCarry (R (columnSum p L) L) L (j+2)) ∧
          backCarry (columnSum p L) L (j+2)≤1 ∧
          backCarry (T (columnSum p L) L) L (j+2)≤1 ∧
          backCarry (R (columnSum p L) L) L (j+2)≤1 ∧
          carry (columnSum p L) (j+1)=0 ∧
          carry (T (columnSum p L) L) (j+1)=0 ∧
          carry (R (columnSum p L) L) (j+1)=0 ∧
          backCarry (columnSum p L) L (j+1)=0 ∧
          backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=1 ∧
          carry (columnSum p L) (j+2)=0 ∧
          carry (T (columnSum p L) L) (j+2)=T (columnSum p L) L (j+1)/10 ∧
          carry (R (columnSum p L) L) (j+2)=R (columnSum p L) L (j+1)/10 ∧
          carry (columnSum g W) (j+1)=1 ∧
          backCarry (columnSum g W) W j=backCarry (columnSum g W) W (j+1) ∧
          (columnSum e ell j=0 ∨ columnSum e ell j=9) ∧
          carry (columnSum e ell) (j+1)=0 ∧
          ZeroTenGrowingExit (columnSum g W (j+1)) (columnSum e ell (j+1))
            (carry (columnSum g W) (j+2)) (backCarry (columnSum g W) W (j+1)) ∧
          columnSum g W (j+1)≠3 ∧ columnSum g W (j+1)≠8 ∧
          columnSum g W (j+1)≠12 ∧
          DoubleLowGuard (columnSum e ell (j+1))
            (backCarry (columnSum e ell) ell (j+2))
            (carry (nextColumns (columnSum e ell) ell) (j+1)+
              backCarry (nextColumns (columnSum e ell) ell) ell (j+2)) ∧
          columnSum e ell (j+1)≠3 ∧ columnSum e ell (j+1)≠8 ∧
          columnSum e ell (j+1)≠13 ∧ columnSum e ell (j+1)≠18 ∧
          (columnSum p L (j+1)=4 →
            columnSum a N (j+1)=9 ∧ output (columnSum a N) (j+1)=0 ∧
            carry (columnSum a N) (j+2)=1 ∧
            backCarry (columnSum a N) N (j+1)=0 ∧
            backCarry (columnSum a N) N (j+2)=0 ∧
            T (columnSum p L) L (j+1)=9 ∧ R (columnSum p L) L (j+1)=9 ∧
            columnSum g W (j+1)=9 ∧
            carry (T (columnSum p L) L) (j+2)=0 ∧
            carry (R (columnSum p L) L) (j+2)=0 ∧
            backCarry (columnSum p L) L (j+2)=1 ∧
            backCarry (T (columnSum p L) L) L (j+2)=1 ∧
            backCarry (R (columnSum p L) L) L (j+2)=1 ∧
            columnSum e ell (j+1)=columnSum e ell j) ∧
          (columnSum p L (j+1)=7 →
            columnSum a N (j+1)=2+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1)) ∧
          (columnSum p L (j+1)=8 →
            columnSum a N (j+1)=3+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1)) ∧
          (columnSum p L (j+1)=9 →
            columnSum a N (j+1)=4+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1)))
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
        (columnSum p L j=4 →
          2*j+4≤L ∧
          (columnSum p L (j+1)=4 ∨ columnSum p L (j+1)=7 ∨
            columnSum p L (j+1)=8 ∨ columnSum p L (j+1)=9) ∧
          ZeroTenFourFollowingRows
            (columnSum p L (j+1)) (T (columnSum p L) L (j+1))
            (R (columnSum p L) L (j+1)) (columnSum g W (j+1))
            (backCarry (columnSum p L) L (j+2))
            (backCarry (T (columnSum p L) L) L (j+2))
            (backCarry (R (columnSum p L) L) L (j+2)) ∧
          backCarry (columnSum p L) L (j+2)≤1 ∧
          backCarry (T (columnSum p L) L) L (j+2)≤1 ∧
          backCarry (R (columnSum p L) L) L (j+2)≤1 ∧
          carry (columnSum p L) (j+1)=0 ∧
          carry (T (columnSum p L) L) (j+1)=0 ∧
          carry (R (columnSum p L) L) (j+1)=0 ∧
          backCarry (columnSum p L) L (j+1)=0 ∧
          backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=1 ∧
          carry (columnSum p L) (j+2)=0 ∧
          carry (T (columnSum p L) L) (j+2)=T (columnSum p L) L (j+1)/10 ∧
          carry (R (columnSum p L) L) (j+2)=R (columnSum p L) L (j+1)/10 ∧
          carry (columnSum g W) (j+1)=1 ∧
          backCarry (columnSum g W) W j=backCarry (columnSum g W) W (j+1) ∧
          (columnSum e ell j=0 ∨ columnSum e ell j=9) ∧
          carry (columnSum e ell) (j+1)=0 ∧
          ZeroTenGrowingExit (columnSum g W (j+1)) (columnSum e ell (j+1))
            (carry (columnSum g W) (j+2)) (backCarry (columnSum g W) W (j+1)) ∧
          columnSum g W (j+1)≠3 ∧ columnSum g W (j+1)≠8 ∧
          columnSum g W (j+1)≠12 ∧
          DoubleLowGuard (columnSum e ell (j+1))
            (backCarry (columnSum e ell) ell (j+2))
            (carry (nextColumns (columnSum e ell) ell) (j+1)+
              backCarry (nextColumns (columnSum e ell) ell) ell (j+2)) ∧
          columnSum e ell (j+1)≠3 ∧ columnSum e ell (j+1)≠8 ∧
          columnSum e ell (j+1)≠13 ∧ columnSum e ell (j+1)≠18 ∧
          (columnSum p L (j+1)=4 →
            columnSum a N (j+1)=9 ∧ output (columnSum a N) (j+1)=0 ∧
            carry (columnSum a N) (j+2)=1 ∧
            backCarry (columnSum a N) N (j+1)=0 ∧
            backCarry (columnSum a N) N (j+2)=0 ∧
            T (columnSum p L) L (j+1)=9 ∧ R (columnSum p L) L (j+1)=9 ∧
            columnSum g W (j+1)=9 ∧
            carry (T (columnSum p L) L) (j+2)=0 ∧
            carry (R (columnSum p L) L) (j+2)=0 ∧
            backCarry (columnSum p L) L (j+2)=1 ∧
            backCarry (T (columnSum p L) L) L (j+2)=1 ∧
            backCarry (R (columnSum p L) L) L (j+2)=1 ∧
            columnSum e ell (j+1)=columnSum e ell j) ∧
          (columnSum p L (j+1)=7 →
            columnSum a N (j+1)=2+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1)) ∧
          (columnSum p L (j+1)=8 →
            columnSum a N (j+1)=3+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1)) ∧
          (columnSum p L (j+1)=9 →
            columnSum a N (j+1)=4+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1))) ∧
        (columnSum p L j=8 → 2*j+4≤L) ∧
        ((columnSum p L j=4 ∨ columnSum p L j=8) → 2*j+4≤L) ∧
        (L=2*j+3 → columnSum p L j=7) :=
  global_not_nine_three_nongrowing_zero_ten_complementary_width t ell W d e g hCommon hK3

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)
    (p : Nat→Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)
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
        (columnSum p L j=4 →
          2*j+4≤L ∧
          (columnSum p L (j+1)=4 ∨ columnSum p L (j+1)=7 ∨
            columnSum p L (j+1)=8 ∨ columnSum p L (j+1)=9) ∧
          ZeroTenFourFollowingRows
            (columnSum p L (j+1)) (T (columnSum p L) L (j+1))
            (R (columnSum p L) L (j+1)) (columnSum g W (j+1))
            (backCarry (columnSum p L) L (j+2))
            (backCarry (T (columnSum p L) L) L (j+2))
            (backCarry (R (columnSum p L) L) L (j+2)) ∧
          backCarry (columnSum p L) L (j+2)≤1 ∧
          backCarry (T (columnSum p L) L) L (j+2)≤1 ∧
          backCarry (R (columnSum p L) L) L (j+2)≤1 ∧
          carry (columnSum p L) (j+1)=0 ∧
          carry (T (columnSum p L) L) (j+1)=0 ∧
          carry (R (columnSum p L) L) (j+1)=0 ∧
          backCarry (columnSum p L) L (j+1)=0 ∧
          backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=1 ∧
          carry (columnSum p L) (j+2)=0 ∧
          carry (T (columnSum p L) L) (j+2)=T (columnSum p L) L (j+1)/10 ∧
          carry (R (columnSum p L) L) (j+2)=R (columnSum p L) L (j+1)/10 ∧
          carry (columnSum g W) (j+1)=1 ∧
          backCarry (columnSum g W) W j=backCarry (columnSum g W) W (j+1) ∧
          (columnSum e ell j=0 ∨ columnSum e ell j=9) ∧
          carry (columnSum e ell) (j+1)=0 ∧
          ZeroTenGrowingExit (columnSum g W (j+1)) (columnSum e ell (j+1))
            (carry (columnSum g W) (j+2)) (backCarry (columnSum g W) W (j+1)) ∧
          columnSum g W (j+1)≠3 ∧ columnSum g W (j+1)≠8 ∧
          columnSum g W (j+1)≠12 ∧
          DoubleLowGuard (columnSum e ell (j+1))
            (backCarry (columnSum e ell) ell (j+2))
            (carry (nextColumns (columnSum e ell) ell) (j+1)+
              backCarry (nextColumns (columnSum e ell) ell) ell (j+2)) ∧
          columnSum e ell (j+1)≠3 ∧ columnSum e ell (j+1)≠8 ∧
          columnSum e ell (j+1)≠13 ∧ columnSum e ell (j+1)≠18 ∧
          (columnSum p L (j+1)=4 →
            columnSum a N (j+1)=9 ∧ output (columnSum a N) (j+1)=0 ∧
            carry (columnSum a N) (j+2)=1 ∧
            backCarry (columnSum a N) N (j+1)=0 ∧
            backCarry (columnSum a N) N (j+2)=0 ∧
            T (columnSum p L) L (j+1)=9 ∧ R (columnSum p L) L (j+1)=9 ∧
            columnSum g W (j+1)=9 ∧
            carry (T (columnSum p L) L) (j+2)=0 ∧
            carry (R (columnSum p L) L) (j+2)=0 ∧
            backCarry (columnSum p L) L (j+2)=1 ∧
            backCarry (T (columnSum p L) L) L (j+2)=1 ∧
            backCarry (R (columnSum p L) L) L (j+2)=1 ∧
            columnSum e ell (j+1)=columnSum e ell j) ∧
          (columnSum p L (j+1)=7 →
            columnSum a N (j+1)=2+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1)) ∧
          (columnSum p L (j+1)=8 →
            columnSum a N (j+1)=3+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1)) ∧
          (columnSum p L (j+1)=9 →
            columnSum a N (j+1)=4+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1))) ∧
        (columnSum p L j=8 → 2*j+4≤L) ∧
        ((columnSum p L j=4 ∨ columnSum p L j=8) → 2*j+4≤L) ∧
        (L=2*j+3 → columnSum p L j=7) :=
  (global_not_nine_three_nongrowing_zero_ten_complementary_width t ell W d e g hCommon hK3).2
    p L hHistory hEleven hcU hcT hcR hZero hGTen

#print axioms global_not_nine_three_nongrowing_zero_ten_complementary_width
