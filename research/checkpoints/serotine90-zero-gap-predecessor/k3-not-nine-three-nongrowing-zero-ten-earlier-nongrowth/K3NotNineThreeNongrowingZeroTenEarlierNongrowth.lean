import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSevenMidpointFringe
import P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth
import P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
The whole fringe parent and the SAME actual a,N,j are retained.
An actual predecessor at t-8 is joined to that same A by canonical
representation uniqueness. Its required child prefix forces nongrowth,
so its width equals N. On the seven/minimal-width branch the actual
even-center inverse gives the two correlated 8/18 profiles and j>=14.
No arbitrary realization, new caller premise, or orbit exclusion is used.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierNongrowth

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

private theorem earlier_numeric_room (t K : Nat)
    (ht : 110≤t) (hl : (t-8)+11≤4*K) : 29≤K := by
  omega

private theorem earlier_clock_eight (t : Nat) (ht : 110≤t) :
    t-8+1=t-7 := by
  omega

private theorem earlier_output_indices (N : Nat) (hN : 4≤N) :
    0<N ∧ 1<N ∧ 2<N := by
  omega

private theorem earlier_midpoint_room (K j : Nat)
    (hK : 29≤K) (hw : K=2*j+2) : 14≤j := by
  omega

theorem global_not_nine_three_nongrowing_zero_ten_earlier_nongrowth
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ((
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
                carry (columnSum b K) (j+2)=1))) := by
  have hParent := Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSevenMidpointFringe.global_not_nine_three_nongrowing_zero_ten_seven_midpoint_fringe
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hGTen
  obtain ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,j,hj4,hjL,
    hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,
    hEL,hUSet,hRows,hRBit,hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,
    hHalf,hNextN,hMirrorOrder,hMirror,hABNextIndex,hALowNext,hABNextRec,hIncoming,
    hLower,hUpper,hNoSix,hRemaining,hSevenMid,hN4,hUZero,hUOne,
    hAZero,hALowOne,hMirrorZero,hMirrorTwo,hMirrorThree,hBackLast,hLowLastTwo,hLowLastThree,
    hLowLastFour,hBackLastThree,hBackLastFour,hFringePhases⟩ :=
    hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen
  refine ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,j,hj4,hjL,
    hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,
    hEL,hUSet,hRows,hRBit,hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,
    hHalf,hNextN,hMirrorOrder,hMirror,hABNextIndex,hALowNext,hABNextRec,hIncoming,
    hLower,hUpper,hNoSix,hRemaining,hSevenMid,hN4,hUZero,hUOne,
    hAZero,hALowOne,hMirrorZero,hMirrorTwo,hMirrorThree,hBackLast,hLowLastTwo,hLowLastThree,
    hLowLastFour,hBackLastThree,hBackLastFour,hFringePhases,?_⟩
  obtain ⟨b,K,hb,hKLower,hKUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-8)
  have hK29 : 29≤K := earlier_numeric_room t K hCommon.1 hKLower
  let B : Nat→Nat := columnSum b K
  have hB : Admissible K B :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-8)) b K hb
  obtain ⟨bNext,hbNext,hBNext⟩ :=
    FoldedDecimal.representation_next
      (orbit 196 (t-8)) b B K hb (fun _ _ => rfl)
  have hClock8 : step (orbit 196 (t-8))=orbit 196 (t-7) := by
    change orbit 196 (t-8+1)=orbit 196 (t-7)
    rw [earlier_clock_eight t hCommon.1]
  rw [hClock8] at hbNext
  obtain ⟨hNextWidth,hSameColumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t-7)) bNext a (nextWidth B K) N hbNext ha
  have hBToA : ∀ i, i<N → nextColumns B K i=columnSum a N i := by
    intro i hi
    have hiNext : i<nextWidth B K := by
      rw [hNextWidth]
      exact hi
    exact (hBNext i hiNext).symm.trans (hSameColumns i hiNext)
  obtain ⟨h0N,h1N,h2N⟩ := earlier_output_indices N hN4
  have hOut0 : nextColumns B K 0=10 := (hBToA 0 h0N).trans hAZero
  have hOut1 : nextColumns B K 1=6 ∨ nextColumns B K 1=15 := by
    rcases hFringePhases with hSix | hFifteen
    · exact Or.inl ((hBToA 1 h1N).trans hSix.1)
    · exact Or.inr ((hBToA 1 h1N).trans hFifteen.1)
  have hOut2 : nextColumns B K 2=4 := (hBToA 2 h2N).trans hATwo
  have hK3 : 3≤K := Nat.le_trans (by decide : 3≤29) hK29
  have hZeroB : carry B K=0 :=
    child_ten_six_or_fifteen_four_nongrowth B K hB hK3 hOut0 hOut1 hOut2
  have hKN : K=N := by
    simpa only [nextWidth,hZeroB,if_true] using hNextWidth
  refine ⟨b,K,hb,hK29,hB,hNextWidth,hKN,hZeroB,hBToA,hKLower,hKUpper,?_⟩
  intro hSeven hMinimal
  have hMid := hSevenMid hSeven hMinimal
  have hKWidth : K=2*j+2 := hKN.trans hMid.1
  have hj14 : 14≤j := earlier_midpoint_room K j hK29 hKWidth
  have hjN : j<N := Nat.lt_trans (Nat.lt_succ_self j) hNextN
  have hTarget : nextColumns B K j=17 := (hBToA j hjN).trans hMid.2.1
  exact ⟨hj14,hKWidth,
    nongrowing_even_middle_seventeen B K j hB hKWidth hZeroB hTarget⟩

#print axioms global_not_nine_three_nongrowing_zero_ten_earlier_nongrowth
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierNongrowth
