import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourFollowingProfile
import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEightMidpointExclusion

/-! SOURCE_ONLY_UNCOMPILED.
Preserve the whole original8 four-following result and all properties of its
SAME a/N/j witness. The independently returned eight witness has the same
least non-nine index by a proved uniqueness lemma; no equality of A functions
or existential witnesses is assumed. Transport its width bound only.
The remaining minimal-width branch is U_j=7, whose local normal form is
handled separately. This theorem does not exclude that branch. -/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenComplementaryWidth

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem least_departure_unique (u : Nat → Nat) (j k : Nat)
    (hj : 4≤j) (hk : 4≤k) (hnj : u j≠9) (hnk : u k≠9)
    (hpj : ∀ i, 4≤i → i<j → u i=9)
    (hpk : ∀ i, 4≤i → i<k → u i=9) : j=k := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun hlt => hnk (hpj k hk hlt))
  · exact Nat.le_of_not_gt (fun hlt => hnj (hpk j hj hlt))

private theorem strict_width_not_midpoint (L j : Nat)
    (hstrict : 2*j+4≤L) : L≠2*j+3 := by
  omega

theorem global_not_nine_three_nongrowing_zero_ten_complementary_width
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
        (L=2*j+3 → columnSum p L j=7) := by
  have hFourParent := global_not_nine_three_nongrowing_zero_ten_four_following_profile
    t ell W d e g hCommon hK3
  have hEightParent := global_not_nine_three_nongrowing_zero_ten_eight_midpoint_exclusion
    t ell W d e g hCommon hK3
  refine ⟨hFourParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hGTen
  obtain ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,hHalf,
    hNextRoom,hMirrorOrder,hAMirror,hABIndex,hALowNext,hABNext,
    hIncoming,hNextLower,hNextUpper,hNoSix,hRemaining,hFollowing⟩ :=
    hFourParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen
  obtain ⟨a8,N8,_eight_ha,_eight_hWidthA,_eight_hGrowA,_eight_hActualMap,_eight_hATwo,_eight_hAThree,
    _eight_hALowThree,_eight_hALowFour,_eight_hABTwo,_eight_hABThree,_eight_hABFour,k,hk4,_eight_hjL,
    hkNot,hkPrefix,_eight_hAPrev,_eight_hALow,_eight_hABPrev,_eight_hAB,_eight_hAValue,_eight_hANextLow,
    _eight_hUL,_eight_hUB,_eight_hTL,_eight_hTB,_eight_hRL,_eight_hRB,_eight_hGPrev,_eight_hGL,
    _eight_hEL,_eight_hUSet,_eight_hRows,_eight_hRBit,_eight_hUNextLow,_eight_hTLowFormula,_eight_hRLowFormula,_eight_hGE,
    _eight_hGNot3,_eight_hGNot8,_eight_hGNot12,_eight_hGuard,_eight_hENot3,_eight_hENot8,_eight_hENot13,_eight_hENot18,
    _eight_hHalf,_eight_hNextRoom,_eight_hMirrorOrder,_eight_hAMirror,_eight_hABIndex,_eight_hALowNext,_eight_hABNext,_eight_hIncoming,
    _eight_hNextLower,_eight_hNextUpper,_eight_hNoSix,_eight_hRemaining,hEightBoundK⟩ :=
    hEightParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen
  have hSame : j=k :=
    least_departure_unique (columnSum p L) j k hj4 hk4 hNot hkNot
      (fun i hi hij => (hPrefix i hi hij).1)
      (fun i hi hik => (hkPrefix i hi hik).1)
  have hEightBound : columnSum p L j=8 → 2*j+4≤L := by
    simpa only [← hSame] using hEightBoundK
  have hCombined : (columnSum p L j=4 ∨ columnSum p L j=8) → 2*j+4≤L := by
    intro hCases
    rcases hCases with hFour | hEight
    · exact (hFollowing hFour).1
    · exact hEightBound hEight
  have hMidpointSeven : L=2*j+3 → columnSum p L j=7 := by
    intro hMid
    rcases hRemaining with hFour | hSeven | hEight
    · exact False.elim (strict_width_not_midpoint L j ((hFollowing hFour).1) hMid)
    · exact hSeven
    · exact False.elim (strict_width_not_midpoint L j (hEightBound hEight) hMid)
  exact ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,hHalf,
    hNextRoom,hMirrorOrder,hAMirror,hABIndex,hALowNext,hABNext,
    hIncoming,hNextLower,hNextUpper,hNoSix,hRemaining,hFollowing,hEightBound,hCombined,hMidpointSeven⟩

#print axioms global_not_nine_three_nongrowing_zero_ten_complementary_width
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenComplementaryWidth
