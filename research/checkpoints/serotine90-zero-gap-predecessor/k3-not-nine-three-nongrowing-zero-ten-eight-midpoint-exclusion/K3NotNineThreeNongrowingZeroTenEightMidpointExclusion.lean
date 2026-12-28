import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile

/-! SOURCE_ONLY_UNCOMPILED. Whole original8 parent and SAME a,N,j are retained.
The remaining departure8 cannot occur at L=2j+3: actual central columns force
E_j6,E_(j+1)=E_(j+2)=7,V_j12,V_(j+1)14. The original DoubleLowGuard7
then has first inlet0 and second inlet2. No new guard or width is assumed. -/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEightMidpointExclusion

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFirstDeparture
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem exit_growing_balance (q : Nat→Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0<i) (hi : i<L)
    (hg : carry q L=1) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1)) =
    q i+q (i-1)+carry q i+backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have hind : L-i+1=L-(i-1) := by omega
  rw [hind] at he
  exact he

private theorem eight_center_room (L j : Nat) (h : L=2*j+3) : j+1<L := by omega

private theorem eight_a_mirror (L j : Nat) (h : L=2*j+3) : L-3-j=j := by omega

private theorem eight_a_back (N L j : Nat) (hw : N+1=L) (h : L=2*j+3) :
    N-(j+1)=j+1 := by omega

private theorem eight_center_index (L j : Nat) (h : L=2*j+3) :
    L-1-(j+1)=j+1 := by omega

private theorem eight_center_back (q : Nat→Nat) (L j : Nat)
    (h : L=2*j+3) : backCarry q L (j+1)=carry q (j+2) := by
  unfold backCarry
  congr 1
  omega

private theorem eight_center_emission (q : Nat→Nat) (L j : Nat)
    (hq : Admissible L q) (h : L=2*j+3) (hz : carry q L=0) :
    nextColumns q L (j+1)=
      (q (j+1)+carry q (j+1))%10+(q (j+1)+carry q (j+1))%10 := by
  have he := folded_emission_no_overflow q L (j+1)
    (eight_center_room L j h) hq.2.2.2.1 hz
  rw [eight_center_index L j h] at he
  exact he

private theorem eight_row_formulas (y z w h k n : Nat)
    (hs : ZeroTenDepartureRows 8 y z w h k n) :
    y=17+h ∧ z=14+2*h+k ∧ w=8+4*h+2*k+n := by
  unfold ZeroTenDepartureRows at hs
  rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
  all_goals omega

private theorem eight_exit_fifteen (e c b : Nat)
    (hs : ZeroTenGrowingExit 15 e c b) : e=6 ∧ c=1 ∧ b=1 := by
  unfold ZeroTenGrowingExit at hs
  omega

private theorem eight_e_seven (e : Nat) (he : e+20=27) : e=7 := by omega

private theorem eight_e_width (L ell j : Nat)
    (hw : L+1=ell) (h : L=2*j+3) : ell=2*j+4 := by omega

private theorem eight_e_rooms (ell j : Nat) (h : ell=2*j+4) :
    j<ell ∧ j+1<ell ∧ j+2<ell := by omega

private theorem eight_e_center_mirror (ell j : Nat) (h : ell=2*j+4) :
    ell-1-(j+1)=j+2 := by omega

private theorem eight_e_previous_mirror (ell j : Nat) (h : ell=2*j+4) :
    ell-1-j=j+3 := by omega

private theorem eight_e_clock (t : Nat) (ht : 110≤t) : t-3+1≤t := by omega

private theorem eight_twelve_carry (c : Nat) (hc : c≤1) : (12+c)/10=1 := by omega

private theorem eight_guard_conflict (h : DoubleLowGuard 7 0 2) : False := by
  unfold DoubleLowGuard at h
  omega

private theorem eight_strict (L j : Nat) (hw : 2*j+3≤L) (hn : L≠2*j+3) :
    2*j+4≤L := by omega

theorem global_not_nine_three_nongrowing_zero_ten_eight_midpoint_exclusion
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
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
        (columnSum p L j=8 → 2*j+4≤L) := by

  have hParent := global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hGTen
  obtain ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,hHalf,
    hNextN,hMirrorOrder,hMirror,hABNextIndex,hALowNext,hABNextRec,
    hIncoming,hLower,hUpper,hNoSix,hRemaining⟩ :=
    hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen
  let u := columnSum p L
  let A := columnSum a N
  rcases hHistory with ⟨hp,hL,hWidth,hMap,_hFive,_hFour,_hOuter,_hFuture⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp
  have hCT : carry (nextColumns u L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
  have hWidthZero : (iterPairs u L 3).1=L := by
    simp only [iterPairs,nextWidth,hcU,hCT,hCR,if_true]
  have hWL : W=L := hWidth.symm.trans hWidthZero
  have hQMap : ∀ i, i<L → Q u L i=columnSum g W i := by
    intro i hi
    have hm := hMap i (by simpa only [hWL] using hi)
    simpa only [iterPairs,nextWidth,hcU,hCT,hCR,if_true,Q,R,T] using hm
  clear hWidth
  subst W
  have hT : Admissible L (T u L) := by
    simpa only [T,nextWidth,hcU,if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R,nextWidth,hcT,if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hNoMidEight : u j=8 → L≠2*j+3 := by
    intro hEight hMid
    let G := columnSum g L
    let E := columnSum e ell
    let V := nextColumns E ell
    have hNextL := eight_center_room L j hMid
    have hANext : A (j+1)=18 := by
      have hs := hMirror
      rw [eight_a_mirror L j hMid] at hs
      exact hs.trans (by simpa only [hEight] using hAValue)
    have hABNext : backCarry A N (j+1)=1 := by
      change carry A (N-(j+1))=1
      rw [eight_a_back N L j hWidthA hMid]
      exact hANextLow
    have hAOutput : output A (j+1)=9 := by
      change (A (j+1)+carry A (j+1))%10=9
      rw [hANext,hANextLow] <;> rfl
    have hUNext : u (j+1)=18 := by
      simpa only [hEight,hAOutput,hABNext] using hIncoming
    have hUOut : carry u (j+2)=1 := by
      change (u (j+1)+carry u (j+1))/10=1
      rw [hUNext,hUNextLow] <;> rfl
    have hBU : backCarry u L (j+1)=1 :=
      (eight_center_back u L j hMid).trans hUOut
    have hEightRows := hRows
    change ZeroTenDepartureRows (u j) (T u L j) (R u L j) (G j)
      (backCarry u L (j+1)) (backCarry (T u L) L (j+1))
      (backCarry (R u L) L (j+1)) at hEightRows
    rw [hEight] at hEightRows
    have hPorts := eight_row_formulas (T u L j) (R u L j) (G j)
      (backCarry u L (j+1)) (backCarry (T u L) L (j+1))
      (backCarry (R u L) L (j+1)) hEightRows
    have hTCurrent : T u L j=18 := by simpa only [hBU] using hPorts.1
    have hTLow : carry (T u L) (j+1)=1 := by
      simpa only [hTCurrent] using hTLowFormula
    have hTNext : T u L (j+1)=16 := by
      have he := eight_center_emission u L j hu hMid hcU
      simpa only [hUNext,hUNextLow] using he
    have hTOut : carry (T u L) (j+2)=1 := by
      change (T u L (j+1)+carry (T u L) (j+1))/10=1
      rw [hTNext,hTLow] <;> rfl
    have hBT : backCarry (T u L) L (j+1)=1 :=
      (eight_center_back (T u L) L j hMid).trans hTOut
    have hRCurrent : R u L j=17 := by
      simpa only [hBU,hBT] using hPorts.2.1
    have hRLow : carry (R u L) (j+1)=1 := by
      simpa only [hRCurrent] using hRLowFormula
    have hRNext : R u L (j+1)=14 := by
      have he := eight_center_emission (T u L) L j hT hMid hcT
      simpa only [hTNext,hTLow] using he
    have hROut : carry (R u L) (j+2)=1 := by
      change (R u L (j+1)+carry (R u L) (j+1))/10=1
      rw [hRNext,hRLow] <;> rfl
    have hBR : backCarry (R u L) L (j+1)=1 :=
      (eight_center_back (R u L) L j hMid).trans hROut
    have hGCurrent : G j=15 := by
      simpa only [hBU,hBT,hBR] using hPorts.2.2
    have hGNext : G (j+1)=10 := by
      have he := eight_center_emission (R u L) L j hR hMid hcR
      change Q u L (j+1)=
        (R u L (j+1)+carry (R u L) (j+1))%10+
        (R u L (j+1)+carry (R u L) (j+1))%10 at he
      rw [hQMap (j+1) hNextL,hRNext,hRLow] at he
      exact he
    have hGrowing := hGE
    change ZeroTenGrowingExit (G j) (E j)
      (carry G (j+1)) (backCarry G L j) at hGrowing
    rw [hGCurrent] at hGrowing
    obtain ⟨hEj,hGLNext,hGBCurrent⟩ := eight_exit_fifteen
      (E j) (carry G (j+1)) (backCarry G L j) hGrowing
    have hGLOut : carry G (j+2)=1 := by
      change (G (j+1)+carry G (j+1))/10=1
      rw [hGNext,hGLNext] <;> rfl
    have hGBNext : backCarry G L (j+1)=1 :=
      (eight_center_back G L j hMid).trans hGLOut
    rcases hK3 with ⟨_hFinal,_hLow,hg,hgrow,hLater,hfull,_hNotNine⟩
    have hG : Admissible L G :=
      NormalizationBridge.canonical_admissible (orbit 196 (t-3)) g L hg
    have hProfile := hfull.previous.original.entry.full.profiled
    have hEll : L+1=ell := hfull.previous.original.entry.incoming_width
    have hMapE : ∀ k, k<ell → nextColumns G L k=E k :=
      hfull.previous.original.entry.incoming_columns
    have hEllMid := eight_e_width L ell j hEll hMid
    have hERoom := eight_e_rooms ell j hEllMid
    have hENextEquation := exit_growing_balance G L (j+1) hG
      (Nat.succ_pos j) hNextL hgrow
    rw [hMapE (j+1) hERoom.2.1] at hENextEquation
    change E (j+1)+10*(carry G (j+2)+backCarry G L j) =
      G (j+1)+G j+carry G (j+1)+backCarry G L (j+1) at hENextEquation
    rw [hGLOut,hGBCurrent,hGNext,hGCurrent,hGLNext,hGBNext] at hENextEquation
    have hENext : E (j+1)=7 := eight_e_seven (E (j+1)) hENextEquation
    have hE : Admissible ell E :=
      NormalizationBridge.canonical_admissible (orbit 196 (t-3+1)) e ell hProfile.run.start
    have hcE : carry E ell=0 :=
      hLater (t-3+1) (Nat.lt_succ_self (t-3)) (eight_e_clock t hCommon.1)
        e ell hProfile.run.start
    have hV : Admissible ell V := by
      simpa only [V,nextWidth,hcE,if_true] using
        NormalizationBridge.admissible_next E ell hE
    have hESecond : E (j+2)=7 := by
      have hs := hE.2.2.2.1 (j+1) hERoom.2.1
      rw [eight_e_center_mirror ell j hEllMid] at hs
      exact hs.symm.trans hENext
    have hELNext : carry E (j+1)=0 := by
      change (E j+carry E j)/10=0
      rw [hEj,hEL] <;> rfl
    have hELSecond : carry E (j+2)=0 := by
      change (E (j+1)+carry E (j+1))/10=0
      rw [hENext,hELNext] <;> rfl
    have hELThird : carry E (j+3)=0 := by
      change (E (j+2)+carry E (j+2))/10=0
      rw [hESecond,hELSecond] <;> rfl
    have hVCurrent : V j=12 := by
      have he := folded_emission_no_overflow E ell j hERoom.1 hE.2.2.2.1 hcE
      rw [eight_e_previous_mirror ell j hEllMid,hEj,hEL,hELThird] at he
      exact he
    have hVNext : V (j+1)=14 := by
      have he := folded_emission_no_overflow E ell (j+1)
        hERoom.2.1 hE.2.2.2.1 hcE
      rw [eight_e_center_mirror ell j hEllMid,hENext,hELNext,hELSecond] at he
      exact he
    have hVLNext : carry V (j+1)=1 := by
      change (V j+carry V j)/10=1
      rw [hVCurrent]
      exact eight_twelve_carry (carry V j)
        (carry_bounded V ell hV.2.2.1 j (Nat.le_of_lt hERoom.1))
    have hVLSecond : carry V (j+2)=1 := by
      change (V (j+1)+carry V (j+1))/10=1
      rw [hVNext,hVLNext] <;> rfl
    have hGuardNext := (hProfile.three (by rfl) (j+1) hERoom.2.1).1
    rw [eight_e_center_mirror ell j hEllMid] at hGuardNext
    change DoubleLowGuard (E (j+1))
      (carry E (j+1)+carry E (j+2))
      (carry V (j+1)+carry V (j+2)) at hGuardNext
    rw [hENext,hELNext,hELSecond,hVLNext,hVLSecond] at hGuardNext
    exact eight_guard_conflict hGuardNext
  have hEightBound : u j=8 → 2*j+4≤L := by
    intro hEight
    exact eight_strict L j hHalf (hNoMidEight hEight)
  exact ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,hHalf,
    hNextN,hMirrorOrder,hMirror,hABNextIndex,hALowNext,hABNextRec,
    hIncoming,hLower,hUpper,hNoSix,hRemaining,hEightBound⟩

#print axioms global_not_nine_three_nongrowing_zero_ten_eight_midpoint_exclusion
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEightMidpointExclusion
