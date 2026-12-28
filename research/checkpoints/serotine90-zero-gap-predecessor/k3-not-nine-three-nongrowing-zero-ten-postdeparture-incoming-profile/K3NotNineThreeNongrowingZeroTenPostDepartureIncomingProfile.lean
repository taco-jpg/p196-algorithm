import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenDepartureHalfWidth

/-! SOURCE_ONLY_UNCOMPILED.
Retain the whole original8 half-width parent and its SAME actual A/N/j.
The next incoming column lies inside A's width. Exact symmetry and low/back
carry equations give U_(j+1)=U_j+output A_(j+1)+backA_(j+1).
This bounds the next U by U_j+10 and removes the departure-six row through
the inherited U/T/R carry equations. All remaining boundary and reflected
alternatives stay explicit; no following guard or positive-offset guess
is introduced. No new induction, native run or occurrence is asserted. -/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFirstDeparture
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenDepartureHalfWidth
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem exit_back_index (L i : Nat) : L-1-i=L-(i+1) := by omega

private theorem exit_growing_balance (q : Nat→Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0<i) (hi : i<L)
    (hg : carry q L=1) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1)) =
    q i+q (i-1)+carry q i+backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have hind : L-i+1=L-(i-1) := by omega
  rw [hind] at he
  exact he

private theorem post_rooms (N L j : Nat)
    (hWidth : N+1=L) (hHalf : 2*j+3≤L) :
    j+1<N ∧ j+1<L ∧ j≤L-3-j := by
  omega

private theorem post_mirror_index (N L j : Nat) (hWidth : N+1=L) :
    N-1-(j+1)=L-3-j := by
  omega

private theorem post_back_index (N L j : Nat) (hWidth : N+1=L) :
    N-(j+1)=L-2-j := by
  omega

private theorem post_nongrowing_balance (q : Nat→Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) (hz : carry q L=0) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L i) =
      2*q i+carry q i+backCarry q L (i+1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hz
  rw [exit_back_index L i] at he
  exact he

private theorem post_incoming_identity (u x a c b z : Nat)
    (hGrow : u+10*(c+1)=a+(x+10)+1+b)
    (hLow : z+10*c=a+1) : u=x+z+b := by
  omega

private theorem post_next_bounds (x u z b : Nat)
    (hz : z≤9) (hb : b≤1) (he : u=x+z+b) :
    x≤u ∧ u≤x+10 := by
  omega

private theorem post_six_ports (y z w h k n : Nat)
    (hRows : ZeroTenDepartureRows 6 y z w h k n) :
    y=14 ∧ h=1 ∧ k=1 ∧ n=1 := by
  unfold ZeroTenDepartureRows at hRows
  rcases hRows with h | h | h | h | h | h | h | h | h | h
  all_goals omega

private theorem post_u_sixteen_t_thirteen (u t b : Nat)
    (hu : u≤16) (hb : b≤1)
    (he : t+10*(u/10+1)=2*u+b) : t≤13 := by
  omega

private theorem post_t_thirteen_r_eight (t r b : Nat)
    (ht : t≤13) (hb : b≤1)
    (he : r+10*((t+1)/10+1)=2*t+1+b) : r≤8 := by
  omega

private theorem post_reflected_lower (r b : Nat)
    (hb : b≤1) (he : 1=(r+b)/10) : 9≤r := by
  omega

private theorem post_departure_set (u : Nat)
    (hs : u=4 ∨ u=6 ∨ u=7 ∨ u=8) (hn : u≠6) :
    u=4 ∨ u=7 ∨ u=8 := by
  omega

theorem global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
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
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8) := by
  have hParent := global_not_nine_three_nongrowing_zero_ten_departure_half_width
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hGTen
  obtain ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,hHalf⟩ :=
    hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen
  let u := columnSum p L
  let A := columnSum a N
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hHistory.1
  have hT : Admissible L (T u L) := by
    simpa only [T,nextWidth,hcU,if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R,nextWidth,hcT,if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hA : Admissible N A :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
  change ∀ k, k<L → nextColumns A N k=u k at hActualMap
  have hRoom := post_rooms N L j hWidthA hHalf
  have hMirror : A (j+1)=A (L-3-j) := by
    have he := hA.2.2.2.1 (j+1) hRoom.1
    rw [post_mirror_index N L j hWidthA] at he
    exact he
  have hBackIndex : backCarry A N (j+1)=carry A (L-2-j) := by
    change carry A (N-(j+1))=carry A (L-2-j)
    rw [post_back_index N L j hWidthA]
  have hLowNext : carry A (j+2)=(A (j+1)+1)/10 := by
    change (A (j+1)+carry A (j+1))/10=(A (j+1)+1)/10
    rw [hANextLow]
  have hBackNext : backCarry A N (j+1)=
      (A (j+1)+backCarry A N (j+2))/10 := by
    simpa only [backCarry,exit_back_index N (j+1)] using
      (folded_carry_transition A N (j+1) hRoom.1 hA.2.2.2.1).2
  have hGrowing := exit_growing_balance A N (j+1) hA
    (Nat.succ_pos j) hRoom.1 hGrowA
  rw [hActualMap (j+1) hRoom.2.1] at hGrowing
  change u (j+1)+10*(carry A (j+2)+backCarry A N j) =
    A (j+1)+A j+carry A (j+1)+backCarry A N (j+1) at hGrowing
  rw [hAB,hAValue,hANextLow] at hGrowing
  have hLowEquation := column_equation A (j+1)
  change output A (j+1)+10*carry A (j+2)=
    A (j+1)+carry A (j+1) at hLowEquation
  rw [hANextLow] at hLowEquation
  have hIncoming := post_incoming_identity (u (j+1)) (u j) (A (j+1))
    (carry A (j+2)) (backCarry A N (j+1)) (output A (j+1))
    hGrowing hLowEquation
  have hBounds := post_next_bounds (u j) (u (j+1))
    (output A (j+1)) (backCarry A N (j+1))
    (output_bounded A (j+1)) (backCarry_bounded A N (j+1) hA.2.2.1) hIncoming
  have hNoSix : u j≠6 := by
    intro hSix
    have hSixRows := hRows
    change ZeroTenDepartureRows (u j) (T u L j) (R u L j) (columnSum g W j)
      (backCarry u L (j+1)) (backCarry (T u L) L (j+1))
      (backCarry (R u L) L (j+1)) at hSixRows
    rw [hSix] at hSixRows
    obtain ⟨hTCurrent,hBU,hBT,hBR⟩ := post_six_ports
      (T u L j) (R u L j) (columnSum g W j)
      (backCarry u L (j+1)) (backCarry (T u L) L (j+1))
      (backCarry (R u L) L (j+1)) hSixRows
    have hUUpper : u (j+1)≤16 := by
      simpa only [hSix] using hBounds.2
    have hTLow : carry (T u L) (j+1)=1 := by
      simpa only [hTCurrent] using hTLowFormula
    have hUOut : carry u (j+2)=u (j+1)/10 := by
      change (u (j+1)+carry u (j+1))/10=u (j+1)/10
      rw [hUNextLow,Nat.add_zero]
    have hTOut : carry (T u L) (j+2)=(T u L (j+1)+1)/10 := by
      change (T u L (j+1)+carry (T u L) (j+1))/10=(T u L (j+1)+1)/10
      rw [hTLow]
    have hUT := post_nongrowing_balance u L (j+1) hu hRoom.2.1 hcU
    change T u L (j+1)+10*(carry u (j+2)+backCarry u L (j+1)) =
      2*u (j+1)+carry u (j+1)+backCarry u L (j+2) at hUT
    rw [hUOut,hBU,hUNextLow,Nat.add_zero] at hUT
    have hTUpper := post_u_sixteen_t_thirteen
      (u (j+1)) (T u L (j+1)) (backCarry u L (j+2))
      hUUpper (backCarry_bounded u L (j+2) hu.2.2.1) hUT
    have hTR := post_nongrowing_balance (T u L) L (j+1) hT hRoom.2.1 hcT
    change R u L (j+1)+10*(carry (T u L) (j+2)+backCarry (T u L) L (j+1)) =
      2*T u L (j+1)+carry (T u L) (j+1)+backCarry (T u L) L (j+2) at hTR
    rw [hTOut,hBT,hTLow] at hTR
    have hRUpper := post_t_thirteen_r_eight
      (T u L (j+1)) (R u L (j+1)) (backCarry (T u L) L (j+2))
      hTUpper (backCarry_bounded (T u L) L (j+2) hT.2.2.1) hTR
    have hRBack : backCarry (R u L) L (j+1)=
        (R u L (j+1)+backCarry (R u L) L (j+2))/10 := by
      simpa only [backCarry,exit_back_index L (j+1)] using
        (folded_carry_transition (R u L) L (j+1) hRoom.2.1 hR.2.2.2.1).2
    rw [hBR] at hRBack
    have hRLower := post_reflected_lower
      (R u L (j+1)) (backCarry (R u L) L (j+2))
      (backCarry_bounded (R u L) L (j+2) hR.2.2.1) hRBack
    exact (Nat.not_lt_of_ge hRLower) (Nat.lt_succ_of_le hRUpper)
  have hRemaining := post_departure_set (u j) hUSet hNoSix
  exact ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,hHalf,
    hRoom.1,hRoom.2.2,hMirror,hBackIndex,hLowNext,hBackNext,
    hIncoming,hBounds.1,hBounds.2,hNoSix,hRemaining⟩

#print axioms global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile
