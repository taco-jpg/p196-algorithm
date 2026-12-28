import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFirstDeparture
import P196.Direct196Nongrowth.GrowingMatchedOffset

/-! SOURCE_ONLY_UNCOMPILED.
The original8 zero/ten statement and its complete first-departure witness are
retained. The same witness now satisfies 2*j+3≤L. Its incoming A symmetry
excludes the earlier reflected prefix. The sole possible central boundary
is excluded by the original E guard at j+1. No new induction, guard, width,
or occurrence premise is introduced. The parent uses the separately repaired
shared strongRecOn least-witness proof; its public interface is unchanged. -/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenDepartureHalfWidth

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourthProfile
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFirstDeparture
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Direct196Nongrowth.GrowingMatchedOffset

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_support_zero (a b c h k j : Nat)
    (hs : Support a b c 0 h k j) :
    a=7 ∧ b=15 ∧ c=10 ∧ h=1 ∧ k=0 ∧ j=0 := by
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨ha,hb,hc,hz,hh,hk,hj⟩
  all_goals omega

private theorem index_one_lt (N : Nat) (hN : 3≤N) : 1<N := by
  omega

private theorem exit_growing_balance (q : Nat→Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0<i) (hi : i<L)
    (hg : carry q L=1) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1)) =
    q i+q (i-1)+carry q i+backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have hind : L-i+1=L-(i-1) := by omega
  rw [hind] at he
  exact he

private theorem scalar_outer_one (a c : Nat)
    (ha : 0<a) (hc : c≤1) (he : 1+10*c=a+1) :
    a=10 ∧ c=1 := by
  omega

private theorem half_rooms (N L j : Nat)
    (hWidth : N+1=L) (hFour : 4≤j) (hLast : j≤L-2) :
    1<N ∧ j<N ∧ j<L := by
  omega

private theorem half_six_or_fifteen (a b : Nat)
    (hb : b≤1) (ha : a=6+9*b) : a=6 ∨ a=15 := by
  omega

private theorem half_departure_values (a u : Nat)
    (ha : a=u+10) (hu : u=4 ∨ u=6 ∨ u=7 ∨ u=8) :
    a=14 ∨ a=16 ∨ a=17 ∨ a=18 := by
  omega

private theorem half_small_index (j r : Nat) (h : ¬ j≤r) :
    r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ (4≤r ∧ r<j) := by
  omega

private theorem half_high_low_conflict (a : Nat)
    (hHigh : a=14 ∨ a=16 ∨ a=17 ∨ a=18)
    (hLow : a=4 ∨ a=6 ∨ a=9 ∨ a=10 ∨ a=15) : False := by
  omega

private theorem half_reflection_lower (A : Nat→Nat) (N j : Nat)
    (hMirror : A j=A (N-1-j))
    (hCurrent : A j=14 ∨ A j=16 ∨ A j=17 ∨ A j=18)
    (hZero : A 0=10) (hOne : A 1=6 ∨ A 1=15)
    (hTwo : A 2=4) (hThree : A 3=9)
    (hPrefix : ∀ k, 4≤k → k<j → A k=9) :
    j≤N-1-j := by
  by_contra hNot
  rcases half_small_index j (N-1-j) hNot with h0 | h1 | h2 | h3 | hMiddle
  · rw [h0,hZero] at hMirror
    exact half_high_low_conflict (A j) hCurrent
      (Or.inr (Or.inr (Or.inr (Or.inl hMirror))))
  · rcases hOne with hSix | hFifteen
    · rw [h1,hSix] at hMirror
      exact half_high_low_conflict (A j) hCurrent (Or.inr (Or.inl hMirror))
    · rw [h1,hFifteen] at hMirror
      exact half_high_low_conflict (A j) hCurrent
        (Or.inr (Or.inr (Or.inr (Or.inr hMirror))))
  · rw [h2,hTwo] at hMirror
    exact half_high_low_conflict (A j) hCurrent (Or.inl hMirror)
  · rw [h3,hThree] at hMirror
    exact half_high_low_conflict (A j) hCurrent (Or.inr (Or.inr (Or.inl hMirror)))
  · have hNine := hPrefix (N-1-j) hMiddle.1 hMiddle.2
    exact half_high_low_conflict (A j) hCurrent
      (Or.inr (Or.inr (Or.inl (hMirror.trans hNine))))

private theorem half_reflection_width (N L j : Nat)
    (hWidth : N+1=L) (hRoom : j<N) (hMirror : j≤N-1-j) :
    2*j+2≤L := by
  omega

private theorem half_center_next (L j : Nat) (h : L=2*j+2) :
    L-(j+1)=j+1 := by
  omega

private theorem half_center_current (L j : Nat) (h : L=2*j+2) :
    L-j=j+2 := by
  omega

private theorem half_center_mirror (L j : Nat) (h : L=2*j+2) :
    L-1-j=j+1 := by
  omega

private theorem half_center_e_mirror (L ell j : Nat)
    (hWidth : L+1=ell) (hCenter : L=2*j+2) :
    ell-1-(j+1)=j+1 := by
  omega

private theorem half_center_room (L j : Nat) (h : L=2*j+2) :
    j+1<L := by
  omega

private theorem half_central_row (x y z w : Nat)
    (hRows : ZeroTenDepartureRows x y z w 0 (y/10) (z/10))
    (hNotThree : w≠3) :
    x=8 ∧ y=17 ∧ z=15 ∧ w=11 := by
  unfold ZeroTenDepartureRows at hRows
  rcases hRows with h | h | h | h | h | h | h | h | h | h
  all_goals omega

private theorem half_exit_e_two (e c b : Nat)
    (h : ZeroTenGrowingExit 11 e c b) : e=2 := by
  unfold ZeroTenGrowingExit at h
  rcases h with h | h | h
  all_goals omega

private theorem half_next_e_four (e : Nat) (h : e+20=24) :
    e=4 := by
  omega

private theorem half_guard_four (v : Nat) :
    ¬ DoubleLowGuard 4 0 v := by
  unfold DoubleLowGuard
  omega

private theorem half_strict (L j : Nat)
    (hWeak : 2*j+2≤L) (hNot : L≠2*j+2) : 2*j+3≤L := by
  omega

theorem global_not_nine_three_nongrowing_zero_ten_departure_half_width
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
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
        2*j+3≤L := by
  have hParent := global_not_nine_three_nongrowing_zero_ten_first_departure
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hGTen
  obtain ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18⟩ :=
    hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen
  let u := columnSum p L
  rcases hHistory with ⟨hp,hL,hWidth,hMap,_hFive,_hFour,_hOuter,_hFuture⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp
  have hCT : carry (nextColumns u L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
  have hWidthZero : (iterPairs u L 3).1=L := by
    simp only [iterPairs,nextWidth,hcU,hCT,hCR,if_true]
  have hWL : W=L := hWidth.symm.trans hWidthZero
  have hL3 : 3≤L := Nat.le_trans (by decide : 3≤29) hL
  have hQMap : ∀ i, i<L → Q u L i=columnSum g W i := by
    intro i hi
    have hm := hMap i (by simpa only [hWL] using hi)
    simpa only [iterPairs,nextWidth,hcU,hCT,hCR,if_true,Q,R,T] using hm
  have hQEleven : Q u L 0=11 := (hQMap 0 hu.1).trans hEleven
  have hQZero : Q u L 1=0 := (hQMap 1 (index_one_lt L hL3)).trans hZero
  have hAllowed : Allowed (Q u L 1) := by
    simp [Allowed,hQZero]
  have hData : ScalarData (u 1) (T u L 1) (R u L 1) (Q u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) := by
    rcases second_column_data u L hu hL3 hcU hcT hcR hQEleven with
      ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg⟩
    exact ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hAllowed⟩
  have hSupport := (scalar_support_iff _ _ _ _ _ _ _).mp hData
  rw [hQZero] at hSupport
  have hU1 : u 1=7 := (scalar_support_zero
    (u 1) (T u L 1) (R u L 1)
    (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) hSupport).1
  have hU0 : u 0=1 := (outer_chain u L hu hL3 hcU hcT hcR hQEleven).1
  subst W
  let A := columnSum a N
  have hA : Admissible N A :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
  change ∀ k, k<L → nextColumns A N k=u k at hActualMap
  have hRoom := half_rooms N L j hWidthA hj4 hjL
  have hOuter := next_column_overflow_outer A N hA.1 hGrowA
  rw [hActualMap 0 hu.1,hU0] at hOuter
  have hAHead := scalar_outer_one (A 0) (carry A 1) hA.2.1
    (carry_bounded A N hA.2.2.1 1 (Nat.le_of_lt hRoom.1)) hOuter
  have hAFirst := physical_matched_growing_offset A N 1 1 6 1 hA
    ⟨by decide,hRoom.1⟩ hGrowA
    (by simpa using hAHead.1) hAHead.2
    (by simpa [backCarry] using hGrowA)
    ((hActualMap 1 (index_one_lt L hL3)).trans hU1) (by decide)
  have hAOne := half_six_or_fifteen (A 1) (backCarry A N 1)
    (backCarry_bounded A N 1 hA.2.2.1) hAFirst.1
  have hAHigh := half_departure_values (A j) (u j) hAValue hUSet
  have hReflected := half_reflection_lower A N j
    (hA.2.2.2.1 j hRoom.2.1) hAHigh hAHead.1 hAOne hATwo hAThree
    (fun k hk hj => (hPrefix k hk hj).2.2.2.2)
  have hWeak := half_reflection_width N L j hWidthA hRoom.2.1 hReflected
  have hNotCentered : L≠2*j+2 := by
    intro hCenter
    let G := columnSum g L
    let E := columnSum e ell
    have hBackU : backCarry u L (j+1)=0 := by
      change carry u (L-(j+1))=0
      rw [half_center_next L j hCenter]
      exact hUNextLow
    have hBackT : backCarry (T u L) L (j+1)=T u L j/10 := by
      change carry (T u L) (L-(j+1))=T u L j/10
      rw [half_center_next L j hCenter]
      exact hTLowFormula
    have hBackR : backCarry (R u L) L (j+1)=R u L j/10 := by
      change carry (R u L) (L-(j+1))=R u L j/10
      rw [half_center_next L j hCenter]
      exact hRLowFormula
    have hCentralRows := hRows
    rw [hBackU,hBackT,hBackR] at hCentralRows
    obtain ⟨_hUEight,_hTSeventeen,_hRFifteen,hGJ⟩ :=
      half_central_row (u j) (T u L j) (R u L j) (G j) hCentralRows hGNot3
    have hGrowing := hGE
    change ZeroTenGrowingExit (G j) (E j)
      (carry G (j+1)) (backCarry G L j) at hGrowing
    rw [hGJ] at hGrowing
    have hEj : E j=2 := half_exit_e_two
      (E j) (carry G (j+1)) (backCarry G L j) hGrowing
    rcases hK3 with ⟨_hFinal,_hLow,hg,hgrow,_hLater,hfull,_hNotNine⟩
    have hG : Admissible L G :=
      NormalizationBridge.canonical_admissible (orbit 196 (t-3)) g L hg
    have hProfile := hfull.previous.original.entry.full.profiled
    have hEll : L+1=ell := hfull.previous.original.entry.incoming_width
    have hMapE : ∀ k, k<ell → nextColumns G L k=E k :=
      hfull.previous.original.entry.incoming_columns
    have hNextRoom : j+1<L := half_center_room L j hCenter
    have hNextEll : j+1<ell := by
      rw [←hEll]
      exact Nat.lt_trans hNextRoom (Nat.lt_succ_self L)
    have hGNext : G (j+1)=11 := by
      have hs := hG.2.2.2.1 j hRoom.2.2
      rw [half_center_mirror L j hCenter] at hs
      exact hs.symm.trans hGJ
    have hGLNext : carry G (j+1)=1 := by
      change (G j+carry G j)/10=1
      rw [hGJ,hGL]
      rfl
    have hGLSecond : carry G (j+2)=1 := by
      change (G (j+1)+carry G (j+1))/10=1
      rw [hGNext,hGLNext]
      rfl
    have hGBCurrent : backCarry G L j=1 := by
      change carry G (L-j)=1
      rw [half_center_current L j hCenter]
      exact hGLSecond
    have hGBNext : backCarry G L (j+1)=1 := by
      change carry G (L-(j+1))=1
      rw [half_center_next L j hCenter]
      exact hGLNext
    have hENextEquation := exit_growing_balance G L (j+1) hG
      (Nat.succ_pos j) hNextRoom hgrow
    rw [hMapE (j+1) hNextEll] at hENextEquation
    change E (j+1)+10*(carry G (j+2)+backCarry G L j) =
      G (j+1)+G j+carry G (j+1)+backCarry G L (j+1) at hENextEquation
    rw [hGLSecond,hGBCurrent,hGNext,hGJ,hGLNext,hGBNext] at hENextEquation
    have hENext : E (j+1)=4 := half_next_e_four (E (j+1)) hENextEquation
    have hELNext : carry E (j+1)=0 := by
      change (E j+carry E j)/10=0
      rw [hEj,hEL]
      rfl
    have hGuardNext := (hProfile.three (by rfl) (j+1) hNextEll).1
    rw [half_center_e_mirror L ell j hEll hCenter] at hGuardNext
    change DoubleLowGuard (E (j+1))
      (carry E (j+1)+carry E (j+1))
      (carry (nextColumns E ell) (j+1)+carry (nextColumns E ell) (j+1)) at hGuardNext
    rw [hENext,hELNext] at hGuardNext
    exact half_guard_four
      (carry (nextColumns E ell) (j+1)+carry (nextColumns E ell) (j+1))
      (by simpa only [Nat.zero_add] using hGuardNext)
  have hHalf := half_strict L j hWeak hNotCentered
  exact ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,hHalf⟩

#print axioms global_not_nine_three_nongrowing_zero_ten_departure_half_width
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenDepartureHalfWidth
