import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourTenIncoming

/- SOURCE_ONLY_UNCOMPILED. The complete same87bd chain is retained. The genuine
actual9/9/13 incoming equations exclude fourth2 or3, forcing its actual reflected
third carry to1. Fourth0 is not included in that exclusion; its neutral9 alias
is not silently removed. All four original epsilon/sigma modes and other raw17
branches remain. No return or uniform iteration is asserted. -/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourThirteenCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
open Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSevenSeventeenNineExcluded

open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourSixteen

open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourTenIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

private theorem actual_flat_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out) :
    FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have emitted := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts emitted
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,emitted⟩

private structure GrowCell
    (a lo hi delay loNext hiNext delayNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  delayed : delayNext = (a+hiNext)%10
  emitted : out = (a+lo)%10+delay

private theorem actual_grow_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out) :
    GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have delayed := folded_delay_update q K j room admissible.2.2.2.1
  have emitted := folded_emission_overflow q K j room growing
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts delayed
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,delayed,emitted⟩

private theorem actual_canonical_previous
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K) :
    ∃ (w : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (s-1)) w J ∧ SameIncomingDigits w v J K := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    calc
      step (orbit 196 (s-1))=orbit 196 (s-1+1) := rfl
      _=orbit 196 s := by rw [show s-1+1=s by omega]
  exact ⟨w,J,before,canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation⟩

private theorem actual_one_two_nine_fourth_lower
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 4≤K)
    (head : columnSum v K 0=1) (second : columnSum v K 1=2)
    (third : columnSum v K 2=9) :
    7≤columnSum v K 3 := by
  let V := columnSum v K
  have vAd : Admissible K V :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have moreRoom : 5≤K := by
    by_cases narrow : K=4
    · have symmetry := vAd.2.2.2.1 1 (by omega)
      rw [show K-1-1=2 by omega] at symmetry
      omega
    · omega
  obtain ⟨a,J,aCanonical,aEdge⟩ :=
    actual_canonical_previous s K v time canonical
  let A := columnSum a J
  have aAd : Admissible J A :=
    NormalizationBridge.canonical_admissible _ _ _ aCanonical
  have positive : 0<A 0 := aAd.2.1
  have nonzero : carry A J≠0 := by
    intro flat
    have width : J=K := by
      simpa only [nextWidth,flat,if_true] using aEdge.width
    have zero := actual_flat_cell A J 0 1 aAd (by omega) flat
      ((aEdge.columns 0 (by omega)).trans head)
    have initial : carry A 0=0 := rfl
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    omega
  have bounded := aEdge.carry_bounds J (Nat.le_refl _)
  have grow : carry A J=1 := by omega
  have width : J+1=K := by
    simpa only [nextWidth,nonzero,if_false] using aEdge.width
  have zero := actual_grow_cell A J 0 1 aAd (by omega) grow
    ((aEdge.columns 0 (by omega)).trans head)
  have one := actual_grow_cell A J 1 2 aAd (by omega) grow
    ((aEdge.columns 1 (by omega)).trans second)
  have two := actual_grow_cell A J 2 9 aAd (by omega) grow
    ((aEdge.columns 2 (by omega)).trans third)
  have three := actual_grow_cell A J 3 (V 3) aAd (by omega) grow
    (aEdge.columns 3 (by omega))
  have initial : carry A 0=0 := rfl
  have terminal : extended A J J=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,grow]
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
  rcases three with ⟨_a3,_l3b,_h3b,_l4,_h4,_o3,_r3,_d3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
  have first : A 0=10 ∧ carry A 1=1 ∧
      extended A J (J-1)=carry A (J-1) := by omega
  have secondModes :
      (A 1=1 ∧ carry A 2=0 ∧ carry A (J-1)=0 ∧
        extended A J (J-2)=1+carry A (J-2)) ∨
      (A 1=10 ∧ carry A 2=1 ∧ carry A (J-1)=1 ∧
        extended A J (J-2)=carry A (J-2)) := by omega
  have delayLower : 7≤extended A J (J-3) := by
    rcases secondModes with low | high <;> omega
  change 7≤V 3
  omega

theorem actual_nine_nine_thirteen_small_fourth_excluded
    (s K : Nat) (v : Nat → Nat) (time : 4≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 4≤K)
    (head : columnSum v K 0=9) (second : columnSum v K 1=9)
    (third : columnSum v K 2=13)
    (fourth : columnSum v K 3=2 ∨ columnSum v K 3=3) : False := by
  let V := columnSum v K
  have vAd : Admissible K V :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have moreRoom : 5≤K := by
    by_cases narrow : K=4
    · have symmetry := vAd.2.2.2.1 1 (by omega)
      rw [show K-1-1=2 by omega] at symmetry
      omega
    · omega
  obtain ⟨q,J,qCanonical,qEdge⟩ :=
    actual_canonical_previous s K v (by omega) canonical
  have qAdJ : Admissible J (columnSum q J) :=
    NormalizationBridge.canonical_admissible _ _ _ qCanonical
  have qFlat : carry (columnSum q J) J=0 := by
    by_cases flat : carry (columnSum q J) J=0
    · exact flat
    · let Q := columnSum q J
      have bounded := qEdge.carry_bounds J (Nat.le_refl _)
      have grow : carry Q J=1 := by omega
      have width : J+1=K := by
        simpa only [nextWidth,flat,if_false] using qEdge.width
      have zero := actual_grow_cell Q J 0 9 qAdJ (by omega) grow
        ((qEdge.columns 0 (by omega)).trans head)
      have one := actual_grow_cell Q J 1 9 qAdJ (by omega) grow
        ((qEdge.columns 1 (by omega)).trans second)
      have two := actual_grow_cell Q J 2 13 qAdJ (by omega) grow
        ((qEdge.columns 2 (by omega)).trans third)
      have initial : carry Q 0=0 := rfl
      have terminal : extended Q J J=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
      rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
      rcases two with ⟨_a2,_l2b,_h2b,_l3,_h3,_o2,_r2,_d2,e2⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
      have first : Q 0=18 ∧ carry Q 1=1 ∧
          extended Q J (J-1)=8+carry Q (J-1) := by omega
      have secondModes :
          (Q 1=0 ∧ carry Q 2=0 ∧ carry Q (J-1)=0 ∧
            extended Q J (J-2)=carry Q (J-2)) ∨
          (Q 1=9 ∧ carry Q 2=1 ∧ carry Q (J-1)=1 ∧
            carry Q (J-2)=1 ∧ extended Q J (J-2)=0) := by omega
      rcases secondModes with low | nine <;> omega
  have qWidth : J=K := by
    simpa only [nextWidth,qFlat,if_true] using qEdge.width
  rw [qWidth] at qCanonical qEdge qFlat
  let Q := columnSum q K
  have qAd : Admissible K Q :=
    NormalizationBridge.canonical_admissible _ _ _ qCanonical
  have qZero := actual_flat_cell Q K 0 9 qAd (by omega) qFlat
    ((qEdge.columns 0 (by omega)).trans head)
  have qOne := actual_flat_cell Q K 1 9 qAd (by omega) qFlat
    ((qEdge.columns 1 (by omega)).trans second)
  have qTwo := actual_flat_cell Q K 2 13 qAd (by omega) qFlat
    ((qEdge.columns 2 (by omega)).trans third)
  have qThree := actual_flat_cell Q K 3 (V 3) qAd (by omega) qFlat
    (qEdge.columns 3 (by omega))
  have qInitial : carry Q 0=0 := rfl
  rcases qZero with ⟨qA0,_qL0,_qH0,_qL1,qH1,qO0,qR0,qE0⟩
  rcases qOne with ⟨qA1,_qL1b,_qH1b,_qL2,qH2,qO1,qR1,qE1⟩
  rcases qTwo with ⟨qA2,_qL2b,_qH2b,_qL3,qH3,qO2,qR2,qE2⟩
  rcases qThree with ⟨qA3,_qL3b,_qH3b,_qL4,qH4,qO3,qR3,qE3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,qInitial] at qO0 qR0 qE0
  have qHead : Q 0=4 ∧ carry Q 1=0 ∧ carry Q (K-1)=1 := by omega
  have qThird : Q 2=16 ∧ carry Q 3=1 ∧ carry Q (K-2)=1 := by omega
  have qModes :
      (Q 1=9 ∧ carry Q 2=0 ∧ carry Q (K-3)=1 ∧
        (Q 3=10 ∨ Q 3=11)) ∨
      (Q 1=14 ∧ carry Q 2=1 ∧ carry Q (K-3)=0 ∧ Q 3≤1) := by omega

  obtain ⟨r,L,rCanonical,rEdge⟩ :=
    actual_canonical_previous (s-1) K q (by omega) qCanonical
  have rClock : (s-1)-1=s-2 := by omega
  rw [rClock] at rCanonical
  have rAdL : Admissible L (columnSum r L) :=
    NormalizationBridge.canonical_admissible _ _ _ rCanonical
  have rFlat : carry (columnSum r L) L=0 := by
    by_cases flat : carry (columnSum r L) L=0
    · exact flat
    · let R := columnSum r L
      have bounded := rEdge.carry_bounds L (Nat.le_refl _)
      have grow : carry R L=1 := by omega
      have width : L+1=K := by
        simpa only [nextWidth,flat,if_false] using rEdge.width
      have zero := actual_grow_cell R L 0 4 rAdL (by omega) grow
        ((rEdge.columns 0 (by omega)).trans qHead.1)
      have one := actual_grow_cell R L 1 (Q 1) rAdL (by omega) grow
        (rEdge.columns 1 (by omega))
      have two := actual_grow_cell R L 2 16 rAdL (by omega) grow
        ((rEdge.columns 2 (by omega)).trans qThird.1)
      have initial : carry R 0=0 := rfl
      have terminal : extended R L L=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
      rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
      rcases two with ⟨_a2,_l2b,_h2b,_l3,_h3,_o2,_r2,_d2,e2⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
      have first : R 0=13 ∧ carry R 1=1 ∧
          extended R L (L-1)=3+carry R (L-1) := by omega
      rcases qModes with nine | fourteen
      · have delayBound : extended R L (L-2)≤6 := by omega
        omega
      · omega
  have rWidth : L=K := by
    simpa only [nextWidth,rFlat,if_true] using rEdge.width
  rw [rWidth] at rCanonical rEdge rFlat
  let R := columnSum r K
  have rAd : Admissible K R :=
    NormalizationBridge.canonical_admissible _ _ _ rCanonical
  have rZero := actual_flat_cell R K 0 4 rAd (by omega) rFlat
    ((rEdge.columns 0 (by omega)).trans qHead.1)
  have rOne := actual_flat_cell R K 1 (Q 1) rAd (by omega) rFlat
    (rEdge.columns 1 (by omega))
  have rTwo := actual_flat_cell R K 2 16 rAd (by omega) rFlat
    ((rEdge.columns 2 (by omega)).trans qThird.1)
  have rThree := actual_flat_cell R K 3 (Q 3) rAd (by omega) rFlat
    (rEdge.columns 3 (by omega))
  have rInitial : carry R 0=0 := rfl
  rcases rZero with ⟨rA0,_rL0,_rH0,_rL1,rH1,rO0,rR0,rE0⟩
  rcases rOne with ⟨rA1,_rL1b,_rH1b,_rL2,rH2,rO1,rR1,rE1⟩
  rcases rTwo with ⟨rA2,_rL2b,_rH2b,_rL3,rH3,rO2,rR2,rE2⟩
  rcases rThree with ⟨rA3,_rL3b,_rH3b,_rL4,rH4,rO3,rR3,rE3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,rInitial] at rO0 rR0 rE0
  have rHead : R 0=2 ∧ carry R 1=0 ∧ carry R (K-1)=0 := by omega
  have rModes :
      (R 1=4 ∧ carry R 2=0 ∧ carry R (K-2)=1 ∧
        R 2=18 ∧ carry R 3=1 ∧ carry R (K-3)=0 ∧
        (R 3=4 ∨ R 3=5)) ∨
      (R 1=7 ∧ carry R 2=0 ∧ carry R (K-2)=0 ∧
        R 2=8 ∧ carry R 3=0 ∧ carry R (K-3)=0 ∧ R 3=0) := by
    rcases qModes with nine | fourteen
    · left
      omega
    · right
      omega
  obtain ⟨a,M,aCanonical,aEdge⟩ :=
    actual_canonical_previous (s-2) K r (by omega) rCanonical
  have aClock : (s-2)-1=s-3 := by omega
  rw [aClock] at aCanonical
  have aAdM : Admissible M (columnSum a M) :=
    NormalizationBridge.canonical_admissible _ _ _ aCanonical
  rcases rModes with four | seven
  · have aFlat : carry (columnSum a M) M=0 := by
      by_cases flat : carry (columnSum a M) M=0
      · exact flat
      · let A := columnSum a M
        have bounded := aEdge.carry_bounds M (Nat.le_refl _)
        have grow : carry A M=1 := by omega
        have width : M+1=K := by
          simpa only [nextWidth,flat,if_false] using aEdge.width
        have zero := actual_grow_cell A M 0 2 aAdM (by omega) grow
          ((aEdge.columns 0 (by omega)).trans rHead.1)
        have one := actual_grow_cell A M 1 4 aAdM (by omega) grow
          ((aEdge.columns 1 (by omega)).trans four.1)
        have two := actual_grow_cell A M 2 18 aAdM (by omega) grow
          ((aEdge.columns 2 (by omega)).trans four.2.2.2.1)
        have initial : carry A 0=0 := rfl
        have terminal : extended A M M=1 := by
          simp only [extended,Nat.lt_irrefl,if_false,grow]
        rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
        rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
        rcases two with ⟨_a2,_l2b,_h2b,_l3,_h3,_o2,_r2,_d2,e2⟩
        simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
        have first : A 0=11 ∧ carry A 1=1 ∧
            extended A M (M-1)=1+carry A (M-1) := by omega
        have delayBound : extended A M (M-2)≤3 := by omega
        omega
    have aWidth : M=K := by
      simpa only [nextWidth,aFlat,if_true] using aEdge.width
    rw [aWidth] at aCanonical aEdge aFlat
    let A := columnSum a K
    have aAd : Admissible K A :=
      NormalizationBridge.canonical_admissible _ _ _ aCanonical
    have zero := actual_flat_cell A K 0 2 aAd (by omega) aFlat
      ((aEdge.columns 0 (by omega)).trans rHead.1)
    have one := actual_flat_cell A K 1 4 aAd (by omega) aFlat
      ((aEdge.columns 1 (by omega)).trans four.1)
    have two := actual_flat_cell A K 2 18 aAd (by omega) aFlat
      ((aEdge.columns 2 (by omega)).trans four.2.2.2.1)
    have three := actual_flat_cell A K 3 (R 3) aAd (by omega) aFlat
      (aEdge.columns 3 (by omega))
    have initial : carry A 0=0 := rfl
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,e2⟩
    rcases three with ⟨a3,_l3b,_h3b,_l4,h4,o3,r3,e3⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    have first : A 0=1 ∧ carry A 1=0 ∧ carry A (K-1)=0 := by omega
    have secondState : A 1=2 ∧ carry A 2=0 ∧ carry A (K-2)=0 := by omega
    have thirdState : A 2=9 ∧ carry A 3=0 ∧ carry A (K-3)=0 := by omega
    have fourthState : A 3=2 := by omega
    have lower := actual_one_two_nine_fourth_lower (s-3) K a (by omega)
      aCanonical (by omega) first.1 secondState.1 thirdState.1
    change 7≤A 3 at lower
    omega
  · by_cases aFlat : carry (columnSum a M) M=0
    · have aWidth : M=K := by
        simpa only [nextWidth,aFlat,if_true] using aEdge.width
      rw [aWidth] at aCanonical aEdge aFlat
      let A := columnSum a K
      have aAd : Admissible K A :=
        NormalizationBridge.canonical_admissible _ _ _ aCanonical
      have zero := actual_flat_cell A K 0 2 aAd (by omega) aFlat
        ((aEdge.columns 0 (by omega)).trans rHead.1)
      have one := actual_flat_cell A K 1 7 aAd (by omega) aFlat
        ((aEdge.columns 1 (by omega)).trans seven.1)
      have two := actual_flat_cell A K 2 8 aAd (by omega) aFlat
        ((aEdge.columns 2 (by omega)).trans seven.2.2.2.1)
      have initial : carry A 0=0 := rfl
      rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
      rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,e1⟩
      rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,e2⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
      have first : A 0=1 ∧ carry A 1=0 ∧ carry A (K-1)=0 := by omega
      have secondState : A 1=3 ∧ carry A 2=0 ∧ carry A (K-2)=1 := by omega
      have thirdState : A 2=14 := by omega
      have cap :=
        ((P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
          (s-3) a K aCanonical first.1).2.2.2 (by change 0<A 1; omega)).2
      change A 2≤A 1+9 at cap
      omega
    · let A := columnSum a M
      have bounded := aEdge.carry_bounds M (Nat.le_refl _)
      have grow : carry A M=1 := by omega
      have width : M+1=K := by
        simpa only [nextWidth,aFlat,if_false] using aEdge.width
      have zero := actual_grow_cell A M 0 2 aAdM (by omega) grow
        ((aEdge.columns 0 (by omega)).trans rHead.1)
      have one := actual_grow_cell A M 1 7 aAdM (by omega) grow
        ((aEdge.columns 1 (by omega)).trans seven.1)
      have two := actual_grow_cell A M 2 8 aAdM (by omega) grow
        ((aEdge.columns 2 (by omega)).trans seven.2.2.2.1)
      have three := actual_grow_cell A M 3 (R 3) aAdM (by omega) grow
        (aEdge.columns 3 (by omega))
      have initial : carry A 0=0 := rfl
      have terminal : extended A M M=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
      rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
      rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
      rcases three with ⟨_a3,_l3b,_h3b,_l4,_h4,_o3,_r3,_d3,e3⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
      have first : A 0=11 ∧ carry A 1=1 ∧
          extended A M (M-1)=1+carry A (M-1) := by omega
      have secondModes :
          (A 1=5 ∧ carry A 2=0 ∧ carry A (M-1)=0 ∧
            extended A M (M-2)=5+carry A (M-2)) ∨
          (A 1=14 ∧ carry A 2=1 ∧ carry A (M-1)=1 ∧
            extended A M (M-2)=4+carry A (M-2)) := by omega
      have thirdDelay : 2≤extended A M (M-3) := by
        rcases secondModes with low | high <;> omega
      omega

def SixteenTenSixteenHighCarryAt
    (s K : Nat) (v : Nat → Nat) (epsilon sigma : Nat) : Prop :=
  SixteenTenSixteenIncomingAt s K v epsilon sigma ∧
  (∃ (d e f g h o : Nat → Nat) (M J : Nat),
    Canonical (orbit 196 (s-1)) d K ∧
    SameIncomingDigits d v K K ∧
    carry (columnSum d K) K=0 ∧
    columnSum d K 0=8 ∧
    columnSum d K 1=5 ∧
    columnSum d K 2=8 ∧
    carry (columnSum d K) 3=0 ∧
    carry (columnSum d K) (K-3)=0 ∧
    2*columnSum d K 3+carry (columnSum d K) (K-4)=2+5*epsilon+9*sigma ∧
    Canonical (orbit 196 (s-2)) e K ∧
    SameIncomingDigits e d K K ∧
    carry (columnSum e K) K=0 ∧
    columnSum e K 0=4 ∧
    columnSum e K 1=2 ∧
    columnSum e K 2=14 ∧
    carry (columnSum e K) 3=1 ∧
    carry (columnSum e K) (K-3)=0 ∧
    columnSum d K 3=2*columnSum e K 3+1+carry (columnSum e K) (K-4) ∧
    Canonical (orbit 196 (s-3)) f K ∧
    SameIncomingDigits f e K K ∧
    carry (columnSum f K) K=0 ∧
    columnSum f K 0=2 ∧
    columnSum f K 1=1 ∧
    columnSum f K 2=7 ∧
    carry (columnSum f K) 3=0 ∧
    carry (columnSum f K) (K-3)=0 ∧
    columnSum f K 3=sigma ∧
    Canonical (orbit 196 (s-4)) g K ∧
    SameIncomingDigits g f K K ∧
    carry (columnSum g K) K=0 ∧
    columnSum g K 0=1 ∧
    columnSum g K 1=0 ∧
    columnSum g K 2=13 ∧
    carry (columnSum g K) 3=1 ∧
    carry (columnSum g K) (K-3)=1 ∧
    columnSum g K 3=9+sigma ∧
    carry (columnSum g K) 4=1 ∧
    carry (columnSum g K) (K-4)+sigma=1 ∧
    Canonical (orbit 196 (s-5)) h M ∧
    SameIncomingDigits h g M K ∧
    M+1=K ∧
    carry (columnSum h M) M=1 ∧
    columnSum h M 0=10 ∧
    columnSum h M 1=9 ∧
    carry (columnSum h M) 2=1 ∧
    carry (columnSum h M) (M-2)=0 ∧
    columnSum h M 2=3 ∧
    carry (columnSum h M) 3=0 ∧
    columnSum h M 3=6+sigma ∧
    carry (columnSum h M) 4=0 ∧
    carry (columnSum h M) (M-3)=0 ∧
    Canonical (orbit 196 (s-6)) o J ∧
    SameIncomingDigits o h J M ∧
    J+1=M ∧
    4≤J ∧
    carry (columnSum o J) J=1 ∧
    columnSum o J 0=9 ∧
    carry (columnSum o J) 1=0 ∧
    carry (columnSum o J) (J-1)=1 ∧
    extended (columnSum o J) J (J-1)=0 ∧
    columnSum o J 1=9 ∧
    carry (columnSum o J) 2=0 ∧
    carry (columnSum o J) (J-2)=1 ∧
    extended (columnSum o J) J (J-2)=0 ∧
    columnSum o J 2=13 ∧
    carry (columnSum o J) 3=1 ∧
    extended (columnSum o J) J (J-3)=3+carry (columnSum o J) (J-3) ∧
    columnSum o J 3=2+sigma+9*carry (columnSum o J) (J-3) ∧
    carry (columnSum o J) 4=carry (columnSum o J) (J-3) ∧
    carry (columnSum o J) (J-3)=1 ∧
    columnSum o J 3=11+sigma ∧ carry (columnSum o J) 4=1)

theorem same_sixteen_ten_sixteen_high_carry
    (s K : Nat) (v : Nat → Nat) (epsilon sigma : Nat) (time : 10≤s)
    (held : SixteenTenSixteenIncomingAt s K v epsilon sigma) :
    SixteenTenSixteenHighCarryAt s K v epsilon sigma := by
  have original := held
  dsimp only [SixteenTenSixteenIncomingAt] at held
  obtain ⟨d,e,f,g,h,o,M,J,
    port1,
    port2,
    port3,
    port4,
    port5,
    port6,
    port7,
    port8,
    port9,
    port10,
    port11,
    port12,
    port13,
    port14,
    port15,
    port16,
    port17,
    port18,
    port19,
    port20,
    port21,
    port22,
    port23,
    port24,
    port25,
    port26,
    port27,
    port28,
    port29,
    port30,
    port31,
    port32,
    port33,
    port34,
    port35,
    port36,
    port37,
    port38,
    port39,
    port40,
    port41,
    port42,
    port43,
    port44,
    port45,
    port46,
    port47,
    port48,
    port49,
    port50,
    port51,
    port52,
    port53,
    port54,
    port55,
    port56,
    port57,
    port58,
    port59,
    port60,
    port61,
    port62,
    port63,
    port64,
    port65,
    port66,
    port67,
    port68,
    port69⟩ := held
  let O := columnSum o J
  have sigmaBound : sigma≤1 := by
    have bound := port38
    omega
  have tauBound := port53.carry_bounds (J-3) (by omega)
  have tauNonzero : carry O (J-3)≠0 := by
    intro zero
    have fourth : columnSum o J 3=2 ∨ columnSum o J 3=3 := by
      have equation := port68
      omega
    exact actual_nine_nine_thirteen_small_fourth_excluded (s-6) J o (by omega)
      port52 port55 port57 port61 port65 fourth
  have one : carry O (J-3)=1 := by omega
  have fourth : columnSum o J 3=11+sigma := by
    have equation := port68
    omega
  have ordinary : carry (columnSum o J) 4=1 := by
    have equation := port69
    omega
  exact ⟨original,d,e,f,g,h,o,M,J,
    port1,
    port2,
    port3,
    port4,
    port5,
    port6,
    port7,
    port8,
    port9,
    port10,
    port11,
    port12,
    port13,
    port14,
    port15,
    port16,
    port17,
    port18,
    port19,
    port20,
    port21,
    port22,
    port23,
    port24,
    port25,
    port26,
    port27,
    port28,
    port29,
    port30,
    port31,
    port32,
    port33,
    port34,
    port35,
    port36,
    port37,
    port38,
    port39,
    port40,
    port41,
    port42,
    port43,
    port44,
    port45,
    port46,
    port47,
    port48,
    port49,
    port50,
    port51,
    port52,
    port53,
    port54,
    port55,
    port56,
    port57,
    port58,
    port59,
    port60,
    port61,
    port62,
    port63,
    port64,
    port65,
    port66,
    port67,
    port68,
    port69,one,fourth,ordinary⟩

def SixteenSeventeenNineHighCarryAt (s : Nat) : Prop :=
  SixteenSeventeenNineIncomingAt s ∧
  (let K := ActualWidth s
  ∃ (v w x : Nat → Nat) (J : Nat),
    Canonical (orbit 196 s) v K ∧
    (∀ j, j<K → columnSum v K j=ActualColumns s j) ∧
    Canonical (orbit 196 (s-1)) w K ∧ SameIncomingDigits w v K K ∧
    carry (columnSum w K) K=0 ∧
    columnSum w K 0=7 ∧ columnSum w K 1=8 ∧
    Canonical (orbit 196 (s-2)) x J ∧ SameIncomingDigits x w J K ∧
    SevenImageModes J K x w ∧ J+1=K ∧
    carry (columnSum x J) J=1 ∧
    columnSum x J 0=16 ∧ columnSum x J 1=10 ∧
    5≤K ∧ 4≤J ∧
    columnSum w K 2=8 ∧ carry (columnSum w K) 3=0 ∧
    carry (columnSum w K) (K-3)=1 ∧
    carry (columnSum w K) (K-4)=1 ∧
    ((columnSum w K 3=9 ∧ carry (columnSum w K) 4=0) ∨
     (columnSum w K 3=14 ∧ carry (columnSum w K) 4=1)) ∧
    columnSum x J 2=16 ∧ carry (columnSum x J) 3=1 ∧
    carry (columnSum x J) (J-2)=1 ∧
    columnSum x J 3=2+5*carry (columnSum w K) 4+
      9*carry (columnSum x J) (J-3) ∧
    carry (columnSum x J) 4=carry (columnSum x J) (J-3) ∧
    SixteenTenSixteenHighCarryAt (s-2) J x
      (carry (columnSum w K) 4) (carry (columnSum x J) (J-3)))

theorem same_sixteen_seventeen_nine_high_carry
    (s : Nat) (time : 12≤s) (held : SixteenSeventeenNineIncomingAt s) :
    SixteenSeventeenNineHighCarryAt s := by
  have original := held
  dsimp only [SixteenSeventeenNineIncomingAt] at held
  obtain ⟨_parent,v,w,x,J,canonical,columns,wCanonical,wEdge,wFlat,wHead,wSecond,
    xCanonical,xEdge,xModes,xWidth,xGrow,xHead,xSecond,aRoom,cRoom,
    wThird,wOrdThree,wRefThree,wRefFour,wFourth,cThird,cOrdThree,
    cRefTwo,cFourth,cOrdFour,chain⟩ := held
  let K := ActualWidth s
  have high := same_sixteen_ten_sixteen_high_carry (s-2) J x
    (carry (columnSum w K) 4) (carry (columnSum x J) (J-3)) (by omega) chain
  exact ⟨original,v,w,x,J,canonical,columns,wCanonical,wEdge,wFlat,wHead,wSecond,
    xCanonical,xEdge,xModes,xWidth,xGrow,xHead,xSecond,aRoom,cRoom,
    wThird,wOrdThree,wRefThree,wRefFour,wFourth,cThird,cOrdThree,
    cRefTwo,cFourth,cOrdFour,high⟩

def TwoSevenSevenHighCarryAt (r : Nat) : Prop :=
  TwoSevenSevenTenIncomingAt r ∧
  (carry (ActualColumns (r-1)) (ActualWidth (r-1)-2)=1 →
    ActualColumns (r-3) 1=16 ∧ SixteenSeventeenNineHighCarryAt (r-3))

theorem same_two_seven_seven_high_carry
    (r : Nat) (time : 15≤r) (held : TwoSevenSevenTenIncomingAt r) :
    TwoSevenSevenHighCarryAt r := by
  refine ⟨held,?_⟩
  intro one
  obtain ⟨second,profile⟩ := held.2 one
  exact ⟨second,same_sixteen_seventeen_nine_high_carry (r-3) (by omega) profile⟩

def EightZeroFourHighCarryPortsAt (u : Nat) : Prop :=
  EightZeroFourTenIncomingPortsAt u ∧
  (ActualColumns (u-16) 1=14 → TwoSevenSevenHighCarryAt (u-17))

def FourteenEightZeroFourHighCarryAt (u : Nat) : Prop :=
  FourteenEightZeroFourTenIncomingAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFourHighCarryPortsAt u)

theorem same_growing_fourteen_eight_zero_four_high_carry
    (u : Nat) (time : 32≤u) (held : FourteenEightZeroFourTenIncomingAt u) :
    FourteenEightZeroFourHighCarryAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero
  have ports := held.2 secondOne supplied epsilonZero
  refine ⟨ports,?_⟩
  intro qFourteen
  exact same_two_seven_seven_high_carry (u-17) (by omega) (ports.2 qFourteen)

def SuppliedEightZeroFourHighCarryAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenEightZeroFourHighCarryAt (b-3))

theorem same_supplied_eight_zero_four_high_carry
    (t : Nat) (time : 110≤t) (previous : SuppliedEightZeroFourTenIncomingAt t) :
    SuppliedEightZeroFourHighCarryAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 32≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_eight_zero_four_high_carry (b-3) earlierRoom
    (joined.2.2 growing)

open Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor
open Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
open Direct196Nongrowth.TwoEntry1191ZeroTenFourth
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196History100
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
open Direct196Nongrowth.TwoEntry1191ZeroTenLate

theorem same_supplied_k2_1191_zero_eight_zero_four_high_carry
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (prefix1191 : columnSum g W 0=11 ∧ columnSum g W 1=9 ∧
      columnSum g W 2=1) :
    (((((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
    6≤W ∧ W+1=L ∧ SourceGuard (columnSum g W) W ∧
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (t-3)) w W ∧
      SameIncomingDigits w g W W ∧ carry (columnSum w W) W=0 ∧
      Predecessor1191Ports (columnSum w W) W ∧
      (∀ i, 3≤i → i<W →
        AlternatingBefore (columnSum g W) i →
        columnSum g W i≠(if i%2=0 then 1 else 8) →
        DeviationPorts (columnSum w W) (columnSum g W) W i) ∧
      (columnSum g W 3=0 →
        columnSum w W 1=9 ∧ columnSum w W 3=9 ∧
        carry (columnSum w W) 4=1 ∧
        carry (columnSum w W) (W-4)=1 ∧
        carry (columnSum w W) (W-3)=1) ∧
      (∀ c, W=2*c →
        (∀ j, 2≤j → 2*j<W →
          columnSum g W j=(if j%2=0 then 1 else 8)) →
        EvenCenterPorts (columnSum w W) (columnSum g W) W c ∧
        columnSum e L c=2 ∧ columnSum d L c=6) ∧
      (columnSum g W 3=0 → ActualEarlierFiveNineTenNineAt t W w) ∧
      (columnSum g W 3=0 → ActualEarlierFlatReturnAt t W w g) ∧
      (columnSum g W 3=0 → ActualEarlierFlatNoFourAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenLateAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenReturnAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenNoPositiveAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenOriginsAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierNinePredecessorAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFiveStepAt t W w g)
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedEightZeroFourSixteenAt t) ∧ SuppliedEightZeroFourTenIncomingAt t) ∧ SuppliedEightZeroFourHighCarryAt t := by
  have whole := same_supplied_k2_1191_zero_eight_zero_four_ten_incoming
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_eight_zero_four_high_carry t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourThirteenCarry
