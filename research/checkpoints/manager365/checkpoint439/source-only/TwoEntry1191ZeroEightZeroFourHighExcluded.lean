import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourThirteenCarry

/- SOURCE_ONLY_UNCOMPILED. The original17 caller and entire445 result remain
first. The SAME actual tau1 chain supplies a fifth-cell balance; its local
epsilon1/sigma1 survivor is contradicted only after the separately retained
original top-A reflected-third cut is supplied. The resulting conditional
beta1 exclusion leaves beta0 and every unguarded sibling branch intact.
The two earlier informal fourth-value lists are withdrawn, not proof premises. -/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHighExcluded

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

open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourThirteenCarry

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

theorem growing_fourteen_fourth_ports
    (q : Nat → Nat) (K : Nat) (admissible : Admissible K q)
    (room : 4≤K) (growing : carry q K=1)
    (third : q 2=8+9*carry q (K-2))
    (ordinaryThird : carry q 3=carry q (K-2))
    (delayThird : extended q K (K-3)+carry q (K-2)=8+carry q (K-3))
    (fourthMap : nextColumns q K 3=14) :
    (q 2=8+9*carry q (K-2) ∧
      carry q 3=carry q (K-2) ∧
      extended q K (K-3)+carry q (K-2)=8+carry q (K-3)) ∧
    q 3=6+9*carry q (K-3) ∧
    carry q 4=carry q (K-3) ∧
    extended q K (K-4)+carry q (K-3)=6+carry q (K-4) ∧
    extended q K (K-4)=6-carry q (K-3)+carry q (K-4) ∧
    5≤extended q K (K-4) := by
  have deltaBound := carry_bounded q K admissible.2.2.1 (K-2) (by omega)
  have fourth := actual_grow_cell q K 3 14 admissible (by omega)
    growing fourthMap
  rcases fourth with ⟨aBound,loBound,hiBound,loNextBound,hiNextBound,
    ordinary,reflected,delayed,emitted⟩
  have coefficient : q 3=6+9*carry q (K-3) := by omega
  have ordinaryFourth : carry q 4=carry q (K-3) := by omega
  have delayBalance :
      extended q K (K-4)+carry q (K-3)=6+carry q (K-4) := by omega
  have delayExact :
      extended q K (K-4)=6-carry q (K-3)+carry q (K-4) := by omega
  have delayLower : 5≤extended q K (K-4) := by omega
  exact ⟨⟨third,ordinaryThird,delayThird⟩,coefficient,ordinaryFourth,
    delayBalance,delayExact,delayLower⟩

theorem same_growing_flat_fifth_join
    (K M : Nat) (C B A : Nat → Nat)
    (width : K+1=M) (room : 5≤K)
    (cAd : Admissible K C) (bAd : Admissible M B) (aAd : Admissible M A)
    (cGrow : carry C K=1) (bFlat : carry B M=0)
    (cMap : ∀ j, j<M → nextColumns C K j=B j)
    (bMap : ∀ j, j<M → nextColumns B M j=A j)
    (third : C 2=8+9*carry C (K-2))
    (ordinaryThird : carry C 3=carry C (K-2))
    (delayThird : extended C K (K-3)+carry C (K-2)=8+carry C (K-3))
    (bFourth : B 3=14) (bOrdinaryFourth : carry B 4=1)
    (bReflectedFourth : carry B (M-4)=0)
    (aReflectedFourth : carry A (M-4)=0) :
    C 3=6+9*carry C (K-3) ∧
    carry C 4=carry C (K-3) ∧
    extended C K (K-4)+carry C (K-3)=6+carry C (K-4) ∧
    5≤extended C K (K-4) ∧
    B 4=9 ∧ carry B (M-5)=0 ∧ A 4=9 := by
  obtain ⟨_old,cFourth,cOrdinaryFourth,cDelay,_cExact,cLower⟩ :=
    growing_fourteen_fourth_ports C K cAd (by omega) cGrow
      third ordinaryThird delayThird ((cMap 3 (by omega)).trans bFourth)
  have cFifth := actual_grow_cell C K 4 (B 4) cAd (by omega) cGrow
    (cMap 4 (by omega))
  have bFifth := actual_flat_cell B M 4 (A 4) bAd (by omega) bFlat
    (bMap 4 (by omega))
  have aCuts := folded_carry_transition A M 4 (by omega) aAd.2.2.2.1
  have index : M-1-4=M-5 := by omega
  rw [index] at aCuts
  rcases cFifth with ⟨_ca,_cl,_ch,_cln,_chn,_co,_cr,_cd,ce⟩
  rcases bFifth with ⟨ba,bl,bh,bln,bhn,bo,br,be⟩
  have bLower : 5≤B 4 := by omega
  have aUpper : A 4≤9 := by omega
  have ninth : B 4=9 ∧ carry B (M-5)=0 ∧ A 4=9 := by omega
  exact ⟨cFourth,cOrdinaryFourth,cDelay,cLower,ninth.1,ninth.2.1,ninth.2.2⟩

private theorem actual_eleven_fourteen_twelve_excluded
    (s K : Nat) (v : Nat → Nat) (time : 3≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 3≤K)
    (head : columnSum v K 0=11) (second : columnSum v K 1=14)
    (third : columnSum v K 2=12) : False := by
  obtain ⟨a,J,aCanonical,aEdge⟩ :=
    actual_canonical_previous s K v (by omega) canonical
  have aAdJ : Admissible J (columnSum a J) :=
    NormalizationBridge.canonical_admissible _ _ _ aCanonical
  have aFlat : carry (columnSum a J) J=0 := by
    by_cases flat : carry (columnSum a J) J=0
    · exact flat
    · let A := columnSum a J
      have bounded := aEdge.carry_bounds J (Nat.le_refl _)
      have grow : carry A J=1 := by omega
      have width : J+1=K := by
        simpa only [nextWidth,flat,if_false] using aEdge.width
      have cell0 := actual_grow_cell A J 0 11 aAdJ (by omega) grow
        ((aEdge.columns 0 (by omega)).trans head)
      have initial : carry A 0=0 := rfl
      have terminal : extended A J J=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      rcases cell0 with ⟨a0,_l0,_h0,_ln0,h1,o0,r0,d0,e0⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
      omega
  have aWidth : J=K := by
    simpa only [nextWidth,aFlat,if_true] using aEdge.width
  rw [aWidth] at aCanonical aEdge aFlat
  let A := columnSum a K
  have aAd : Admissible K A :=
    NormalizationBridge.canonical_admissible _ _ _ aCanonical
  have aCell0 := actual_flat_cell A K 0 11 aAd (by omega) aFlat
    ((aEdge.columns 0 (by omega)).trans head)
  have aCell1 := actual_flat_cell A K 1 14 aAd (by omega) aFlat
    ((aEdge.columns 1 (by omega)).trans second)
  have aCell2 := actual_flat_cell A K 2 12 aAd (by omega) aFlat
    ((aEdge.columns 2 (by omega)).trans third)
  have aInitial : carry A 0=0 := rfl
  rcases aCell0 with ⟨aA0,_aL0,_aH0,_aLN0,aHN0,aO0,aR0,aE0⟩
  rcases aCell1 with ⟨aA1,_aL1,_aH1,_aLN1,aHN1,aO1,aR1,aE1⟩
  rcases aCell2 with ⟨aA2,_aL2,_aH2,_aLN2,aHN2,aO2,aR2,aE2⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,aInitial] at aO0 aR0 aE0
  have aHead : A 0=5 ∧ carry A 1=0 ∧ carry A (K-1)=1 := by omega
  have aSecond : A 1=17 ∧ carry A 2=1 ∧ carry A (K-2)=0 := by omega
  have aThird : A 2=5 := by omega
  obtain ⟨b,L,bCanonical,bEdge⟩ :=
    actual_canonical_previous (s-1) K a (by omega) aCanonical
  have bClock : (s-1)-1=s-2 := by omega
  rw [bClock] at bCanonical
  have bAdJ : Admissible L (columnSum b L) :=
    NormalizationBridge.canonical_admissible _ _ _ bCanonical
  have bFlat : carry (columnSum b L) L=0 := by
    by_cases flat : carry (columnSum b L) L=0
    · exact flat
    · let B := columnSum b L
      have bounded := bEdge.carry_bounds L (Nat.le_refl _)
      have grow : carry B L=1 := by omega
      have width : L+1=K := by
        simpa only [nextWidth,flat,if_false] using bEdge.width
      have cell0 := actual_grow_cell B L 0 5 bAdJ (by omega) grow
        ((bEdge.columns 0 (by omega)).trans aHead.1)
      have cell1 := actual_grow_cell B L 1 17 bAdJ (by omega) grow
        ((bEdge.columns 1 (by omega)).trans aSecond.1)
      have initial : carry B 0=0 := rfl
      have terminal : extended B L L=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      rcases cell0 with ⟨a0,_l0,_h0,_ln0,h1,o0,r0,d0,e0⟩
      rcases cell1 with ⟨a1,_l1,_h1,_ln1,h2,o1,r1,d1,e1⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
      have first : B 0=14 ∧
          extended B L (L-1)=4+carry B (L-1) := by omega
      omega
  have bWidth : L=K := by
    simpa only [nextWidth,bFlat,if_true] using bEdge.width
  rw [bWidth] at bCanonical bEdge bFlat
  let B := columnSum b K
  have bAd : Admissible K B :=
    NormalizationBridge.canonical_admissible _ _ _ bCanonical
  have bCell0 := actual_flat_cell B K 0 5 bAd (by omega) bFlat
    ((bEdge.columns 0 (by omega)).trans aHead.1)
  have bCell1 := actual_flat_cell B K 1 17 bAd (by omega) bFlat
    ((bEdge.columns 1 (by omega)).trans aSecond.1)
  have bCell2 := actual_flat_cell B K 2 5 bAd (by omega) bFlat
    ((bEdge.columns 2 (by omega)).trans aThird)
  have bInitial : carry B 0=0 := rfl
  rcases bCell0 with ⟨bA0,_aL0,_aH0,_aLN0,bHN0,bO0,bR0,bE0⟩
  rcases bCell1 with ⟨bA1,_aL1,_aH1,_aLN1,bHN1,bO1,bR1,bE1⟩
  rcases bCell2 with ⟨bA2,_aL2,_aH2,_aLN2,bHN2,bO2,bR2,bE2⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,bInitial] at bO0 bR0 bE0
  have bHead : B 0=2 ∧ carry B 1=0 ∧ carry B (K-1)=1 := by omega
  have bSecond : B 1=18 ∧ carry B 2=1 ∧ carry B (K-2)=1 := by omega
  have bThird : B 2=12 := by omega
  obtain ⟨c,M,cCanonical,cEdge⟩ :=
    actual_canonical_previous (s-2) K b (by omega) bCanonical
  have cClock : (s-2)-1=s-3 := by omega
  rw [cClock] at cCanonical
  have cAdJ : Admissible M (columnSum c M) :=
    NormalizationBridge.canonical_admissible _ _ _ cCanonical
  have cFlat : carry (columnSum c M) M=0 := by
    by_cases flat : carry (columnSum c M) M=0
    · exact flat
    · let C := columnSum c M
      have bounded := cEdge.carry_bounds M (Nat.le_refl _)
      have grow : carry C M=1 := by omega
      have width : M+1=K := by
        simpa only [nextWidth,flat,if_false] using cEdge.width
      have cell0 := actual_grow_cell C M 0 2 cAdJ (by omega) grow
        ((cEdge.columns 0 (by omega)).trans bHead.1)
      have cell1 := actual_grow_cell C M 1 18 cAdJ (by omega) grow
        ((cEdge.columns 1 (by omega)).trans bSecond.1)
      have initial : carry C 0=0 := rfl
      have terminal : extended C M M=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      rcases cell0 with ⟨a0,_l0,_h0,_ln0,h1,o0,r0,d0,e0⟩
      rcases cell1 with ⟨a1,_l1,_h1,_ln1,h2,o1,r1,d1,e1⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
      have first : C 0=11 ∧
          extended C M (M-1)=1+carry C (M-1) := by omega
      omega
  have cWidth : M=K := by
    simpa only [nextWidth,cFlat,if_true] using cEdge.width
  rw [cWidth] at cCanonical cEdge cFlat
  let C := columnSum c K
  have cAd : Admissible K C :=
    NormalizationBridge.canonical_admissible _ _ _ cCanonical
  have cCell0 := actual_flat_cell C K 0 2 cAd (by omega) cFlat
    ((cEdge.columns 0 (by omega)).trans bHead.1)
  have cCell1 := actual_flat_cell C K 1 18 cAd (by omega) cFlat
    ((cEdge.columns 1 (by omega)).trans bSecond.1)
  have cCell2 := actual_flat_cell C K 2 12 cAd (by omega) cFlat
    ((cEdge.columns 2 (by omega)).trans bThird)
  have cInitial : carry C 0=0 := rfl
  rcases cCell0 with ⟨cA0,_aL0,_aH0,_aLN0,cHN0,cO0,cR0,cE0⟩
  rcases cCell1 with ⟨cA1,_aL1,_aH1,_aLN1,cHN1,cO1,cR1,cE1⟩
  rcases cCell2 with ⟨cA2,_aL2,_aH2,_aLN2,cHN2,cO2,cR2,cE2⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,cInitial] at cO0 cR0 cE0
  have cHead : C 0=1 ∧ carry C 1=0 ∧ carry C (K-1)=0 := by omega
  have cSecond : C 1=9 ∧ carry C 2=0 ∧ carry C (K-2)=0 := by omega
  have cThird : C 2=6 := by omega
  have lower :=
    ((P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      (s-3) c K cCanonical cHead.1).2.2.2 (by change 0<C 1; omega)).1
  change C 1≤C 2+2 at lower
  omega

private theorem actual_two_sixteen_seven_excluded
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 3≤K)
    (head : columnSum v K 0=2) (second : columnSum v K 1=16)
    (third : columnSum v K 2=7) : False := by
  obtain ⟨a,J,aCanonical,aEdge⟩ :=
    actual_canonical_previous s K v (by omega) canonical
  have aAdJ : Admissible J (columnSum a J) :=
    NormalizationBridge.canonical_admissible _ _ _ aCanonical
  have aFlat : carry (columnSum a J) J=0 := by
    by_cases flat : carry (columnSum a J) J=0
    · exact flat
    · let A := columnSum a J
      have bounded := aEdge.carry_bounds J (Nat.le_refl _)
      have grow : carry A J=1 := by omega
      have width : J+1=K := by
        simpa only [nextWidth,flat,if_false] using aEdge.width
      have cell0 := actual_grow_cell A J 0 2 aAdJ (by omega) grow
        ((aEdge.columns 0 (by omega)).trans head)
      have cell1 := actual_grow_cell A J 1 16 aAdJ (by omega) grow
        ((aEdge.columns 1 (by omega)).trans second)
      have initial : carry A 0=0 := rfl
      have terminal : extended A J J=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,grow]
      rcases cell0 with ⟨a0,_l0,_h0,_ln0,h1,o0,r0,d0,e0⟩
      rcases cell1 with ⟨a1,_l1,_h1,_ln1,h2,o1,r1,d1,e1⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
      have first : A 0=11 ∧
          extended A J (J-1)=1+carry A (J-1) := by omega
      omega
  have aWidth : J=K := by
    simpa only [nextWidth,aFlat,if_true] using aEdge.width
  rw [aWidth] at aCanonical aEdge aFlat
  let A := columnSum a K
  have aAd : Admissible K A :=
    NormalizationBridge.canonical_admissible _ _ _ aCanonical
  have aCell0 := actual_flat_cell A K 0 2 aAd (by omega) aFlat
    ((aEdge.columns 0 (by omega)).trans head)
  have aCell1 := actual_flat_cell A K 1 16 aAd (by omega) aFlat
    ((aEdge.columns 1 (by omega)).trans second)
  have aCell2 := actual_flat_cell A K 2 7 aAd (by omega) aFlat
    ((aEdge.columns 2 (by omega)).trans third)
  have aInitial : carry A 0=0 := rfl
  rcases aCell0 with ⟨aA0,_aL0,_aH0,_aLN0,aHN0,aO0,aR0,aE0⟩
  rcases aCell1 with ⟨aA1,_aL1,_aH1,_aLN1,aHN1,aO1,aR1,aE1⟩
  rcases aCell2 with ⟨aA2,_aL2,_aH2,_aLN2,aHN2,aO2,aR2,aE2⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,aInitial] at aO0 aR0 aE0
  have aHead : A 0=1 ∧ carry A 1=0 ∧ carry A (K-1)=0 := by omega
  have aSecond : A 1=8 ∧ carry A 2=0 ∧ carry A (K-2)=0 := by omega
  have aThird : A 2=3 := by omega
  have lower :=
    ((P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      (s-1) a K aCanonical aHead.1).2.2.2 (by change 0<A 1; omega)).1
  change A 1≤A 2+2 at lower
  omega

theorem actual_nine_nine_thirteen_high_fourth_fifth
    (s K sigma : Nat) (v : Nat → Nat) (time : 6≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 4≤K)
    (head : columnSum v K 0=9) (second : columnSum v K 1=9)
    (third : columnSum v K 2=13)
    (sigmaBound : sigma≤1) (fourth : columnSum v K 3=11+sigma) :
    7≤K ∧ columnSum v K 4+9*sigma=18 := by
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
        Q 3=15 ∧ carry Q 4=1 ∧ carry Q (K-4)=sigma) ∨
      (Q 1=14 ∧ carry Q 2=1 ∧ carry Q (K-3)=0 ∧
        Q 3=5 ∧ carry Q 4=0 ∧ carry Q (K-4)=sigma) := by omega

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
        R 3=7 ∧ carry R 4=0 ∧ carry R (K-4)=0) ∨
      (R 1=7 ∧ carry R 2=0 ∧ carry R (K-2)=0 ∧
        R 2=8 ∧ carry R 3=0 ∧ carry R (K-3)=0 ∧
        R 3=2 ∧ carry R 4=0 ∧ carry R (K-4)=1) := by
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
    have fourthState : A 3=3 := by omega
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
      have thirdState :
          A 2=12 ∧ carry A 3=1 ∧ carry A (M-2)=1 ∧
          extended A M (M-3)=2 ∧ carry A (M-3)=0 ∧
          A 3=9 ∧ carry A 4=1 ∧ carry A (M-4)=0 := by
        rcases secondModes with low | high <;> omega
      rcases thirdState with ⟨aThird,aOrd3,aRef2,aDelay3,aRef3,aFourth,aOrd4,aRef4⟩
      have aSecond : A 1=5 := by
        rcases secondModes with low | high
        · exact low.1
        · exact False.elim (actual_eleven_fourteen_twelve_excluded
            (s-3) M a (by omega) aCanonical (by omega) first.1 high.1 aThird)
      have aRoom : 5≤M := by
        by_cases narrow : M=4
        · have symmetry := aAdM.2.2.2.1 1 (by omega)
          rw [show M-1-1=2 by omega] at symmetry
          omega
        · omega
      have aDelay4 : extended A M (M-4)=9 := by omega
      obtain ⟨b,L,bCanonical,bEdge⟩ :=
        actual_canonical_previous (s-3) M a (by omega) aCanonical
      have bClock : (s-3)-1=s-4 := by omega
      rw [bClock] at bCanonical
      have bAdJ : Admissible L (columnSum b L) :=
        NormalizationBridge.canonical_admissible _ _ _ bCanonical
      have bFlat : carry (columnSum b L) L=0 := by
        by_cases flat : carry (columnSum b L) L=0
        · exact flat
        · let B := columnSum b L
          have bounded := bEdge.carry_bounds L (Nat.le_refl _)
          have grow : carry B L=1 := by omega
          have width : L+1=M := by
            simpa only [nextWidth,flat,if_false] using bEdge.width
          have cell0 := actual_grow_cell B L 0 11 bAdJ (by omega) grow
            ((bEdge.columns 0 (by omega)).trans first.1)
          have initial : carry B 0=0 := rfl
          have terminal : extended B L L=1 := by
            simp only [extended,Nat.lt_irrefl,if_false,grow]
          rcases cell0 with ⟨a0,_l0,_h0,_ln0,h1,o0,r0,d0,e0⟩
          simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
          omega
      have bWidth : L=M := by
        simpa only [nextWidth,bFlat,if_true] using bEdge.width
      rw [bWidth] at bCanonical bEdge bFlat
      let B := columnSum b M
      have bAd : Admissible M B :=
        NormalizationBridge.canonical_admissible _ _ _ bCanonical
      have bCell0 := actual_flat_cell B M 0 11 bAd (by omega) bFlat
        ((bEdge.columns 0 (by omega)).trans first.1)
      have bCell1 := actual_flat_cell B M 1 5 bAd (by omega) bFlat
        ((bEdge.columns 1 (by omega)).trans aSecond)
      have bCell2 := actual_flat_cell B M 2 12 bAd (by omega) bFlat
        ((bEdge.columns 2 (by omega)).trans aThird)
      have bInitial : carry B 0=0 := rfl
      rcases bCell0 with ⟨bA0,_aL0,_aH0,_aLN0,bHN0,bO0,bR0,bE0⟩
      rcases bCell1 with ⟨bA1,_aL1,_aH1,_aLN1,bHN1,bO1,bR1,bE1⟩
      rcases bCell2 with ⟨bA2,_aL2,_aH2,_aLN2,bHN2,bO2,bR2,bE2⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,bInitial] at bO0 bR0 bE0
      have bHead : B 0=5 ∧ carry B 1=0 ∧ carry B (M-1)=1 := by omega
      have bSecond : B 1=12 ∧ carry B 2=1 ∧ carry B (M-2)=1 := by omega
      have bThird : B 2=15 := by omega
      have bFourthCell := actual_flat_cell B M 3 9 bAd (by omega) bFlat
        ((bEdge.columns 3 (by omega)).trans aFourth)
      rcases bFourthCell with ⟨bA3,_bL3,_bH3,_bL4,bH4,bO3,bR3,bE3⟩
      have bThirdPorts : carry B 3=1 ∧ carry B (M-3)=1 := by omega
      have bFourth : B 3=14 ∧ carry B 4=1 ∧ carry B (M-4)=0 := by omega
      obtain ⟨c,N,cCanonical,cEdge⟩ :=
        actual_canonical_previous (s-4) M b (by omega) bCanonical
      have cClock : (s-4)-1=s-5 := by omega
      rw [cClock] at cCanonical
      have cAdN : Admissible N (columnSum c N) :=
        NormalizationBridge.canonical_admissible _ _ _ cCanonical
      have cNonzero : carry (columnSum c N) N≠0 := by
        intro cFlat
        have cWidth : N=M := by
          simpa only [nextWidth,cFlat,if_true] using cEdge.width
        rw [cWidth] at cCanonical cEdge cFlat
        let C := columnSum c M
        have cAd : Admissible M C :=
          NormalizationBridge.canonical_admissible _ _ _ cCanonical
        have zero := actual_flat_cell C M 0 5 cAd (by omega) cFlat
          ((cEdge.columns 0 (by omega)).trans bHead.1)
        have one := actual_flat_cell C M 1 12 cAd (by omega) cFlat
          ((cEdge.columns 1 (by omega)).trans bSecond.1)
        have two := actual_flat_cell C M 2 15 cAd (by omega) cFlat
          ((cEdge.columns 2 (by omega)).trans bThird)
        have initial : carry C 0=0 := rfl
        rcases zero with ⟨c0,_cl0,_ch0,_cl1,ch1,co0,cr0,ce0⟩
        rcases one with ⟨c1,_cl1b,_ch1b,_cl2,ch2,co1,cr1,ce1⟩
        rcases two with ⟨c2,_cl2b,_ch2b,_cl3,ch3,co2,cr2,ce2⟩
        simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at co0 cr0 ce0
        have cHead : C 0=2 ∧ carry C 1=0 ∧ carry C (M-1)=1 := by omega
        have cSecond : C 1=16 ∧ carry C 2=1 ∧ carry C (M-2)=0 := by omega
        have cThird : C 2=7 := by omega
        exact actual_two_sixteen_seven_excluded (s-5) M c (by omega)
          cCanonical (by omega) cHead.1 cSecond.1 cThird
      let C := columnSum c N
      have cBound := cEdge.carry_bounds N (Nat.le_refl _)
      have cGrow : carry C N=1 := by omega
      have cWidth : N+1=M := by
        simpa only [nextWidth,cNonzero,if_false] using cEdge.width
      have cCell0 := actual_grow_cell C N 0 5 cAdN (by omega) cGrow
        ((cEdge.columns 0 (by omega)).trans bHead.1)
      have cCell1 := actual_grow_cell C N 1 12 cAdN (by omega) cGrow
        ((cEdge.columns 1 (by omega)).trans bSecond.1)
      have cCell2 := actual_grow_cell C N 2 15 cAdN (by omega) cGrow
        ((cEdge.columns 2 (by omega)).trans bThird)
      have cInitial : carry C 0=0 := rfl
      have cTerminal : extended C N N=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,cGrow]
      rcases cCell0 with ⟨cA0,_cL0,_cH0,_cLN0,cHN0,cO0,cR0,cD0,cE0⟩
      rcases cCell1 with ⟨cA1,_cL1,_cH1,_cLN1,cHN1,cO1,cR1,cD1,cE1⟩
      rcases cCell2 with ⟨cA2,_cL2,_cH2,_cLN2,cHN2,cO2,cR2,cD2,cE2⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,cInitial] at cO0 cR0 cD0 cE0
      have cFirst : C 0=14 ∧ carry C 1=1 ∧
          extended C N (N-1)=4+carry C (N-1) := by omega
      have cSecondModes :
          (C 1=7 ∧ carry C 2=0 ∧ carry C (N-1)=0 ∧
            extended C N (N-2)=7+carry C (N-2)) ∨
          (C 1=16 ∧ carry C 2=1 ∧ carry C (N-1)=1 ∧
            extended C N (N-2)=6+carry C (N-2)) := by omega
      have cThirdPorts :
          C 2=8+9*carry C (N-2) ∧ carry C 3=carry C (N-2) ∧
          extended C N (N-3)+carry C (N-2)=8+carry C (N-3) := by
        rcases cSecondModes with low | high <;> omega
      have cRoom : 5≤N := by
        by_cases narrow : N=4
        · have symmetry := cAdN.2.2.2.1 1 (by omega)
          rw [show N-1-1=2 by omega] at symmetry
          rcases cSecondModes with low | high <;> omega
        · omega
      obtain ⟨_cFourth,_cOrd4,_cDelay4,_cLower,bFifth,bRef5,aFifth⟩ :=
        same_growing_flat_fifth_join N M C B A cWidth cRoom
          cAdN bAd aAdM cGrow bFlat cEdge.columns bEdge.columns
          cThirdPorts.1 cThirdPorts.2.1 cThirdPorts.2.2
          bFourth.1 bFourth.2.1 bFourth.2.2 aRef4
      have aFifthCell := actual_grow_cell A M 4 (R 4) aAdM (by omega) grow
        (aEdge.columns 4 (by omega))
      have rFifthCell := actual_flat_cell R K 4 (Q 4) rAd (by omega) rFlat
        (rEdge.columns 4 (by omega))
      have qFifthCell := actual_flat_cell Q K 4 (V 4) qAd (by omega) qFlat
        (qEdge.columns 4 (by omega))
      rcases aFifthCell with ⟨_af,_al,_ah,_aln,_ahn,_ao,_ar,_ad,ae⟩
      rcases rFifthCell with ⟨_rf,_rl,_rh,_rln,rhn,_ro,rr,re⟩
      rcases qFifthCell with ⟨_qf,_ql,_qh,_qln,qhn,_qo,qr,qe⟩
      have rFifthPorts : R 4=9 ∧ carry R (K-5)=1 ∧ Q 4=9 := by omega
      have qFourthPorts : carry Q 4=0 ∧ carry Q (K-4)=sigma := by
        rcases qModes with nine | fourteen <;> omega
      refine ⟨by omega,?_⟩
      change V 4+9*sigma=18
      omega

theorem same_sixteen_ten_sixteen_fifth
    (s K : Nat) (v : Nat → Nat) (epsilon sigma : Nat)
    (time : 12≤s) (canonical : Canonical (orbit 196 s) v K)
    (epsilonBound : epsilon≤1)
    (held : SixteenTenSixteenHighCarryAt s K v epsilon sigma) :
    SixteenTenSixteenHighCarryAt s K v epsilon sigma ∧
    epsilon=1 ∧ sigma=1 ∧ columnSum v K 4=18 ∧
      carry (columnSum v K) (K-4)=1 := by
  have whole := held
  dsimp only [SixteenTenSixteenHighCarryAt] at held
  obtain ⟨_previous,d,e,f,g,h,o,M,J,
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
    port69,
    oRefThree,oFourth,oOrdFourth⟩ := held
  let V := columnSum v K
  have vAd : Admissible K V :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  let D := columnSum d K
  have dAd : Admissible K D :=
    NormalizationBridge.canonical_admissible _ _ _ port1
  let E := columnSum e K
  have eAd : Admissible K E :=
    NormalizationBridge.canonical_admissible _ _ _ port10
  let F := columnSum f K
  have fAd : Admissible K F :=
    NormalizationBridge.canonical_admissible _ _ _ port19
  let G := columnSum g K
  have gAd : Admissible K G :=
    NormalizationBridge.canonical_admissible _ _ _ port28
  let H := columnSum h M
  have hAd : Admissible M H :=
    NormalizationBridge.canonical_admissible _ _ _ port39
  let O := columnSum o J
  have oAd : Admissible J O :=
    NormalizationBridge.canonical_admissible _ _ _ port52
  have sigmaBound : sigma≤1 := by omega
  obtain ⟨oRoom,oFifth⟩ :=
    actual_nine_nine_thirteen_high_fourth_fifth (s-6) J sigma o
      (by omega) port52 port55 port57 port61 port65 sigmaBound oFourth
  change O 4+9*sigma=18 at oFifth
  have o3Cell := actual_grow_cell O J 3 (H 3) oAd (by omega) port56
    (port53.columns 3 (by omega))
  rcases o3Cell with ⟨o3A,o3L,o3H,o3LN,o3HN,o3Ord,o3Ref,o3Delay,o3Out⟩
  have o4Cell := actual_grow_cell O J 4 (H 4) oAd (by omega) port56
    (port53.columns 4 (by omega))
  rcases o4Cell with ⟨o4A,o4L,o4H,o4LN,o4HN,o4Ord,o4Ref,o4Delay,o4Out⟩
  have h3Cell := actual_grow_cell H M 3 (G 3) hAd (by omega) port42
    (port40.columns 3 (by omega))
  rcases h3Cell with ⟨h3A,h3L,h3H,h3LN,h3HN,h3Ord,h3Ref,h3Delay,h3Out⟩
  have h4Cell := actual_grow_cell H M 4 (G 4) hAd (by omega) port42
    (port40.columns 4 (by omega))
  rcases h4Cell with ⟨h4A,h4L,h4H,h4LN,h4HN,h4Ord,h4Ref,h4Delay,h4Out⟩
  have g4Cell := actual_flat_cell G K 4 (F 4) gAd (by omega) port30
    (port29.columns 4 (by omega))
  rcases g4Cell with ⟨g4A,g4L,g4H,g4LN,g4HN,g4Ord,g4Ref,g4Out⟩
  have f3Cell := actual_flat_cell F K 3 (E 3) fAd (by omega) port21
    (port20.columns 3 (by omega))
  rcases f3Cell with ⟨f3A,f3L,f3H,f3LN,f3HN,f3Ord,f3Ref,f3Out⟩
  have f4Cell := actual_flat_cell F K 4 (E 4) fAd (by omega) port21
    (port20.columns 4 (by omega))
  rcases f4Cell with ⟨f4A,f4L,f4H,f4LN,f4HN,f4Ord,f4Ref,f4Out⟩
  have e3Cell := actual_flat_cell E K 3 (D 3) eAd (by omega) port12
    (port11.columns 3 (by omega))
  rcases e3Cell with ⟨e3A,e3L,e3H,e3LN,e3HN,e3Ord,e3Ref,e3Out⟩
  have e4Cell := actual_flat_cell E K 4 (D 4) eAd (by omega) port12
    (port11.columns 4 (by omega))
  rcases e4Cell with ⟨e4A,e4L,e4H,e4LN,e4HN,e4Ord,e4Ref,e4Out⟩
  have d3Cell := actual_flat_cell D K 3 (V 3) dAd (by omega) port3
    (port2.columns 3 (by omega))
  rcases d3Cell with ⟨d3A,d3L,d3H,d3LN,d3HN,d3Ord,d3Ref,d3Out⟩
  have d4Cell := actual_flat_cell D K 4 (V 4) dAd (by omega) port3
    (port2.columns 4 (by omega))
  rcases d4Cell with ⟨d4A,d4L,d4H,d4LN,d4HN,d4Ord,d4Ref,d4Out⟩
  have fOrdFourth : carry F 4=0 := by omega
  have eOrdFourth : carry E 4=0 := by omega
  have dOrdFourth : carry D 4=0 := by omega
  have fRefFourth : carry F (K-4)=epsilon := by omega
  have sigmaNonzero : sigma≠0 := by
    intro zero
    have oFifthValue : O 4=18 := by omega
    have oRefFourth : carry O (J-4)=1 := by omega
    have hFifthValue : H 4=11 := by omega
    have hRefFourth : carry H (M-4)=1 := by omega
    have gFifthValue : G 4=8 := by omega
    omega
  have sigmaOne : sigma=1 := by omega
  have middleFifth :
      O 4=9 ∧ carry O (J-4)=0 ∧ H 4=2 ∧
      carry H (M-4)=0 ∧ G 4=9 ∧ carry G (K-5)=0 ∧ F 4=9 := by omega
  have epsilonNonzero : epsilon≠0 := by
    intro zero
    have eFifthValue : E 4=18 := by omega
    have eRefFourth : carry E (K-4)=0 := by omega
    omega
  have epsilonOne : epsilon=1 := by omega
  have finalFifth :
      carry F (K-5)=1 ∧ E 4=9 ∧ carry E (K-4)=1 ∧
      carry E (K-5)=1 ∧ D 4=9 ∧ carry D (K-4)=0 ∧
      carry D (K-5)=0 ∧ V 4=18 := by omega
  have vCuts := folded_carry_transition V K 4 (by omega) vAd.2.2.2.1
  have index : K-1-4=K-5 := by omega
  rw [index] at vCuts
  have vRefFifth := carry_bounded V K vAd.2.2.1 (K-5) (by omega)
  have vRefFourth : carry V (K-4)=1 := by omega
  exact ⟨whole,epsilonOne,sigmaOne,finalFifth.2.2.2.2.2.2.2,vRefFourth⟩

theorem same_sixteen_seventeen_nine_high_carry_excluded
    (s : Nat) (time : 14≤s)
    (held : SixteenSeventeenNineHighCarryAt s)
    (originalReflectedThird :
      carry (ActualColumns s) (ActualWidth s-3)=0) : False := by
  dsimp only [SixteenSeventeenNineHighCarryAt] at held
  obtain ⟨_previous,v,w,x,J,canonical,columns,wCanonical,wEdge,wFlat,wHead,wSecond,
    xCanonical,xEdge,xModes,xWidth,xGrow,xHead,xSecond,aRoom,cRoom,
    wThird,wOrdThree,wRefThree,wRefFour,wFourth,cThird,cOrdThree,
    cRefTwo,cFourth,cOrdFour,chain⟩ := held
  let K := ActualWidth s
  let V := columnSum v K
  let W := columnSum w K
  let C := columnSum x J
  have vAd : Admissible K V :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ wCanonical
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ xCanonical
  have fifthRoom : 5≤J := by
    by_cases narrow : J=4
    · have symmetry := cAd.2.2.2.1 1 (by omega)
      rw [show J-1-1=2 by omega] at symmetry
      omega
    · omega
  have epsilonBound := wEdge.carry_bounds 4 (by omega)
  obtain ⟨_whole,epsilonOne,sigmaOne,cFifth,cRefFourth⟩ :=
    same_sixteen_ten_sixteen_fifth (s-2) J x
      (carry W 4) (carry C (J-3)) (by omega) xCanonical epsilonBound chain
  have cFourthCell := actual_grow_cell C J 3 (W 3) cAd (by omega) xGrow
    (xEdge.columns 3 (by omega))
  have cFifthCell := actual_grow_cell C J 4 (W 4) cAd (by omega) xGrow
    (xEdge.columns 4 (by omega))
  have wFourthCell := actual_flat_cell W K 3 (V 3) wAd (by omega) wFlat
    (wEdge.columns 3 (by omega))
  have wFifthCell := actual_flat_cell W K 4 (V 4) wAd (by omega) wFlat
    (wEdge.columns 4 (by omega))
  rcases cFourthCell with ⟨_c3a,_c3l,_c3h,_c3ln,_c3hn,_c3o,_c3r,c3d,_c3e⟩
  rcases cFifthCell with ⟨_c4a,_c4l,_c4h,_c4ln,_c4hn,_c4o,_c4r,_c4d,c4e⟩
  rcases wFourthCell with ⟨_w3a,_w3l,_w3h,_w3ln,_w3hn,_w3o,_w3r,w3e⟩
  rcases wFifthCell with ⟨_w4a,_w4l,_w4h,_w4ln,w4hn,_w4o,_w4r,w4e⟩
  have cFourthValue : C 3=16 := by omega
  have wFourthValue : W 3=14 := by
    rcases wFourth with low | high <;> omega
  have wFifthValue : W 4=16 := by omega
  have vFourthValue : V 3=9 := by omega
  have vFifthLower : 13≤V 4 := by omega
  have sameCarry := carry_congr_upto V (ActualColumns s) K columns
  have vRefThird : carry V (K-3)=0 :=
    (sameCarry (K-3) (by omega)).trans originalReflectedThird
  have vFourthCuts := folded_carry_transition V K 3 (by omega) vAd.2.2.2.1
  have vFifthCuts := folded_carry_transition V K 4 (by omega) vAd.2.2.2.1
  rw [show K-1-3=K-4 by omega] at vFourthCuts
  rw [show K-1-4=K-5 by omega] at vFifthCuts
  have vRefFourth : carry V (K-4)=0 := by omega
  omega

def TwoSevenSevenBetaZeroAt (r : Nat) : Prop :=
  TwoSevenSevenHighCarryAt r ∧
  carry (ActualColumns (r-1)) (ActualWidth (r-1)-2)=0

theorem same_two_seven_seven_beta_zero
    (r : Nat) (time : 17≤r) (held : TwoSevenSevenHighCarryAt r) :
    TwoSevenSevenBetaZeroAt r := by
  have fourteen : TwoSevenSevenFourteenAt r := held.1.1.1
  have originalModes := fourteen.1.1
  obtain ⟨_rRoom,_sRoom,_sWidth,_sAd,_sGrow,_sMap,_sHead,_sOrdOne,
    _alphaBound,betaBound,_etaBound,_oldSecond,_sOrdTwo,_sOrdThree,
    _sOrdFour,_delayOne,_delayTwo,_refFour,_delayFour,_modes⟩ := originalModes
  have notOne :
      carry (ActualColumns (r-1)) (ActualWidth (r-1)-2)≠1 := by
    intro one
    obtain ⟨_second,source⟩ := held.2 one
    have fourth := fourteen.2.2.1
    dsimp only [GrowingFourteenFourthAt] at fourth
    obtain ⟨_eta,_ordinary,_balance,_low,high⟩ := fourth
    obtain ⟨_delta,originalReflectedThird,_kappa,_third,_fourth,
      _ordinaryFourth,_tFourth,_sFourth,_rFourth⟩ := high one
    exact same_sixteen_seventeen_nine_high_carry_excluded
      (r-3) (by omega) source originalReflectedThird
  exact ⟨held,by omega⟩

def EightZeroFourBetaZeroPortsAt (u : Nat) : Prop :=
  EightZeroFourHighCarryPortsAt u ∧
  (ActualColumns (u-16) 1=14 → TwoSevenSevenBetaZeroAt (u-17))

def FourteenEightZeroFourBetaZeroAt (u : Nat) : Prop :=
  FourteenEightZeroFourHighCarryAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFourBetaZeroPortsAt u)

theorem same_growing_fourteen_eight_zero_four_beta_zero
    (u : Nat) (time : 34≤u) (held : FourteenEightZeroFourHighCarryAt u) :
    FourteenEightZeroFourBetaZeroAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero
  have ports := held.2 secondOne supplied epsilonZero
  refine ⟨ports,?_⟩
  intro qFourteen
  exact same_two_seven_seven_beta_zero (u-17) (by omega) (ports.2 qFourteen)

def SuppliedEightZeroFourBetaZeroAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenEightZeroFourBetaZeroAt (b-3))

theorem same_supplied_eight_zero_four_beta_zero
    (t : Nat) (time : 110≤t) (previous : SuppliedEightZeroFourHighCarryAt t) :
    SuppliedEightZeroFourBetaZeroAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 34≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_eight_zero_four_beta_zero (b-3) earlierRoom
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

theorem same_supplied_k2_1191_zero_eight_zero_four_beta_zero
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
    ((((((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedEightZeroFourSixteenAt t) ∧ SuppliedEightZeroFourTenIncomingAt t) ∧ SuppliedEightZeroFourHighCarryAt t) ∧ SuppliedEightZeroFourBetaZeroAt t := by
  have whole := same_supplied_k2_1191_zero_eight_zero_four_high_carry
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_eight_zero_four_beta_zero t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHighExcluded
