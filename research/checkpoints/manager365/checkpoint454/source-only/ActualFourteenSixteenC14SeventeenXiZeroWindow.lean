import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEarlierOneExcluded

/- SOURCE_ONLY_UNCOMPILED.
The SAME xi0 growing edge and supplied C14 cells determine a correlated
source-index4/5 relation. Both source3/12 modes and every neutral9 carry
remain explicit. The complete fifteen-input parent, including earlier
P(u-15) index4!=1, remains first. No c74 window premise is introduced. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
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
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenZero
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenOlderOne
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenOlderOne
open Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth
open Direct196Nongrowth.ActualFourteenSixteenC14Ports
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEighteenExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000


open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenFifthExcluded



open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenHighRange

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEarlierOneExcluded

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

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_representation (t : Nat) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 t) e (ActualWidth t) ∧
      (∀ i, i < ActualWidth t →
        columnSum e (ActualWidth t) i = ActualColumns t i) := by
  exact iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t
    seed_canonical (fun _ _ => rfl)

private theorem actual_column_alignment
    (s K : Nat) (v : Nat → Nat)
    (canonical : Canonical (orbit 196 s) v K) :
    K=ActualWidth s ∧
      ∀ j, j<K → columnSum v K j=ActualColumns s j := by
  obtain ⟨e,represented,columns⟩ := actual_representation s
  have same := SevenColumnKernel.PalindromeBridge.canonical_unique canonical represented
  refine ⟨same.1,?_⟩
  intro j room
  have reflectedRoom : K-1-j<K := by omega
  calc
    columnSum v K j=columnSum e K j := by
      simp only [columnSum,reflected]
      rw [same.2 j room,same.2 (K-1-j) reflectedRoom]
    _=columnSum e (ActualWidth s) j := by rw [same.1]
    _=ActualColumns s j := columns j (by omega)

def C14XiZeroSourcePortsAt (K J : Nat) (A W C : Nat → Nat) : Prop :=
  let epsilon := carry C (J-4)
  let eta := carry C (J-5)
  let zeta := carry C (J-6)
  let tau := carry W (K-6)
  7≤J ∧ (C 3=3 ∨ C 3=12) ∧ (A 4=0 ∨ A 4=1 ∨ A 4=9) ∧
  epsilon≤1 ∧ eta≤1 ∧ zeta≤1 ∧ tau≤1 ∧ C 5≤18 ∧
  ((A 4≤1 ∧ W 4=10 ∧ carry W 5=1 ∧
      carry W (K-5)=A 4 ∧ C 4=7+9*epsilon ∧
      carry C 5=epsilon ∧ extended C J (J-5)+epsilon=7+eta) ∨
   (A 4=9 ∧ W 4=9 ∧ carry W 5=0 ∧
      carry W (K-5)=1 ∧ C 4=6+9*epsilon ∧
      carry C 5=epsilon ∧ extended C J (J-5)+epsilon=6+eta)) ∧
  eta=(C 5+zeta)/10 ∧ carry C 6=(C 5+epsilon)/10 ∧
  extended C J (J-6)=(C 5+zeta)%10 ∧
  W 5+10*carry C 6=C 5+6+carry W 5+eta ∧
  carry W (K-5)=(W 5+tau)/10 ∧
  carry W 6=(W 5+carry W 5)/10 ∧
  A 5+10*(carry W 6+carry W (K-5))=2*W 5+carry W 5+tau ∧
  (A 4=0 → (C 5≤2 ∨ (9≤C 5 ∧ C 5≤11)) ∧
    (C 5=9 → epsilon=1)) ∧
  (A 4=1 → 2≤C 5 ∧ C 5≠10 ∧ (C 5=9 → epsilon=0)) ∧
  (A 4=9 → 3≤C 5 ∧ C 5≠10 ∧ C 5≠11 ∧
    (C 5=9 → epsilon=0)) ∧
  C 4≠9 ∧ C 4≠18

theorem same_c14_xi_zero_source_ports
    (s K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows s K J v w c)
    (fifth : C14FourthFifthAt K J
      (columnSum v K) (columnSum w K) (columnSum c J))
    (seventeen : columnSum v K 3=17)
    (targetModes : columnSum v K 4=0 ∨ columnSum v K 4=1 ∨
      columnSum v K 4=9) :
    (C14SuppliedRows s K J v w c ∧
      C14FourthFifthAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧
    C14XiZeroSourcePortsAt K J (columnSum v K) (columnSum w K) (columnSum c J) := by
  let A := columnSum v K
  let W := columnSum w K
  let C := columnSum c J
  let epsilon := carry C (J-4)
  let eta := carry C (J-5)
  let zeta := carry C (J-6)
  let tau := carry W (K-6)
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ rows.cCanonical
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ rows.wCanonical
  have room := fifth.sourceRoom
  have width := rows.width
  have epsilonBit := carry_bounded C J cAd.2.2.1 (J-4) (by omega)
  have etaBit := carry_bounded C J cAd.2.2.1 (J-5) (by omega)
  have zetaBit := carry_bounded C J cAd.2.2.1 (J-6) (by omega)
  have tauBit := carry_bounded W K wAd.2.2.1 (K-6) (by omega)
  have wNextBit := carry_bounded W K wAd.2.2.1 (K-5) (by omega)
  have cFifthBound := cAd.2.2.1 4 (by omega)
  have wFifthBound := wAd.2.2.1 4 (by omega)
  change epsilon≤1 at epsilonBit
  change eta≤1 at etaBit
  change zeta≤1 at zetaBit
  change tau≤1 at tauBit
  change A 3=17 at seventeen
  change A 4=0 ∨ A 4=1 ∨ A 4=9 at targetModes
  have modes := fifth.fourthModes
  dsimp only [C14FourthModes] at modes
  have retained : (C 3=3 ∨ C 3=12) ∧ W 3=8 ∧
      carry W (K-4)=1 ∧ extended C J (J-4)≤4 := by
    rcases modes with eight | low | high | eighteenLow | eighteenHigh <;> omega
  have sourceCell := fifth.sourceFifth
  have middleCell := fifth.middleFifth
  change carry C 5=(C 4+carry C 4)/10 ∧
    epsilon=(C 4+eta)/10 ∧
    extended C J (J-5)=(C 4+eta)%10 ∧
    W 4=(C 4+carry C 4)%10+extended C J (J-4) at sourceCell
  change carry W 5=W 4/10 ∧
    carry W (K-4)=(W 4+carry W (K-5))/10 ∧
    A 4=W 4%10+(W 4+carry W (K-5))%10 at middleCell
  have wUpper : W 4≤13 := by omega
  have paired :
      (A 4≤1 ∧ W 4=10 ∧ carry W 5=1 ∧
        carry W (K-5)=A 4 ∧ C 4=7+9*epsilon ∧
        carry C 5=epsilon ∧ extended C J (J-5)+epsilon=7+eta) ∨
      (A 4=9 ∧ W 4=9 ∧ carry W 5=0 ∧
        carry W (K-5)=1 ∧ C 4=6+9*epsilon ∧
        carry C 5=epsilon ∧ extended C J (J-5)+epsilon=6+eta) := by
    by_cases nine : A 4=9
    · right
      have middle : W 4=9 ∧ carry W 5=0 ∧ carry W (K-5)=1 := by omega
      rcases modes with eight | low | high | eighteenLow | eighteenHigh <;> omega
    · left
      have lowTarget : A 4≤1 := by rcases targetModes with zero | one | nine <;> omega
      have middle : W 4=10 ∧ carry W 5=1 ∧ carry W (K-5)=A 4 := by omega
      rcases modes with eight | low | high | eighteenLow | eighteenHigh <;> omega
  /- The source-domain requirements are J>5 and K>5 separately.
     SameIncomingDigits.columns uses the target domain K>5. -/
  have cSix := actual_grow_cell C J 5 (W 5) cAd
    (by omega) rows.cGrow (rows.cMap.columns 5 (by omega))
  have wSix := actual_flat_cell W K 5 (A 5) wAd
    (by omega) rows.wFlat (rows.wMap.columns 5 (by omega))
  rcases cSix with ⟨cBound,_cLo,_cHi,_cLoNext,_cHiNext,
    cOrd,cRef,cDelay,cEmit⟩
  rcases wSix with ⟨_wBound,_wLo,_wHi,_wLoNext,_wHiNext,
    wOrd,wRef,wEmit⟩
  have ordinary : carry C 5=epsilon := by
    rcases paired with low | nine <;> omega
  have delaySum : extended C J (J-5)+epsilon=6+carry W 5+eta := by
    rcases paired with low | nine <;> omega
  have reflected : eta=(C 5+zeta)/10 := by omega
  have lowNext : carry C 6=(C 5+epsilon)/10 := by omega
  have delayed : extended C J (J-6)=(C 5+zeta)%10 := by omega
  have joined : W 5+10*carry C 6=C 5+6+carry W 5+eta := by omega
  have wReflected : carry W (K-5)=(W 5+tau)/10 := by omega
  have wOrdinary : carry W 6=(W 5+carry W 5)/10 := by omega
  have aJoined :
      A 5+10*(carry W 6+carry W (K-5))=2*W 5+carry W 5+tau := by omega
  /- These are quotient ranges, with C5=9 retained separately.
     Neither ordinary nor reflected neutral9 is discarded. -/
  have zeroRange : A 4=0 →
      (C 5≤2 ∨ (9≤C 5 ∧ C 5≤11)) ∧ (C 5=9 → epsilon=1) := by
    intro zero
    have middle : carry W 5=1 ∧ carry W (K-5)=0 := by
      rcases paired with low | nine <;> omega
    constructor
    · omega
    · intro neutral
      omega
  have oneRange : A 4=1 →
      2≤C 5 ∧ C 5≠10 ∧ (C 5=9 → epsilon=0) := by
    intro one
    have middle : carry W 5=1 ∧ carry W (K-5)=1 := by
      rcases paired with low | nine <;> omega
    refine ⟨by omega,by omega,?_⟩
    intro neutral
    omega
  have nineRange : A 4=9 →
      3≤C 5 ∧ C 5≠10 ∧ C 5≠11 ∧ (C 5=9 → epsilon=0) := by
    intro nine
    have middle : carry W 5=0 ∧ carry W (K-5)=1 := by
      rcases paired with low | high <;> omega
    refine ⟨by omega,by omega,by omega,?_⟩
    intro neutral
    omega
  have notNine : C 4≠9 := by rcases paired with low | nine <;> omega
  have notEighteen : C 4≠18 := by rcases paired with low | nine <;> omega
  refine ⟨⟨rows,fifth⟩,?_⟩
  change C14XiZeroSourcePortsAt K J A W C
  dsimp only [C14XiZeroSourcePortsAt]
  exact ⟨room,retained.1,targetModes,epsilonBit,etaBit,zetaBit,tauBit,cBound,
    paired,reflected,lowNext,delayed,joined,wReflected,wOrdinary,aJoined,
    zeroRange,oneRange,nineRange,notNine,notEighteen⟩

theorem same_original_c14_seventeen_xi_zero_target_modes
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c) :
    columnSum v K 3=17 ∧
      (columnSum v K 4=0 ∨ columnSum v K 4=1 ∨ columnSum v K 4=9) := by
  clear zero
  let A := ActualColumns (u-20)
  let T := ActualColumns (u-19)
  let S := ActualColumns (u-18)
  let L := ActualWidth (u-20)
  let M := ActualWidth (u-18)
  have sameSeventeen : ActualColumns (u-20) 3=17 := by
    simpa only [Nat.sub_sub] using seventeen
  have bounded := same_actual_c14_seventeen_fifth_le_nine
    (u-20) K J v w c rows sameSeventeen
  have aligned := actual_column_alignment (u-20) K v rows.aCanonical
  have width : K=L := bounded.2.1
  have sourceRoom := bounded.1.2.sourceRoom
  have targetWidth := rows.width
  have aRoom : 8≤L := by omega
  have aUpper : A 4≤9 := bounded.2.2
  have aFourth : A 3=17 := sameSeventeen
  have canonicalThird : columnSum v K 3=A 3 := aligned.2 3 (by omega)
  have canonicalFourth : columnSum v K 4=A 4 := aligned.2 4 (by omega)
  have fourteen := (held.2 secondOne previous epsilonZero).2 alphaFourteen
  have ancestry := fourteen.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at ancestry
  simp only [Nat.sub_sub] at ancestry xiZero
  change carry T (M-4)=0 at xiZero
  obtain ⟨_mRoom,tWidth,_lRoom,lWidth,tAd,tFlat,tMap,_tHead,_tOrdOne,
    _tRefOne,_tSecond,_tOrdTwo,_tRefTwo,_tThird,_tOrdThree,_tRefThree,
    aAd,aGrow,aMap,_aHead,_aOrdOne,_epsilonBit,deltaBit,_zetaBit,
    _kappaBit,_xiBit,_aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,_aThird,
    _aOrdThree,_aDelayThree,_sFourth,_tOrdFour,_tRefFourth,_tFourth,
    aOrdFour,_aRefThree,aDelayFour⟩ := ancestry
  change L+1=M at lWidth
  change Admissible M T at tAd
  change carry T M=0 at tFlat
  change (∀ j, nextColumns T M j=S j) at tMap
  change Admissible L A at aAd
  change carry A L=1 at aGrow
  change (∀ j, nextColumns A L j=T j) at aMap
  change carry A (L-2)≤1 at deltaBit
  change carry A 4=(A 3+carry A (L-2))/10 at aOrdFour
  change extended A L (L-4)=(A 3+carry A (L-4))%10 at aDelayFour
  have ordinary : carry A 4=1 := by omega
  have aCell := actual_grow_cell A L 4 (T 4) aAd
    (by omega) aGrow (aMap 4)
  have tCell := actual_flat_cell T M 4 (S 4) tAd
    (by omega) tFlat (tMap 4)
  have aRefBit := aCell.hiBound
  have aNextBit := aCell.hiNextBound
  have aReflect := aCell.reflected
  have aEmit := aCell.emitted
  have tNextBit := tCell.hiNextBound
  have tReflect := tCell.reflected
  have delay : extended A L (L-4)=7+carry A (L-4) := by omega
  have tUpper : T 4≤9 := by omega
  /- A index4=9 is the true ordinary wrap; both reflected values
     remain, giving T index4=7 or8. -/
  have actualModes : A 4=0 ∨ A 4=1 ∨ A 4=9 := by omega
  exact ⟨by omega,by omega⟩

theorem same_supplied_c14_seventeen_xi_zero_source_ports
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c) :
    ((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
    C14HighForwardCutsAt u ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0 ∧
      (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
        carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=1 ∧
        ActualColumns (u-13) 3=4)) ∧
    (ActualColumns ((u-17)-3) 3=18 →
      carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=1 ∧
      ActualColumns (u-13) 3=4)) ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)) ∧ OlderFourFifthAt u) ∧ OlderSixthAt u) ∧
    (ActualColumns (u-7) 5=18 →
      carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)=0 →
      SeventeenD8LowAt u)) ∧
    ((C14SuppliedRows (u-20) K J v w c ∧
      C14FourthFifthAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧
      (ActualColumns (u-7) 5=18 →
        carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)=1))) ∧
    (ActualColumns (u-7) 5=18 →
      carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)=1 ∧
      (carry (ActualColumns (u-15)) (ActualWidth (u-15)-4)=1 →
        carry (ActualColumns (u-15)) (ActualWidth (u-15)-5)=1 ∧
        carry (ActualColumns (u-15)) 5=1 ∧
        carry (ActualColumns (u-15)) 6=1 ∧
        SeventeenElevenSeventeenAt u ∧
        C14SeventeenOneZeroAt K J
          (columnSum v K) (columnSum w K) (columnSum c J)))) ∧ ActualColumns (u-7) 5≠18) ∧ OlderSeventeenBoundsAt u) ∧ ActualColumns (u-7) 5≤16) ∧ ActualColumns (u-7) 5≤14) ∧ ActualColumns (u-15) 4≠1) ∧
    C14XiZeroSourcePortsAt K J (columnSum v K) (columnSum w K) (columnSum c J) := by
  have whole := same_supplied_c14_seventeen_earlier_one_excluded u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  have target := same_original_c14_seventeen_xi_zero_target_modes u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  have sameSeventeen : ActualColumns (u-20) 3=17 := by
    simpa only [Nat.sub_sub] using seventeen
  have supplied := same_actual_c14_seventeen_fifth_le_nine
    (u-20) K J v w c rows sameSeventeen
  have ports := same_c14_xi_zero_source_ports (u-20) K J v w c rows
    supplied.1.2 target.1 target.2
  exact ⟨whole,ports.2⟩

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow
