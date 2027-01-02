import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow
import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneExcluded

/- SOURCE_ONLY_UNCOMPILED.
The exported actual 16/10/14 predecessor history is applied once at the
SAME canonical C row. The C3=3 arm is excluded for all four C4 modes
6/7/15/16, with both H3=4/13 growing aliases retained. The entire original
fifteen-input xi0 result remains first; no earlier history is reconstructed.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroThreeExcluded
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

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneExcluded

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

theorem actual_sixteen_ten_fourteen_three_fifth_excluded
    (t K : Nat) (c : Nat → Nat)
    (canonical : Canonical (orbit 196 t) c K) (room : 7≤K)
    (head : columnSum c K 0=16) (second : columnSum c K 1=10)
    (third : columnSum c K 2=14) (fourth : columnSum c K 3=3)
    (fifth : columnSum c K 4=6 ∨ columnSum c K 4=7 ∨
      columnSum c K 4=15 ∨ columnSum c K 4=16) : False := by
  obtain ⟨d,e,f,g,h,L,_time,_sourceRoom,width,_cCanonical,
    dCanonical,eCanonical,fCanonical,gCanonical,hCanonical,
    dMap,eMap,fMap,gMap,hMap,dFlat,eFlat,fFlat,gFlat,hGrow,
    _dPrefix,_ePrefix,_fPrefix,_gPrefix,_hPrefix,
    dCuts,eCuts,fCuts,gCuts,_hInitial,hCut,hDelay⟩ :=
    actual_sixteen_ten_fourteen_predecessors t K c canonical room head second third
  let C := columnSum c K
  let D := columnSum d K
  let E := columnSum e K
  let F := columnSum f K
  let G := columnSum g K
  let H := columnSum h L
  have hRoom : 6≤L := by omega
  have dAd : Admissible K D :=
    NormalizationBridge.canonical_admissible _ _ _ dCanonical
  have eAd : Admissible K E :=
    NormalizationBridge.canonical_admissible _ _ _ eCanonical
  have fAd : Admissible K F :=
    NormalizationBridge.canonical_admissible _ _ _ fCanonical
  have gAd : Admissible K G :=
    NormalizationBridge.canonical_admissible _ _ _ gCanonical
  have hAd : Admissible L H :=
    NormalizationBridge.canonical_admissible _ _ _ hCanonical
  change C 3=3 at fourth
  change C 4=6 ∨ C 4=7 ∨ C 4=15 ∨ C 4=16 at fifth
  change carry D 3=0 ∧ carry D (K-3)=0 at dCuts
  change carry E 3=1 ∧ carry E (K-3)=1 at eCuts
  change carry F 3=0 ∧ carry F (K-3)=1 at fCuts
  change carry G 3=1 ∧ carry G (K-3)=0 at gCuts
  change carry H 3=0 at hCut
  change extended H L (L-3)=3+carry H (L-3) at hDelay
  /- Each flat source has width K. H has width L, with L+1=K.
     Both index3 and index4 source domains and the map target domains
     are supplied separately before their physical cells are used. -/
  have dFour := actual_flat_cell D K 3 (C 3) dAd
    (by omega) dFlat (dMap.columns 3 (by omega))
  have dFive := actual_flat_cell D K 4 (C 4) dAd
    (by omega) dFlat (dMap.columns 4 (by omega))
  have eFour := actual_flat_cell E K 3 (D 3) eAd
    (by omega) eFlat (eMap.columns 3 (by omega))
  have eFive := actual_flat_cell E K 4 (D 4) eAd
    (by omega) eFlat (eMap.columns 4 (by omega))
  have fFour := actual_flat_cell F K 3 (E 3) fAd
    (by omega) fFlat (fMap.columns 3 (by omega))
  have fFive := actual_flat_cell F K 4 (E 4) fAd
    (by omega) fFlat (fMap.columns 4 (by omega))
  have gFour := actual_flat_cell G K 3 (F 3) gAd
    (by omega) gFlat (gMap.columns 3 (by omega))
  have gFive := actual_flat_cell G K 4 (F 4) gAd
    (by omega) gFlat (gMap.columns 4 (by omega))
  have hFour := actual_grow_cell H L 3 (G 3) hAd
    (by omega) hGrow (hMap.columns 3 (by omega))
  have hFive := actual_grow_cell H L 4 (G 4) hAd
    (by omega) hGrow (hMap.columns 4 (by omega))
  rcases dFour with ⟨dBound,dLo,dHi,dLoNext,dHiNext,dOrd,dRef,dOut⟩
  rcases dFive with ⟨d5Bound,d5Lo,d5Hi,d5LoNext,d5HiNext,d5Ord,d5Ref,d5Out⟩
  rcases eFour with ⟨eBound,eLo,eHi,eLoNext,eHiNext,eOrd,eRef,eOut⟩
  rcases eFive with ⟨e5Bound,e5Lo,e5Hi,e5LoNext,e5HiNext,e5Ord,e5Ref,e5Out⟩
  rcases fFour with ⟨fBound,fLo,fHi,fLoNext,fHiNext,fOrd,fRef,fOut⟩
  rcases fFive with ⟨f5Bound,f5Lo,f5Hi,f5LoNext,f5HiNext,f5Ord,f5Ref,f5Out⟩
  rcases gFour with ⟨gBound,gLo,gHi,gLoNext,gHiNext,gOrd,gRef,gOut⟩
  rcases gFive with ⟨g5Bound,g5Lo,g5Hi,g5LoNext,g5HiNext,g5Ord,g5Ref,g5Out⟩
  rcases hFour with ⟨hBound,hLo,hHi,hLoNext,hHiNext,hOrd,hRef,hDelayed,hOut⟩
  rcases hFive with ⟨_h5Bound,_h5Lo,_h5Hi,_h5LoNext,_h5HiNext,
    _h5Ord,_h5Ref,_h5Delayed,h5Out⟩
  have dThree : D 3=1 ∧ carry D 4=0 ∧ carry D (K-4)=1 := by omega
  have eThree : E 3=10 ∧ carry E 4=1 ∧ carry E (K-4)=0 := by omega
  have fThree : F 3=15 ∧ carry F 4=1 ∧ carry F (K-4)=0 := by omega
  have gThree : G 3=7 ∧ carry G 4=0 ∧ carry G (K-4)=0 := by omega
  have nextModes :
      (D 4=13 ∧ E 4=6 ∧ F 4=2 ∧ G 4=1) ∨
      ((D 4=17 ∨ D 4=18) ∧ E 4=8 ∧ F 4=3 ∧ G 4=1) := by
    rcases fifth with six | seven | fifteen | sixteen <;> omega
  have gOne : G 4=1 := by rcases nextModes with low | high <;> omega
  /- H3=4 and H3=13 are both genuine growing aliases. Their next
     delayed digit is respectively 4+rH4 or 3+rH4, so neither can
     supply the SAME G index4=1. -/
  have hAliases :
      (H 3=4 ∧ carry H 4=0 ∧
        extended H L (L-4)=4+carry H (L-4)) ∨
      (H 3=13 ∧ carry H 4=1 ∧
        extended H L (L-4)=3+carry H (L-4)) := by omega
  have delayLower : 3≤extended H L (L-4) := by
    rcases hAliases with low | high <;> omega
  omega

theorem same_supplied_c14_seventeen_source_three_excluded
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
    (((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
    C14XiZeroSourcePortsAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧ columnSum c J 3=12 := by
  have whole := same_supplied_c14_seventeen_xi_zero_source_ports u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  have ports := whole.2
  dsimp only [C14XiZeroSourcePortsAt] at ports
  obtain ⟨room,fourthModes,_targetModes,epsilonBit,_etaBit,_zetaBit,
    _tauBit,_cSixthBound,paired,_sourceReflect,_sourceOrdinary,
    _sourceDelayed,_joined,_middleReflected,_middleOrdinary,_targetJoined,
    _zeroRange,_oneRange,_nineRange,_notNine,_notEighteen⟩ := ports
  have fifthModes : columnSum c J 4=6 ∨ columnSum c J 4=7 ∨
      columnSum c J 4=15 ∨ columnSum c J 4=16 := by
    rcases paired with low | nine <;> omega
  have sourceTwelve : columnSum c J 3=12 := by
    rcases fourthModes with three | twelve
    · exact False.elim (actual_sixteen_ten_fourteen_three_fifth_excluded
        ((u-20)-2) J c rows.cCanonical room rows.cHead rows.cSecond
        rows.cThird three fifthModes)
    · exact twelve
  exact ⟨whole,sourceTwelve⟩

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroThreeExcluded
