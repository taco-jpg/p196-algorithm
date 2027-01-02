import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNeutralTarget

/- SOURCE_ONLY_UNCOMPILED.
The entire correctedbe98 original15 result is retained first.
The SAME canonical H index7 neutral9 delay and genuine index8 cells
exclude C7>=10, with source and target rooms derived internally.
Under the retained C reflected6=1 arm, this forces C7=9 and removes
the SAME older P(u-15)6=16 alternative. P6=15 remains, with its
actual next Q/P relation stated. The reflected6=0 arm is preserved.
Canonical H(u-27) and oldH(u-7) are never identified.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext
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

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroThreeExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroHighExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNineTarget

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroOneExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroZeroTarget

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNeutralTarget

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

private theorem actual_canonical_eleven_nine_next
    (t K : Nat) (c : Nat → Nat)
    (canonical : Canonical (orbit 196 t) c K) (room : 7≤K)
    (head : columnSum c K 0=16) (second : columnSum c K 1=10)
    (third : columnSum c K 2=14) (fourth : columnSum c K 3=12)
    (fifth : columnSum c K 4=7) (sixth : columnSum c K 5=11)
    (seventh : columnSum c K 6=9) :
    10≤K ∧ columnSum c K 7≤9 := by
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
  have cAd : Admissible K C :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  have roomEight : 8≤K := by
    by_cases wide : 8≤K
    · exact wide
    · have narrow : K=7 := by omega
      have mirror := cAd.2.2.2.1 4 (by omega)
      rw [show K-1-4=2 by omega] at mirror
      change C 4=7 at fifth
      change C 2=14 at third
      omega
  have roomNine : 9≤K := by
    by_cases wide : 9≤K
    · exact wide
    · have narrow : K=8 := by omega
      have mirror := cAd.2.2.2.1 3 (by omega)
      rw [show K-1-3=4 by omega] at mirror
      change C 3=12 at fourth
      change C 4=7 at fifth
      omega
  have roomTen : 10≤K := by
    by_cases wide : 10≤K
    · exact wide
    · have narrow : K=9 := by omega
      have mirror := cAd.2.2.2.1 6 (by omega)
      rw [show K-1-6=2 by omega] at mirror
      change C 6=9 at seventh
      change C 2=14 at third
      omega
  have hRoom : 9≤L := by omega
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
  change C 3=12 at fourth
  change C 4=7 at fifth
  change carry D 3=0 ∧ carry D (K-3)=0 at dCuts
  change carry E 3=1 ∧ carry E (K-3)=1 at eCuts
  change carry F 3=0 ∧ carry F (K-3)=1 at fCuts
  change carry G 3=1 ∧ carry G (K-3)=0 at gCuts
  change carry H 3=0 at hCut
  change extended H L (L-3)=3+carry H (L-3) at hDelay
  have dFour := actual_flat_cell D K 3 (C 3) dAd
    (by omega) dFlat (dMap.columns 3 (by omega))
  have dFive := actual_flat_cell D K 4 (C 4) dAd
    (by omega) dFlat (dMap.columns 4 (by omega))
  have dSix := actual_flat_cell D K 5 (C 5) dAd
    (by omega) dFlat (dMap.columns 5 (by omega))
  have eFour := actual_flat_cell E K 3 (D 3) eAd
    (by omega) eFlat (eMap.columns 3 (by omega))
  have eFive := actual_flat_cell E K 4 (D 4) eAd
    (by omega) eFlat (eMap.columns 4 (by omega))
  have eSix := actual_flat_cell E K 5 (D 5) eAd
    (by omega) eFlat (eMap.columns 5 (by omega))
  have fFour := actual_flat_cell F K 3 (E 3) fAd
    (by omega) fFlat (fMap.columns 3 (by omega))
  have fFive := actual_flat_cell F K 4 (E 4) fAd
    (by omega) fFlat (fMap.columns 4 (by omega))
  have fSix := actual_flat_cell F K 5 (E 5) fAd
    (by omega) fFlat (fMap.columns 5 (by omega))
  have gFour := actual_flat_cell G K 3 (F 3) gAd
    (by omega) gFlat (gMap.columns 3 (by omega))
  have gFive := actual_flat_cell G K 4 (F 4) gAd
    (by omega) gFlat (gMap.columns 4 (by omega))
  have gSix := actual_flat_cell G K 5 (F 5) gAd
    (by omega) gFlat (gMap.columns 5 (by omega))
  /- H uses its own source width L>=7 through index6; its target is K.
     These are the genuine next delays from indices3 and4. -/
  have hFour := actual_grow_cell H L 3 (G 3) hAd
    (by omega) hGrow (hMap.columns 3 (by omega))
  have hFive := actual_grow_cell H L 4 (G 4) hAd
    (by omega) hGrow (hMap.columns 4 (by omega))
  have hSix := actual_grow_cell H L 5 (G 5) hAd
    (by omega) hGrow (hMap.columns 5 (by omega))
  rcases dFour with ⟨dBound,dLo,dHi,dLoNext,dHiNext,dOrd,dRef,dOut⟩
  rcases dFive with ⟨d5Bound,d5Lo,d5Hi,d5LoNext,d5HiNext,d5Ord,d5Ref,d5Out⟩
  rcases dSix with ⟨d6Bound,d6Lo,d6Hi,d6LoNext,d6HiNext,d6Ord,d6Ref,d6Out⟩
  rcases eFour with ⟨eBound,eLo,eHi,eLoNext,eHiNext,eOrd,eRef,eOut⟩
  rcases eFive with ⟨e5Bound,e5Lo,e5Hi,e5LoNext,e5HiNext,e5Ord,e5Ref,e5Out⟩
  rcases eSix with ⟨e6Bound,e6Lo,e6Hi,e6LoNext,e6HiNext,e6Ord,e6Ref,e6Out⟩
  rcases fFour with ⟨fBound,fLo,fHi,fLoNext,fHiNext,fOrd,fRef,fOut⟩
  rcases fFive with ⟨f5Bound,f5Lo,f5Hi,f5LoNext,f5HiNext,f5Ord,f5Ref,f5Out⟩
  rcases fSix with ⟨f6Bound,f6Lo,f6Hi,f6LoNext,f6HiNext,f6Ord,f6Ref,f6Out⟩
  rcases gFour with ⟨gBound,gLo,gHi,gLoNext,gHiNext,gOrd,gRef,gOut⟩
  rcases gFive with ⟨g5Bound,g5Lo,g5Hi,g5LoNext,g5HiNext,g5Ord,g5Ref,g5Out⟩
  rcases gSix with ⟨g6Bound,g6Lo,g6Hi,g6LoNext,g6HiNext,g6Ord,g6Ref,g6Out⟩
  rcases hFour with ⟨hBound,hLo,hHi,hLoNext,hHiNext,hOrd,hRef,hDelayed,hOut⟩
  rcases hFive with ⟨h5Bound,h5Lo,h5Hi,h5LoNext,h5HiNext,
    h5Ord,h5Ref,h5Delayed,h5Out⟩
  rcases hSix with ⟨_h6Bound,_h6Lo,_h6Hi,_h6LoNext,_h6HiNext,
    _h6Ord,_h6Ref,_h6Delayed,h6Out⟩
  have dThree : D 3=6 ∧ carry D 4=0 ∧ carry D (K-4)=0 := by omega
  have eThree : E 3=12 ∧ carry E 4=1 ∧ carry E (K-4)=1 := by omega
  have fThree : F 3=16 ∧ carry F 4=1 ∧ carry F (K-4)=0 := by omega
  have gThree : G 3=7 ∧ carry G 4=0 ∧ carry G (K-4)=1 := by omega
  have fourthPorts :
      D 4=3 ∧ carry D 5=0 ∧ carry D (K-5)=1 ∧
      E 4=11 ∧ carry E 5=1 ∧ carry E (K-5)=0 ∧
      F 4=5 ∧ carry F 5=0 ∧ carry F (K-5)=0 ∧
      G 4=12 ∧ carry G 5=1 ∧ carry G (K-5)=1 := by omega
  have hThirdAliases :
      (H 3=4 ∧ carry H 4=0 ∧
        extended H L (L-4)=4+carry H (L-4)) ∨
      (H 3=13 ∧ carry H 4=1 ∧
        extended H L (L-4)=3+carry H (L-4)) := by omega
  have hFourthAliases :
      (H 4=8 ∧ carry H 5=0 ∧
        extended H L (L-5)=8+carry H (L-5)) ∨
      (H 4=17 ∧ carry H 5=1 ∧
        extended H L (L-5)=7+carry H (L-5)) := by
    rcases hThirdAliases with low | high <;> omega
  have dSeven := actual_flat_cell D K 6 (C 6) dAd
    (by omega) dFlat (dMap.columns 6 (by omega))
  have eSeven := actual_flat_cell E K 6 (D 6) eAd
    (by omega) eFlat (eMap.columns 6 (by omega))
  have fSeven := actual_flat_cell F K 6 (E 6) fAd
    (by omega) fFlat (fMap.columns 6 (by omega))
  have gSeven := actual_flat_cell G K 6 (F 6) gAd
    (by omega) gFlat (gMap.columns 6 (by omega))
  have hSeven := actual_grow_cell H L 6 (G 6) hAd
    (by omega) hGrow (hMap.columns 6 (by omega))
  rcases dSeven with ⟨d7Bound,d7Lo,d7Hi,d7LoNext,d7HiNext,d7Ord,d7Ref,d7Out⟩
  rcases eSeven with ⟨e7Bound,e7Lo,e7Hi,e7LoNext,e7HiNext,e7Ord,e7Ref,e7Out⟩
  rcases fSeven with ⟨f7Bound,f7Lo,f7Hi,f7LoNext,f7HiNext,f7Ord,f7Ref,f7Out⟩
  rcases gSeven with ⟨g7Bound,g7Lo,g7Hi,g7LoNext,g7HiNext,g7Ord,g7Ref,g7Out⟩
  rcases hSeven with ⟨h7Bound,h7Lo,h7Hi,h7LoNext,h7HiNext,
    h7Ord,h7Ref,h7Delay,h7Out⟩
  change C 5=11 at sixth
  have fifthPorts :
      D 5=15 ∧ carry D 6=1 ∧ carry D (K-6)=0 ∧
      E 5=7 ∧ carry E 6=0 ∧ carry E (K-6)=0 ∧
      F 5=3 ∧ carry F 6=0 ∧ carry F (K-6)=1 ∧
      G 5=11 ∧ carry G 6=1 ∧ carry G (K-6)=0 := by omega
  have hFifthAliases :
      (H 5=3 ∧ carry H 6=0 ∧
        extended H L (L-6)=3+carry H (L-6)) ∨
      (H 5=12 ∧ carry H 6=1 ∧
        extended H L (L-6)=2+carry H (L-6)) := by
    rcases hFourthAliases with low | high <;> omega
  have noZero : C 6≠0 := by
    intro zero
    /- D has ordinary inlet1 and reflected inlet0 at this cell.
       Its coefficient9 ordinary wrap emits9, not0. -/
    omega
  change C 6=9 at seventh
  have cNine : C 6=9 := seventh
  refine ⟨roomTen,?_⟩
  have sixthModes :
      (D 6=4 ∧ carry D 7=0 ∧ carry D (K-7)=0 ∧
        E 6=2 ∧ carry E 7=0 ∧ carry E (K-7)=0 ∧
        F 6=11 ∧ carry F 7=1 ∧ carry F (K-7)=0 ∧
        G 6=5 ∧ carry G 7=0 ∧ carry G (K-7)=0) ∨
      (D 6=9 ∧ carry D 7=1 ∧ carry D (K-7)=0 ∧
        E 6=4 ∧ carry E 7=0 ∧ carry E (K-7)=1 ∧
        F 6=12 ∧ carry F 7=1 ∧ carry F (K-7)=0 ∧
        G 6=5 ∧ carry G 7=0 ∧ carry G (K-7)=1) := by omega
  have gFive : G 6=5 := by
    rcases sixthModes with low | high <;> omega
  have hSixthAliases :
      (H 6=2 ∧ carry H 7=0 ∧
        extended H L (L-7)=2+carry H (L-7)) ∨
      (H 6=11 ∧ carry H 7=1 ∧
        extended H L (L-7)=1+carry H (L-7)) := by
    rcases hFifthAliases with low | high <;> omega
  /- The next genuine H source cell uses 7<L, independently of 7<K
     for each of the four flat source rows and their target domains. -/
  have dEight := actual_flat_cell D K 7 (C 7) dAd
    (by omega) dFlat (dMap.columns 7 (by omega))
  have eEight := actual_flat_cell E K 7 (D 7) eAd
    (by omega) eFlat (eMap.columns 7 (by omega))
  have fEight := actual_flat_cell F K 7 (E 7) fAd
    (by omega) fFlat (fMap.columns 7 (by omega))
  have gEight := actual_flat_cell G K 7 (F 7) gAd
    (by omega) gFlat (gMap.columns 7 (by omega))
  have hEight := actual_grow_cell H L 7 (G 7) hAd
    (by omega) hGrow (hMap.columns 7 (by omega))
  rcases dEight with ⟨d8Bound,d8Lo,d8Hi,d8LoNext,d8HiNext,d8Ord,d8Ref,d8Out⟩
  rcases eEight with ⟨e8Bound,e8Lo,e8Hi,e8LoNext,e8HiNext,e8Ord,e8Ref,e8Out⟩
  rcases fEight with ⟨f8Bound,f8Lo,f8Hi,f8LoNext,f8HiNext,f8Ord,f8Ref,f8Out⟩
  rcases gEight with ⟨g8Bound,g8Lo,g8Hi,g8LoNext,g8HiNext,g8Ord,g8Ref,g8Out⟩
  rcases hEight with ⟨h8Bound,h8Lo,h8Hi,h8LoNext,h8HiNext,
    h8Ord,h8Ref,h8Delay,h8Out⟩
  have hDelayWindow :
      1≤extended H L (L-7) ∧ extended H L (L-7)≤3 := by
    rcases hSixthAliases with low | high <;> omega
  have gWindow : 1≤G 7 ∧ G 7≤12 := by omega
  rcases sixthModes with low | high
  · have fLower : 2≤F 7 := by omega
    have eLower : 5≤E 7 := by omega
    have dLower : 10≤D 7 := by omega
    omega
  · have gModes : G 7=9 ∨ G 7=12 := by omega
    have fModes : F 7=4 ∨ F 7=5 ∨ F 7=9 := by
      rcases gModes with neutral | twelve <;> omega
    have eModes : E 7=9 ∨ E 7=10 ∨ E 7=11 ∨ E 7=12 := by
      rcases fModes with four | five | neutral <;> omega
    have dModes : D 7=0 ∨ D 7=1 ∨ D 7=2 ∨ D 7=3 ∨
        D 7=4 ∨ D 7=5 ∨ D 7=9 := by
      rcases eModes with neutral | ten | eleven | twelve <;> omega
    have cRange : 1≤C 7 ∧ C 7≤12 := by
      rcases dModes with zero | one | two | three | four | five | neutral <;> omega
    by_cases lowTarget : C 7≤9
    · exact lowTarget
    · have highTarget : 10≤C 7 := by omega
      have forcedNext :
          E 7=12 ∧ F 7=5 ∧ carry F (K-8)=1 ∧
          G 7=12 ∧ carry G (K-8)=1 ∧ carry G 8=1 := by
        rcases gModes with neutral | twelve <;>
          rcases fModes with four | five | neutral <;>
          rcases eModes with nine | ten | eleven | twelve <;> omega
      have hNeutral :
          H 6=2 ∧ carry H 7=0 ∧ H 7=9 ∧ carry H 8=0 ∧
          carry H (L-8)=1 ∧ extended H L (L-8)=0 := by
        rcases hSixthAliases with low | high <;> omega
      /- This is the genuine delayed output from H index7 into8.
         H uses source width L>=9; G and F use their own width K>=10. -/
      have hNine := actual_grow_cell H L 8 (G 8) hAd
        (by omega) hGrow (hMap.columns 8 (by omega))
      have gNine := actual_flat_cell G K 8 (F 8) gAd
        (by omega) gFlat (gMap.columns 8 (by omega))
      have fNine := actual_flat_cell F K 8 (E 8) fAd
        (by omega) fFlat (fMap.columns 8 (by omega))
      rcases hNine with ⟨h9Bound,h9Lo,h9Hi,h9LoNext,h9HiNext,
        h9Ord,h9Ref,h9Delay,h9Out⟩
      rcases gNine with ⟨g9Bound,g9Lo,g9Hi,g9LoNext,g9HiNext,
        g9Ord,g9Ref,g9Out⟩
      rcases fNine with ⟨f9Bound,f9Lo,f9Hi,f9LoNext,f9HiNext,
        f9Ord,f9Ref,f9Out⟩
      have gUpper : G 8≤9 := by omega
      have gNeutral : G 8=9 ∧ carry G 9=1 ∧ carry G (K-9)=1 := by omega
      have fZero : F 8=0 := by omega
      have fLower : 9≤F 8 := by omega
      omega

def C14XiZeroZeroNextAt (u K J : Nat) (v w c : Nat → Nat) : Prop :=
  columnSum c J 7≤9 ∧
  (carry (columnSum c J) (J-6)=1 →
    columnSum c J 7=9 ∧ carry (columnSum c J) (J-7)=1 ∧
    carry (columnSum c J) (J-8)=1 ∧ carry (columnSum c J) 8=1 ∧
    extended (columnSum c J) J (J-8)=0 ∧ columnSum w K 7=0 ∧
    (columnSum v K 7=0 ∨ columnSum v K 7=1) ∧
    (ActualColumns (u-19) 7=5 ∨ ActualColumns (u-19) 7=6) ∧
    11≤ActualColumns (u-18) 7 ∧ ActualColumns (u-18) 7≤14 ∧
    10≤ActualColumns (u-17) 7 ∧ ActualColumns (u-17) 7≤13 ∧
    1≤ActualColumns (u-16) 7 ∧ ActualColumns (u-16) 7≤8 ∧
    carry (ActualColumns (u-16)) (ActualWidth (u-15)-7)=0 ∧
    ActualColumns (u-15) 6=15 ∧
    ActualColumns (u-15) 7=2*ActualColumns (u-16) 7+1+
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-8))

theorem same_supplied_c14_seventeen_zero_next(u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c) :
    (((((((((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
    C14XiZeroSourcePortsAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧ columnSum c J 3=12) ∧ (columnSum c J 4=6 ∨ columnSum c J 4=7) ∧
      carry (columnSum c J) (J-4)=0 ∧ carry (columnSum c J) 5=0) ∧
      (columnSum v K 4=9 → C14XiZeroNineTargetAt u K J v c)) ∧ columnSum v K 4≠1) ∧
      (columnSum v K 4=0 → C14XiZeroZeroTargetAt u K J v c)) ∧
      (columnSum v K 4=0 → C14XiZeroZeroNeutralAt u K J v w c)) ∧
      (columnSum v K 4=0 → C14XiZeroZeroNextAt u K J v w c) := by
  have whole := same_supplied_c14_seventeen_zero_neutral u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  refine ⟨whole,?_⟩
  intro targetZero
  have neutralData := whole.2 targetZero
  dsimp only [C14XiZeroZeroNeutralAt] at neutralData
  have zeroTarget := whole.1.2 targetZero
  dsimp only [C14XiZeroZeroTargetAt] at zeroTarget
  obtain ⟨pTen,pSeventeen,pNextNot,aNine,sourceFifth,cEleven,cSeventh⟩ := zeroTarget
  have lowWhole := same_original_c14_seventeen_zero_d8_low u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero
  let A := ActualColumns (u-20)
  let T := ActualColumns (u-19)
  let S := ActualColumns (u-18)
  let R := ActualColumns (u-17)
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let L := ActualWidth (u-20)
  let M := ActualWidth (u-18)
  let Rwidth := ActualWidth (u-17)
  let N := ActualWidth (u-15)
  have originalSeventeen := seventeen
  have originalXiZero := xiZero
  simp only [Nat.sub_sub] at zero seventeen xiZero
  change carry S (M-2)=0 at zero
  change A 3=17 at seventeen
  change carry T (M-4)=0 at xiZero
  change Q 1=14 at alphaFourteen

  have old := lowWhole.1.1.1
  have forward := old.1.2.2.1
  dsimp only [C14HighForwardCutsAt] at forward
  simp only [Nat.sub_sub] at forward
  have selected := forward.1 seventeen
  have lambdaZero : carry P (N-3)=0 := selected.1
  have rFourth : R 3=5 := by omega
  have selectedCuts := old.1.2.2.2.1 originalSeventeen
  have qRefFourth : carry Q (N-4)=0 := selectedCuts.1
  have rRefFourth : carry R (Rwidth-4)=1 := (selectedCuts.2 originalXiZero).1

  have fourData := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at fourData
  obtain ⟨_qRoom,_qWidth,qAd,qFlat,qMap,_qHead,_qOrdOne,_qRefOne,
    _qRefTwo,_qOrdThree,_qFourthCell,qModes⟩ := fourData
  change Admissible N Q at qAd
  change carry Q N=0 at qFlat
  change (∀ j, nextColumns Q N j=P j) at qMap
  have qOrdFour : carry Q 4=1 := by
    rcases qModes with nine | fourteen <;> omega

  have full := held.2 secondOne previous epsilonZero
  have rHistory := full.1.1
  dsimp only [EightZeroFourHistoryPortsAt] at rHistory
  obtain ⟨rAd,rMap,_qRanges,rModes⟩ := rHistory
  change Admissible Rwidth R at rAd
  change (∀ j, nextColumns R Rwidth j=Q j) at rMap
  have rFlatData : carry R Rwidth=0 ∧ Rwidth=N ∧ carry R 4=0 := by
    rcases rModes with flat | growing
    · obtain ⟨flat,width,_head,_ordOne,_refOne,modes⟩ := flat
      rcases modes with nine | fourteen <;> omega
    · omega
  obtain ⟨rFlat,rWidth,rOrdFour⟩ := rFlatData
  have rAdN : Admissible N R := by simpa only [rWidth] using rAd
  have rMapN : ∀ j, nextColumns R N j=Q j := by
    simpa only [rWidth] using rMap
  have rFlatN : carry R N=0 := by simpa only [rWidth] using rFlat
  have rRefFourN : carry R (N-4)=1 := by
    simpa only [rWidth] using rRefFourth

  have fourteen := full.2 alphaFourteen
  have sHistory := fourteen.1.1
  have sSecond := fourteen.1.2.2
  have tHistory := fourteen.2.1
  have fourthHistory := fourteen.2.2.1
  dsimp only [TwoSevenSevenGrowingAt] at sHistory
  dsimp only [ElevenFiveFourteenPortsAt] at tHistory
  dsimp only [GrowingFourteenFourthAt] at fourthHistory
  simp only [Nat.sub_sub] at sHistory sSecond tHistory fourthHistory
  change S 1=5 at sSecond
  obtain ⟨_rRoom,mRoom,mWidth,sAd,sGrow,sMap,_sHead,_sOrdOne,
    _alphaBit,_betaBit,_etaBit,_sSecond,_sOrdTwo,_sOrdThree,sOrdFour,
    _sDelayOne,_sDelayTwo,_sRefFourth,sDelayFour,sModes⟩ := sHistory
  change 5≤M at mRoom
  change M+1=Rwidth at mWidth
  change Admissible M S at sAd
  change carry S M=1 at sGrow
  change (∀ j, nextColumns S M j=R j) at sMap
  change carry S 4=carry S (M-3) at sOrdFour
  change extended S M (M-4)=(S 3+carry S (M-4))%10 at sDelayFour
  have etaZero : carry S (M-3)=0 := by omega
  have sOrdFourZero : carry S 4=0 := by omega
  have sFourth : S 3=3 := by
    rcases sModes with low | firstHigh | secondHigh <;> omega
  have mRoomSix : 6≤M := by
    by_cases wide : 6≤M
    · exact wide
    · have narrow : M=5 := by omega
      have mirror := sAd.2.2.2.1 1 (by omega)
      rw [show M-1-1=3 by omega] at mirror
      omega

  change P 4=10 at pTen
  change P 5=17 at pSeventeen
  change P 6≠0 at pNextNot
  have sameSeventeen : ActualColumns (u-20) 3=17 := seventeen
  have bounded := same_actual_c14_seventeen_fifth_le_nine
    (u-20) K J v w c rows sameSeventeen
  have aligned := actual_column_alignment (u-20) K v rows.aCanonical
  have aWidth : K=L := bounded.2.1
  have sourceRoom := bounded.1.2.sourceRoom
  have targetWidth := rows.width
  have aRoom : 8≤L := by omega
  have aZero : A 4=0 := by
    have same := aligned.2 4 (by omega)
    omega
  have aFifthSame : columnSum v K 5=A 5 := aligned.2 5 (by omega)
  have aNineActual : A 5=9 := by omega
  have aSixthSame : columnSum v K 6=A 6 := aligned.2 6 (by omega)
  let C := columnSum c J
  let W := columnSum w K
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ rows.cCanonical
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ rows.wCanonical
  have highWhole := whole.1.1.1.1
  have ports := highWhole.1.1.2
  dsimp only [C14XiZeroSourcePortsAt] at ports
  obtain ⟨_sourceRoom,_cThirdModes,_targetModes,epsilonBit,etaBit,zetaBit,
    tauBit,cSixthBound,paired,sourceReflected,sourceOrdinary,
    sourceDelayed,joined,middleReflected,middleOrdinary,targetJoined,
    zeroRange,_oneRange,_nineRange,_notNine,_notEighteen⟩ := ports
  have sourceFourth : C 3=12 := highWhole.1.2
  have sourceRefFour : carry C (J-4)=0 := highWhole.2.2.1
  have sourceOrdFive : carry C 5=0 := highWhole.2.2.2
  have selectedMiddle :
      W 4=10 ∧ carry W 5=1 ∧ carry W (K-5)=0 ∧ C 4=7 := by
    rcases paired with low | nine <;> omega
  have zeroAllowed := zeroRange targetZero
  change C 4=7 at sourceFifth
  change C 5=11 at cEleven
  change (C 6=0 ∧ carry C (J-6)=0) ∨
    (C 6=9 ∧ (carry C (J-6)=0 ∨ carry C (J-6)=1)) at cSeventh
  have cNine : C 6=9 := neutralData.1
  have canonicalPorts := actual_canonical_eleven_nine_next
    ((u-20)-2) J c rows.cCanonical sourceRoom rows.cHead rows.cSecond
    rows.cThird sourceFourth sourceFifth cEleven cNine
  have sourceWide : 10≤J := canonicalPorts.1
  have sourceNextUpper : C 7≤9 := canonicalPorts.2
  have canonicalNext : 1≤C 7 ∧ C 7≤9 := ⟨neutralData.2.1,sourceNextUpper⟩
  have aSeventhSame : columnSum v K 7=A 7 := aligned.2 7 (by omega)

  obtain ⟨_mRoom,tWidth,_lRoom,lWidth,tAd,tFlat,tMap,_tHead,_tOrdOne,
    _tRefOne,_tSecond,_tOrdTwo,_tRefTwo,_tThird,_tOrdThree,_tRefThree,
    aAd,aGrow,aMap,_aHead,_aOrdOne,_epsilonBit,deltaBit,_zetaBit,
    _kappaBit,_xiBit,_aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,_aThird,
    _aOrdThree,_aDelayThree,_sFourth,_tOrdFour,_tRefFourth,_tFourth,
    aOrdFour,_aRefThree,aDelayFour⟩ := tHistory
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
  have aOrdFourOne : carry A 4=1 := by omega
  have tOrdFourOne : carry T 4=1 := by omega
  have sDelayFourExact : extended S M (M-4)=3+carry S (M-4) := by omega
  have aRefFourBit := carry_bounded A L aAd.2.2.1 (L-4) (by omega)
  have aDelayFourExact : extended A L (L-4)=7+carry A (L-4) := by omega

  have aFive := actual_grow_cell A L 4 (T 4) aAd
    (by omega) aGrow (aMap 4)
  have aSix := actual_grow_cell A L 5 (T 5) aAd
    (by omega) aGrow (aMap 5)
  have tFive := actual_flat_cell T M 4 (S 4) tAd
    (by omega) tFlat (tMap 4)
  have tSix := actual_flat_cell T M 5 (S 5) tAd
    (by omega) tFlat (tMap 5)
  have sFive := actual_grow_cell S M 4 (R 4) sAd
    (by omega) sGrow (sMap 4)
  have sSix := actual_grow_cell S M 5 (R 5) sAd
    (by omega) sGrow (sMap 5)
  have rFive := actual_flat_cell R N 4 (Q 4) rAdN
    (by omega) rFlatN (rMapN 4)
  have rSix := actual_flat_cell R N 5 (Q 5) rAdN
    (by omega) rFlatN (rMapN 5)
  have qFive := actual_flat_cell Q N 4 (P 4) qAd
    (by omega) qFlat (qMap 4)
  have qSix := actual_flat_cell Q N 5 (P 5) qAd
    (by omega) qFlat (qMap 5)
  rcases aFive with ⟨a5Bound,_a5Lo,a5Hi,_a5LoNext,a5HiNext,
    a5Ord,a5Ref,a5Delay,a5Emit⟩
  rcases aSix with ⟨a6Bound,_a6Lo,a6Hi,_a6LoNext,a6HiNext,
    a6Ord,a6Ref,_a6Delay,a6Emit⟩
  rcases tFive with ⟨t5Bound,_t5Lo,t5Hi,_t5LoNext,t5HiNext,
    t5Ord,t5Ref,t5Emit⟩
  rcases tSix with ⟨t6Bound,_t6Lo,t6Hi,_t6LoNext,t6HiNext,
    t6Ord,t6Ref,t6Emit⟩
  rcases sFive with ⟨s5Bound,_s5Lo,s5Hi,_s5LoNext,s5HiNext,
    s5Ord,s5Ref,s5Delay,s5Emit⟩
  rcases sSix with ⟨s6Bound,_s6Lo,s6Hi,_s6LoNext,s6HiNext,
    s6Ord,s6Ref,_s6Delay,s6Emit⟩
  rcases rFive with ⟨r5Bound,_r5Lo,r5Hi,_r5LoNext,r5HiNext,
    r5Ord,r5Ref,r5Emit⟩
  rcases rSix with ⟨r6Bound,_r6Lo,r6Hi,_r6LoNext,r6HiNext,
    r6Ord,r6Ref,_r6Emit⟩
  rcases qFive with ⟨q5Bound,_q5Lo,q5Hi,_q5LoNext,q5HiNext,
    q5Ord,q5Ref,q5Emit⟩
  rcases qSix with ⟨q6Bound,_q6Lo,q6Hi,_q6LoNext,q6HiNext,
    _q6Ord,q6Ref,_q6Emit⟩

  have aToT :
      carry A (L-4)=0 ∧ T 4=8 ∧ carry A 5=0 ∧
      extended A L (L-5)=carry A (L-5) := by omega
  have tToS :
      carry T (M-5)=1 ∧ carry T 5=0 ∧ S 4=18 ∧
      carry S 5=1 ∧ R 4=12 ∧ carry R 5=1 ∧ carry Q 5=0 := by omega
  have sDelayFive :
      extended S M (M-5)=8+carry S (M-5) := by omega
  have tNextModes : T 5=9 ∨ T 5=10 := by omega
  have sNextModes : S 5=0 ∨ S 5=1 ∨ S 5=9 := by
    rcases tNextModes with nine | ten <;> omega
  have forwardSixth :
      T 5=9 ∧ carry T 6=0 ∧ carry T (M-6)=1 ∧
      S 5=9 ∧ carry S 6=1 ∧ carry S (M-5)=0 ∧
      carry S (M-6)=0 ∧ extended S M (M-6)=9 ∧
      R 5=8 ∧ carry R 6=0 ∧ carry R (N-6)=1 ∧
      Q 5=18 ∧ carry Q 6=1 ∧ carry Q (N-6)=1 := by
    rcases sNextModes with zero | one | nine <;> omega
  have cSeven := actual_grow_cell C J 6 (W 6) cAd
    (by omega) rows.cGrow (rows.cMap.columns 6 (by omega))
  have wSeven := actual_flat_cell W K 6 (columnSum v K 6) wAd
    (by omega) rows.wFlat (rows.wMap.columns 6 (by omega))
  have aSeven := actual_grow_cell A L 6 (T 6) aAd
    (by omega) aGrow (aMap 6)
  have tSeven := actual_flat_cell T M 6 (S 6) tAd
    (by omega) tFlat (tMap 6)
  have sSeven := actual_grow_cell S M 6 (R 6) sAd
    (by omega) sGrow (sMap 6)
  have rSeven := actual_flat_cell R N 6 (Q 6) rAdN
    (by omega) rFlatN (rMapN 6)
  have qSeven := actual_flat_cell Q N 6 (P 6) qAd
    (by omega) qFlat (qMap 6)
  rcases cSeven with ⟨c7Bound,c7Lo,c7Hi,c7LoNext,c7HiNext,
    c7Ord,c7Ref,c7Delay,c7Emit⟩
  rcases wSeven with ⟨w7Bound,w7Lo,w7Hi,w7LoNext,w7HiNext,
    w7Ord,w7Ref,w7Emit⟩
  rcases aSeven with ⟨a7Bound,a7Lo,a7Hi,a7LoNext,a7HiNext,
    a7Ord,a7Ref,a7Delay,a7Emit⟩
  rcases tSeven with ⟨t7Bound,t7Lo,t7Hi,t7LoNext,t7HiNext,
    t7Ord,t7Ref,t7Emit⟩
  rcases sSeven with ⟨s7Bound,s7Lo,s7Hi,s7LoNext,s7HiNext,
    s7Ord,s7Ref,s7Delay,s7Emit⟩
  rcases rSeven with ⟨r7Bound,r7Lo,r7Hi,r7LoNext,r7HiNext,
    r7Ord,r7Ref,r7Emit⟩
  rcases qSeven with ⟨q7Bound,q7Lo,q7Hi,q7LoNext,q7HiNext,
    q7Ord,q7Ref,q7Emit⟩
  have wFifth : W 5=9 ∧ carry W 6=1 ∧ carry W (K-6)=0 := by omega
  have aNextPorts :
      carry A (L-5)=0 ∧ carry A (L-6)=0 ∧
      carry A 6=0 ∧ extended A L (L-6)=9 := by omega
  have aRange : 1≤A 6 ∧ A 6≤5 := by omega
  have wUpper : W 6≤2 := by omega
  have sLower : 5≤S 6 := by omega
  have wRange : 1≤W 6 ∧ W 6≤2 := by omega
  /- The canonical C source has width J>=9. Its flat W target uses K=J+1.
     The original actual A/T/S/R rows use L=K, M=L+1 and N=M+1.
     Each source and each target index7 domain is discharged separately. -/
  have cEight := actual_grow_cell C J 7 (W 7) cAd
    (by omega) rows.cGrow (rows.cMap.columns 7 (by omega))
  have wEight := actual_flat_cell W K 7 (columnSum v K 7) wAd
    (by omega) rows.wFlat (rows.wMap.columns 7 (by omega))
  have aEight := actual_grow_cell A L 7 (T 7) aAd
    (by omega) aGrow (aMap 7)
  have tEight := actual_flat_cell T M 7 (S 7) tAd
    (by omega) tFlat (tMap 7)
  have sEight := actual_grow_cell S M 7 (R 7) sAd
    (by omega) sGrow (sMap 7)
  have rEight := actual_flat_cell R N 7 (Q 7) rAdN
    (by omega) rFlatN (rMapN 7)
  rcases cEight with ⟨c8Bound,c8Lo,c8Hi,c8LoNext,c8HiNext,
    c8Ord,c8Ref,c8Delay,c8Emit⟩
  rcases wEight with ⟨w8Bound,w8Lo,w8Hi,w8LoNext,w8HiNext,
    w8Ord,w8Ref,w8Emit⟩
  rcases aEight with ⟨a8Bound,a8Lo,a8Hi,a8LoNext,a8HiNext,
    a8Ord,a8Ref,a8Delay,a8Emit⟩
  rcases tEight with ⟨t8Bound,t8Lo,t8Hi,t8LoNext,t8HiNext,
    t8Ord,t8Ref,t8Emit⟩
  rcases sEight with ⟨s8Bound,s8Lo,s8Hi,s8LoNext,s8HiNext,
    s8Ord,s8Ref,s8Delay,s8Emit⟩
  rcases rEight with ⟨r8Bound,r8Lo,r8Hi,r8LoNext,r8HiNext,
    r8Ord,r8Ref,r8Emit⟩
  have qEight := actual_flat_cell Q N 7 (P 7) qAd
    (by omega) qFlat (qMap 7)
  rcases qEight with ⟨q8Bound,q8Lo,q8Hi,q8LoNext,q8HiNext,
    q8Ord,q8Ref,q8Emit⟩
  have highNext :
      carry C (J-6)=1 →
      C 7=9 ∧ carry C (J-7)=1 ∧ carry C (J-8)=1 ∧
      carry C 8=1 ∧ extended C J (J-8)=0 ∧ W 7=0 ∧
      (columnSum v K 7=0 ∨ columnSum v K 7=1) ∧
      (T 7=5 ∨ T 7=6) ∧ 11≤S 7 ∧ S 7≤14 ∧
      10≤R 7 ∧ R 7≤13 ∧ 1≤Q 7 ∧ Q 7≤8 ∧
      carry Q (N-7)=0 ∧ P 6=15 ∧
      P 7=2*Q 7+1+carry Q (N-8) := by
    intro sourceCut
    have highExisting := neutralData.2.2.2.2 sourceCut
    change C 7≤11 ∧ W 6=2 ∧ columnSum v K 6=5 ∧
      T 6=14 ∧ S 6=8 ∧ R 6=18 ∧ Q 6=17 ∧
      carry R (N-7)=1 ∧ (P 6=15 ∨ P 6=16) at highExisting
    have cNextRef : carry C (J-7)=1 := by omega
    have cSevenHigh : 9≤C 7 := by omega
    have cSevenNine : C 7=9 := by omega
    have sourceNextPorts :
        carry C 7=1 ∧ extended C J (J-7)=0 ∧
        carry C 8=1 ∧ carry C (J-8)=1 ∧
        extended C J (J-8)=0 := by omega
    have forwardPorts :
        carry W 7=0 ∧ carry W (K-7)=0 ∧
        A 6=5 ∧ carry A 7=0 ∧
        carry T 7=1 ∧ carry T (M-7)=0 ∧
        carry S 7=0 ∧ carry R 7=1 ∧ carry Q 7=1 := by omega
    have middleZero : W 7=0 ∧ carry W 8=0 := by omega
    have aChoice : A 7=0 ∨ A 7=1 := by omega
    have aRefZero : carry A (L-7)=0 := by
      rcases aChoice with zero | one <;> omega
    have aDelayFive : extended A L (L-7)=5 := by omega
    have tChoice : T 7=5 ∨ T 7=6 := by
      rcases aChoice with zero | one <;> omega
    have sRange : 11≤S 7 ∧ S 7≤14 := by
      rcases tChoice with five | six <;> omega
    have sRefOne : carry S (M-7)=1 := by omega
    have rRange : 10≤R 7 ∧ R 7≤13 := by omega
    have qRange : 1≤Q 7 ∧ Q 7≤8 := by omega
    have qRefZero : carry Q (N-7)=0 := by omega
    have pFifteen : P 6=15 := by omega
    have pEquation : P 7=2*Q 7+1+carry Q (N-8) := by omega
    exact ⟨cSevenNine,cNextRef,by omega,by omega,by omega,middleZero.1,
      by omega,tChoice,sRange.1,sRange.2,rRange.1,rRange.2,qRange.1,qRange.2,
      qRefZero,pFifteen,pEquation⟩
  change C14XiZeroZeroNextAt u K J v w c
  dsimp only [C14XiZeroZeroNextAt]
  exact ⟨sourceNextUpper,highNext⟩

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext
