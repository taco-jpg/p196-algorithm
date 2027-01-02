import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneNext
import P196.Direct196Nongrowth.ActualFourteenSevenSixteenAncestry

/- SOURCE_ONLY_UNCOMPILED.
The SAME canonical source window of the A17/xi1 sixth restriction is
consumed through five genuine actual predecessors. Every predecessor clock
and width is derived internally. This is a conditional supplied-row result;
the original17 caller is retained by its separate integration owner.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneExcluded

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
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOne
open DecimalWidthGrowth SevenColumnKernel.PalindromeBridge
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneNext

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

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

private theorem actual_large_width_clock
    (t K : Nat) (v : Nat → Nat)
    (canonical : Canonical (orbit 196 t) v K) (room : 7≤K) : 7≤t := by
  obtain ⟨d,L,represented,_lower,upper⟩ := numeric196_width_bounds t
  have sameWidth := (canonical_unique canonical represented).1
  omega

private theorem actual_small_even_window_predecessor
    (s K n b : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 7≤K)
    (head : columnSum v K 0=2*n) (second : columnSum v K 1=n)
    (third : columnSum v K 2=b)
    (modes : (n=2 ∧ b=13) ∨ (n=1 ∧ b=6)) :
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (s-1)) w K ∧ SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧ columnSum w K 0=n ∧
      carry (columnSum w K) 1=0 ∧ carry (columnSum w K) (K-1)=0 ∧
      carry (columnSum w K) 2=0 ∧
      ((n=2 ∧ columnSum w K 1=1 ∧ columnSum w K 2=6 ∧
        carry (columnSum w K) (K-2)=0 ∧
        carry (columnSum w K) 3=0 ∧ carry (columnSum w K) (K-3)=1) ∨
       (n=1 ∧ columnSum w K 1=0 ∧ columnSum w K 2=13 ∧
        carry (columnSum w K) (K-2)=1 ∧
        carry (columnSum w K) 3=1 ∧ carry (columnSum w K) (K-3)=0)) := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    calc
      step (orbit 196 (s-1))=orbit 196 (s-1+1) := rfl
      _=orbit 196 s := by rw [show s-1+1=s by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation
  rcases edge.digits with ⟨flat,sameWidth,_digits⟩ |
    ⟨growing,grownWidth,_digits⟩
  · subst J
    let q := columnSum w K
    have admissible : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have firstCell : FlatCell (q 0) 0 0 (carry q 1) (carry q (K-1)) (2*n) := by
      simpa only [Nat.sub_zero,flat] using
        actual_flat_cell q K 0 (2*n) admissible (by omega) flat
          ((edge.columns 0 (by omega)).trans head)
    have secondCell := actual_flat_cell q K 1 n admissible (by omega) flat
      ((edge.columns 1 (by omega)).trans second)
    have thirdCell := actual_flat_cell q K 2 b admissible (by omega) flat
      ((edge.columns 2 (by omega)).trans third)
    rcases firstCell with ⟨hBound,_hLo,_hHi,hLoNext,hHiNext,hOrd,hRef,hOut⟩
    rcases secondCell with ⟨sBound,sLo,sHi,sLoNext,sHiNext,sOrd,sRef,sOut⟩
    rcases thirdCell with ⟨tBound,tLo,tHi,tLoNext,tHiNext,tOrd,tRef,tOut⟩
    have fixed : q 0=n ∧ carry q 1=0 ∧ carry q (K-1)=0 ∧
        carry q 2=0 := by rcases modes with firstCell | second <;> omega
    refine ⟨w,before,edge,flat,fixed.1,fixed.2.1,fixed.2.2.1,
      fixed.2.2.2,?_⟩
    rcases modes with firstCell | second
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · subst K
    let q := columnSum w J
    have admissible : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have delay : extended q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have firstCell : GrowCell (q 0) 0 1 1 (carry q 1) (carry q (J-1))
        (extended q J (J-1)) (2*n) := by
      simpa only [Nat.sub_zero,growing,delay] using
        actual_grow_cell q J 0 (2*n) admissible (by omega) growing
          ((edge.columns 0 (by omega)).trans head)
    have secondCell := actual_grow_cell q J 1 n admissible (by omega) growing
      ((edge.columns 1 (by omega)).trans second)
    have thirdCell := actual_grow_cell q J 2 b admissible (by omega) growing
      ((edge.columns 2 (by omega)).trans third)
    rcases firstCell with ⟨hBound,_hLo,_hHi,hLoNext,hHiNext,hOrd,hRef,hDelay,hOut⟩
    rcases secondCell with ⟨sBound,sLo,sHi,sLoNext,sHiNext,sOrd,sRef,sDelay,sOut⟩
    rcases thirdCell with ⟨tBound,tLo,tHi,tLoNext,tHiNext,tOrd,tRef,tDelay,tOut⟩
    rcases modes with two | one
    · have sourceHead : q 0=13 := by omega
      have impossible : 3≤n := by omega
      omega
    · have sourceHead : q 0=11 := by omega
      have secondFixed : q 1=9 ∧ carry q (J-1)=0 ∧
          carry q (J-2)=0 ∧ extended q J (J-2)=9 := by omega
      have impossible : 9≤b := by omega
      omega

private theorem actual_one_zero_thirteen_previous
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K) (room : 7≤K)
    (head : columnSum v K 0=1) (second : columnSum v K 1=0)
    (third : columnSum v K 2=13) :
    ∃ (w : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (s-1)) w J ∧ SameIncomingDigits w v J K ∧
      J+1=K ∧ carry (columnSum w J) J=1 ∧
      columnSum w J 0=10 ∧ columnSum w J 1=9 ∧ columnSum w J 2=3 ∧
      carry (columnSum w J) 1=1 ∧ carry (columnSum w J) (J-1)=0 ∧
      carry (columnSum w J) 2=1 ∧ carry (columnSum w J) (J-2)=0 ∧
      carry (columnSum w J) 3=0 ∧
      extended (columnSum w J) J (J-3)=3+carry (columnSum w J) (J-3) := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    calc
      step (orbit 196 (s-1))=orbit 196 (s-1+1) := rfl
      _=orbit 196 s := by rw [show s-1+1=s by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation
  rcases edge.digits with ⟨flat,sameWidth,_digits⟩ |
    ⟨growing,grownWidth,_digits⟩
  · subst J
    let q := columnSum w K
    have admissible : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have positive : 0<q 0 := admissible.2.1
    have firstCell : FlatCell (q 0) 0 0 (carry q 1) (carry q (K-1)) 1 := by
      simpa only [Nat.sub_zero,flat] using
        actual_flat_cell q K 0 1 admissible (by omega) flat
          ((edge.columns 0 (by omega)).trans head)
    rcases firstCell with ⟨hBound,_hLo,_hHi,hLoNext,hHiNext,hOrd,hRef,hOut⟩
    omega
  · subst K
    let q := columnSum w J
    have admissible : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have delay : extended q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have firstCell : GrowCell (q 0) 0 1 1 (carry q 1) (carry q (J-1))
        (extended q J (J-1)) 1 := by
      simpa only [Nat.sub_zero,growing,delay] using
        actual_grow_cell q J 0 1 admissible (by omega) growing
          ((edge.columns 0 (by omega)).trans head)
    have secondCell := actual_grow_cell q J 1 0 admissible (by omega) growing
      ((edge.columns 1 (by omega)).trans second)
    have thirdCell := actual_grow_cell q J 2 13 admissible (by omega) growing
      ((edge.columns 2 (by omega)).trans third)
    rcases firstCell with ⟨hBound,_hLo,_hHi,hLoNext,hHiNext,hOrd,hRef,hDelay,hOut⟩
    rcases secondCell with ⟨sBound,sLo,sHi,sLoNext,sHiNext,sOrd,sRef,sDelay,sOut⟩
    rcases thirdCell with ⟨tBound,tLo,tHi,tLoNext,tHiNext,tOrd,tRef,tDelay,tOut⟩
    refine ⟨w,J,before,edge,rfl,growing,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private structure SourceWindowHistory
    (t K : Nat) (c d e f g h : Nat → Nat) (L : Nat) : Prop where
  time : 7≤t
  room : 7≤K
  width : L+1=K
  cCanonical : Canonical (orbit 196 t) c K
  dCanonical : Canonical (orbit 196 (t-1)) d K
  eCanonical : Canonical (orbit 196 (t-2)) e K
  fCanonical : Canonical (orbit 196 (t-3)) f K
  gCanonical : Canonical (orbit 196 (t-4)) g K
  hCanonical : Canonical (orbit 196 (t-5)) h L
  dMap : SameIncomingDigits d c K K
  eMap : SameIncomingDigits e d K K
  fMap : SameIncomingDigits f e K K
  gMap : SameIncomingDigits g f K K
  hMap : SameIncomingDigits h g L K
  dFlat : carry (columnSum d K) K=0
  eFlat : carry (columnSum e K) K=0
  fFlat : carry (columnSum f K) K=0
  gFlat : carry (columnSum g K) K=0
  hGrow : carry (columnSum h L) L=1
  dPrefix : columnSum d K 0=8 ∧ columnSum d K 1=5 ∧ columnSum d K 2=7
  ePrefix : columnSum e K 0=4 ∧ columnSum e K 1=2 ∧ columnSum e K 2=13
  fPrefix : columnSum f K 0=2 ∧ columnSum f K 1=1 ∧ columnSum f K 2=6
  gPrefix : columnSum g K 0=1 ∧ columnSum g K 1=0 ∧ columnSum g K 2=13
  hPrefix : columnSum h L 0=10 ∧ columnSum h L 1=9 ∧ columnSum h L 2=3
  dThirdCuts : carry (columnSum d K) 3=0 ∧ carry (columnSum d K) (K-3)=0
  eThirdCuts : carry (columnSum e K) 3=1 ∧ carry (columnSum e K) (K-3)=1
  fThirdCuts : carry (columnSum f K) 3=0 ∧ carry (columnSum f K) (K-3)=1
  gThirdCuts : carry (columnSum g K) 3=1 ∧ carry (columnSum g K) (K-3)=0
  hInitialCuts : carry (columnSum h L) 1=1 ∧ carry (columnSum h L) (L-1)=0 ∧
    carry (columnSum h L) 2=1 ∧ carry (columnSum h L) (L-2)=0
  hThirdCut : carry (columnSum h L) 3=0
  hThirdDelay : extended (columnSum h L) L (L-3)=3+carry (columnSum h L) (L-3)

private theorem actual_source_window_history
    (t K : Nat) (c : Nat → Nat)
    (canonical : Canonical (orbit 196 t) c K) (room : 7≤K)
    (head : columnSum c K 0=16) (second : columnSum c K 1=10)
    (third : columnSum c K 2=14) :
    ∃ (d e f g h : Nat → Nat) (L : Nat),
      SourceWindowHistory t K c d e f g h L := by
  have time := actual_large_width_clock t K c canonical room
  obtain ⟨d,dCanonical,dMap,dFlat,dHead,dOrdOne,dRefOne,dOrdTwo,dSecond⟩ :=
    actual_even_half_predecessor t K 8 10 c (by omega) canonical
      (by omega) head second (Or.inr (Or.inr rfl)) (by intro impossible; omega)
  let D := columnSum d K
  have dAd : Admissible K D := NormalizationBridge.canonical_admissible _ _ _ dCanonical
  have dRefTwoBit := dMap.carry_bounds (K-2) (by omega)
  have dSecondFixed : D 1=5 ∧ carry D (K-2)=0 := by omega
  have dThird := actual_flat_cell D K 2 14 dAd (by omega) dFlat
    ((dMap.columns 2 (by omega)).trans third)
  rcases dThird with ⟨dBound,dLo,dHi,dLoNext,dHiNext,dOrd,dRef,dOut⟩
  have dThirdFixed : D 2=7 ∧ carry D 3=0 ∧ carry D (K-3)=0 := by omega
  obtain ⟨e,eCanonical,eMap,eFlat,eHead,eOrdOne,eRefOne,eOrdTwo,eSecond⟩ :=
    actual_even_half_predecessor (t-1) K 4 5 d (by omega) dCanonical
      (by omega) dHead dSecondFixed.1 (Or.inl rfl) (by intro _; decide)
  rw [show t-1-1=t-2 by omega] at eCanonical
  let E := columnSum e K
  have eAd : Admissible K E := NormalizationBridge.canonical_admissible _ _ _ eCanonical
  have eRefTwoBit := eMap.carry_bounds (K-2) (by omega)
  have eSecondFixed : E 1=2 ∧ carry E (K-2)=1 := by omega
  have eThird := actual_flat_cell E K 2 7 eAd (by omega) eFlat
    ((eMap.columns 2 (by omega)).trans dThirdFixed.1)
  rcases eThird with ⟨eBound,eLo,eHi,eLoNext,eHiNext,eOrd,eRef,eOut⟩
  have eThirdFixed : E 2=13 ∧ carry E 3=1 ∧ carry E (K-3)=1 := by omega
  obtain ⟨f,fCanonical,fMap,fFlat,fHead,fOrdOne,fRefOne,fOrdTwo,fModes⟩ :=
    actual_small_even_window_predecessor (t-2) K 2 13 e (by omega)
      eCanonical room eHead eSecondFixed.1 eThirdFixed.1 (Or.inl ⟨rfl,rfl⟩)
  rw [show t-2-1=t-3 by omega] at fCanonical
  let F := columnSum f K
  have fFixed : F 1=1 ∧ F 2=6 ∧ carry F (K-2)=0 ∧
      carry F 3=0 ∧ carry F (K-3)=1 := by
    rcases fModes with two | one <;> omega
  obtain ⟨g,gCanonical,gMap,gFlat,gHead,gOrdOne,gRefOne,gOrdTwo,gModes⟩ :=
    actual_small_even_window_predecessor (t-3) K 1 6 f (by omega)
      fCanonical room fHead fFixed.1 fFixed.2.1 (Or.inr ⟨rfl,rfl⟩)
  rw [show t-3-1=t-4 by omega] at gCanonical
  let G := columnSum g K
  have gFixed : G 1=0 ∧ G 2=13 ∧ carry G (K-2)=1 ∧
      carry G 3=1 ∧ carry G (K-3)=0 := by
    rcases gModes with two | one <;> omega
  obtain ⟨h,L,hCanonical,hMap,hWidth,hGrow,hHead,hSecond,hThird,
    hOrdOne,hRefOne,hOrdTwo,hRefTwo,hOrdThree,hDelayThree⟩ :=
    actual_one_zero_thirteen_previous (t-4) K g (by omega)
      gCanonical room gHead gFixed.1 gFixed.2.1
  rw [show t-4-1=t-5 by omega] at hCanonical
  refine ⟨d,e,f,g,h,L,?_⟩
  exact {
    time := time
    room := room
    width := hWidth
    cCanonical := canonical
    dCanonical := dCanonical
    eCanonical := eCanonical
    fCanonical := fCanonical
    gCanonical := gCanonical
    hCanonical := hCanonical
    dMap := dMap
    eMap := eMap
    fMap := fMap
    gMap := gMap
    hMap := hMap
    dFlat := dFlat
    eFlat := eFlat
    fFlat := fFlat
    gFlat := gFlat
    hGrow := hGrow
    dPrefix := ⟨dHead,dSecondFixed.1,dThirdFixed.1⟩
    ePrefix := ⟨eHead,eSecondFixed.1,eThirdFixed.1⟩
    fPrefix := ⟨fHead,fFixed.1,fFixed.2.1⟩
    gPrefix := ⟨gHead,gFixed.1,gFixed.2.1⟩
    hPrefix := ⟨hHead,hSecond,hThird⟩
    dThirdCuts := dThirdFixed.2
    eThirdCuts := eThirdFixed.2
    fThirdCuts := fFixed.2.2.2
    gThirdCuts := gFixed.2.2.2
    hInitialCuts := ⟨hOrdOne,hRefOne,hOrdTwo,hRefTwo⟩
    hThirdCut := hOrdThree
    hThirdDelay := hDelayThree
  }

def CanonicalSourceSixthWindowAt (K : Nat) (c : Nat → Nat) : Prop :=
  let q := columnSum c K
  q 0=16 ∧ q 1=10 ∧ q 2=14 ∧ (q 3=3 ∨ q 3=12) ∧
  ((q 4=9 ∧ q 3=3 ∧ (q 5=2 ∨ q 5=7)) ∨
   (q 4=18 ∧ (q 5=2 ∨ q 5=7 ∨ q 5=11 ∨ q 5=16)))

private theorem source_window_history_impossible
    (t K : Nat) (c d e f g h : Nat → Nat) (L : Nat)
    (history : SourceWindowHistory t K c d e f g h L)
    (window : CanonicalSourceSixthWindowAt K c) : False := by
  let C := columnSum c K
  let D := columnSum d K
  let E := columnSum e K
  let F := columnSum f K
  let G := columnSum g K
  let H := columnSum h L
  have room := history.room
  have width := history.width
  have hRoom : 6≤L := by omega
  have dAd : Admissible K D :=
    NormalizationBridge.canonical_admissible _ _ _ history.dCanonical
  have eAd : Admissible K E :=
    NormalizationBridge.canonical_admissible _ _ _ history.eCanonical
  have fAd : Admissible K F :=
    NormalizationBridge.canonical_admissible _ _ _ history.fCanonical
  have gAd : Admissible K G :=
    NormalizationBridge.canonical_admissible _ _ _ history.gCanonical
  have hAd : Admissible L H :=
    NormalizationBridge.canonical_admissible _ _ _ history.hCanonical
  have dCuts := history.dThirdCuts
  have eCuts := history.eThirdCuts
  have fCuts := history.fThirdCuts
  have gCuts := history.gThirdCuts
  have hCut := history.hThirdCut
  have hDelay := history.hThirdDelay
  change carry D 3=0 ∧ carry D (K-3)=0 at dCuts
  change carry E 3=1 ∧ carry E (K-3)=1 at eCuts
  change carry F 3=0 ∧ carry F (K-3)=1 at fCuts
  change carry G 3=1 ∧ carry G (K-3)=0 at gCuts
  change carry H 3=0 at hCut
  change extended H L (L-3)=3+carry H (L-3) at hDelay
  change C 0=16 ∧ C 1=10 ∧ C 2=14 ∧ (C 3=3 ∨ C 3=12) ∧
    ((C 4=9 ∧ C 3=3 ∧ (C 5=2 ∨ C 5=7)) ∨
     (C 4=18 ∧ (C 5=2 ∨ C 5=7 ∨ C 5=11 ∨ C 5=16))) at window
  obtain ⟨_head,_second,_third,fourthModes,tailModes⟩ := window
  have dFourth := actual_flat_cell D K 3 (C 3) dAd
    (by omega) history.dFlat (history.dMap.columns 3 (by omega))
  rcases dFourth with ⟨dFourthBound,dFourthLo,dFourthHi,
    dFourthLoNext,dFourthHiNext,dFourthOrd,dFourthRef,dFourthOut⟩
  have dFifth := actual_flat_cell D K 4 (C 4) dAd
    (by omega) history.dFlat (history.dMap.columns 4 (by omega))
  rcases dFifth with ⟨dFifthBound,dFifthLo,dFifthHi,
    dFifthLoNext,dFifthHiNext,dFifthOrd,dFifthRef,dFifthOut⟩
  have dSixth := actual_flat_cell D K 5 (C 5) dAd
    (by omega) history.dFlat (history.dMap.columns 5 (by omega))
  rcases dSixth with ⟨dSixthBound,dSixthLo,dSixthHi,
    dSixthLoNext,dSixthHiNext,dSixthOrd,dSixthRef,dSixthOut⟩
  have eFourth := actual_flat_cell E K 3 (D 3) eAd
    (by omega) history.eFlat (history.eMap.columns 3 (by omega))
  rcases eFourth with ⟨eFourthBound,eFourthLo,eFourthHi,
    eFourthLoNext,eFourthHiNext,eFourthOrd,eFourthRef,eFourthOut⟩
  have eFifth := actual_flat_cell E K 4 (D 4) eAd
    (by omega) history.eFlat (history.eMap.columns 4 (by omega))
  rcases eFifth with ⟨eFifthBound,eFifthLo,eFifthHi,
    eFifthLoNext,eFifthHiNext,eFifthOrd,eFifthRef,eFifthOut⟩
  have eSixth := actual_flat_cell E K 5 (D 5) eAd
    (by omega) history.eFlat (history.eMap.columns 5 (by omega))
  rcases eSixth with ⟨eSixthBound,eSixthLo,eSixthHi,
    eSixthLoNext,eSixthHiNext,eSixthOrd,eSixthRef,eSixthOut⟩
  have fFourth := actual_flat_cell F K 3 (E 3) fAd
    (by omega) history.fFlat (history.fMap.columns 3 (by omega))
  rcases fFourth with ⟨fFourthBound,fFourthLo,fFourthHi,
    fFourthLoNext,fFourthHiNext,fFourthOrd,fFourthRef,fFourthOut⟩
  have fFifth := actual_flat_cell F K 4 (E 4) fAd
    (by omega) history.fFlat (history.fMap.columns 4 (by omega))
  rcases fFifth with ⟨fFifthBound,fFifthLo,fFifthHi,
    fFifthLoNext,fFifthHiNext,fFifthOrd,fFifthRef,fFifthOut⟩
  have fSixth := actual_flat_cell F K 5 (E 5) fAd
    (by omega) history.fFlat (history.fMap.columns 5 (by omega))
  rcases fSixth with ⟨fSixthBound,fSixthLo,fSixthHi,
    fSixthLoNext,fSixthHiNext,fSixthOrd,fSixthRef,fSixthOut⟩
  have gFourth := actual_flat_cell G K 3 (F 3) gAd
    (by omega) history.gFlat (history.gMap.columns 3 (by omega))
  rcases gFourth with ⟨gFourthBound,gFourthLo,gFourthHi,
    gFourthLoNext,gFourthHiNext,gFourthOrd,gFourthRef,gFourthOut⟩
  have gFifth := actual_flat_cell G K 4 (F 4) gAd
    (by omega) history.gFlat (history.gMap.columns 4 (by omega))
  rcases gFifth with ⟨gFifthBound,gFifthLo,gFifthHi,
    gFifthLoNext,gFifthHiNext,gFifthOrd,gFifthRef,gFifthOut⟩
  have gSixth := actual_flat_cell G K 5 (F 5) gAd
    (by omega) history.gFlat (history.gMap.columns 5 (by omega))
  rcases gSixth with ⟨gSixthBound,gSixthLo,gSixthHi,
    gSixthLoNext,gSixthHiNext,gSixthOrd,gSixthRef,gSixthOut⟩
  have hFourth := actual_grow_cell H L 3 (G 3) hAd
    (by omega) history.hGrow (history.hMap.columns 3 (by omega))
  rcases hFourth with ⟨hFourthBound,hFourthLo,hFourthHi,
    hFourthLoNext,hFourthHiNext,hFourthOrd,hFourthRef,hFourthDelay,hFourthOut⟩
  have hFifth := actual_grow_cell H L 4 (G 4) hAd
    (by omega) history.hGrow (history.hMap.columns 4 (by omega))
  rcases hFifth with ⟨hFifthBound,hFifthLo,hFifthHi,
    hFifthLoNext,hFifthHiNext,hFifthOrd,hFifthRef,hFifthDelay,hFifthOut⟩
  have hSixth := actual_grow_cell H L 5 (G 5) hAd
    (by omega) history.hGrow (history.hMap.columns 5 (by omega))
  rcases hSixth with ⟨hSixthBound,hSixthLo,hSixthHi,
    hSixthLoNext,hSixthHiNext,hSixthOrd,hSixthRef,hSixthDelay,hSixthOut⟩
  rcases fourthModes with low | high
  · have dFour : D 3=1 ∧ carry D 4=0 ∧ carry D (K-4)=1 := by omega
    have tail : C 4=9 ∧ (C 5=2 ∨ C 5=7) := by
      rcases tailModes with small | large
      · exact ⟨small.1,small.2.2⟩
      · omega
    have dFive : D 4=9 ∧ carry D 5=0 ∧ carry D (K-5)=1 := by omega
    have dSix : D 5=11 ∨ D 5=13 := by rcases tail.2 with two | seven <;> omega
    have eFour : E 3=10 ∧ carry E 4=1 ∧ carry E (K-4)=0 := by omega
    have fFour : F 3=15 ∧ carry F 4=1 ∧ carry F (K-4)=0 := by omega
    have gFour : G 3=7 ∧ carry G 4=0 ∧ carry G (K-4)=0 := by omega
    have eFiveModes : E 4=4 ∨ E 4=9 := by omega
    have fFiveModes : F 4=1 ∨ F 4=4 ∨ F 4=9 := by
      rcases eFiveModes with four | nine <;> omega
    have gFiveModes : G 4=0 ∨ G 4=2 ∨ G 4=4 := by
      rcases fFiveModes with one | four | nine <;> omega
    have hFour :
        (H 3=4 ∧ carry H 4=0 ∧ extended H L (L-4)=4+carry H (L-4)) ∨
        (H 3=13 ∧ carry H 4=1 ∧ extended H L (L-4)=3+carry H (L-4)) := by
      omega
    have gFive : G 4=4 := by
      rcases hFour with firstCell | second <;>
        rcases gFiveModes with zero | two | four <;> omega
    have backwardsFive :
        F 4=9 ∧ carry F 5=1 ∧ carry F (K-5)=0 ∧
        E 4=9 ∧ carry E 5=1 ∧ carry E (K-5)=0 ∧
        carry G 5=0 ∧ carry G (K-5)=1 := by omega
    have eSix : E 5=5 ∨ E 5=6 := by
      rcases dSix with eleven | thirteen <;> omega
    have fSix : F 5=2 := by rcases eSix with five | six <;> omega
    have gSix : G 5=11 := by omega
    have hFive :
        (H 4=0 ∧ carry H 5=0 ∧ extended H L (L-5)≤1) ∨
        (H 4=9 ∧ carry H 5=1 ∧ extended H L (L-5)=0) := by
      rcases hFour with firstCell | second <;> omega
    have gSmall : G 5≤10 := by rcases hFive with zero | nine <;> omega
    omega
  · have tail : C 4=18 ∧ (C 5=2 ∨ C 5=7 ∨ C 5=11 ∨ C 5=16) := by
      rcases tailModes with small | large
      · omega
      · exact large
    have dFour : D 3=6 ∧ carry D 4=0 ∧ carry D (K-4)=0 := by omega
    have dFive : D 4=9 ∧ carry D 5=0 ∧ carry D (K-5)=0 := by omega
    have dSix : D 5≤8 := by
      rcases tail.2 with two | seven | eleven | sixteen <;> omega
    have eFour : E 3=12 ∧ carry E 4=1 ∧ carry E (K-4)=1 := by omega
    have fFour : F 3=16 ∧ carry F 4=1 ∧ carry F (K-4)=0 := by omega
    have gFour : G 3=7 ∧ carry G 4=0 ∧ carry G (K-4)=1 := by omega
    have eFive : E 4=14 ∧ carry E 5=1 ∧ carry E (K-5)=0 := by omega
    have fFive : F 4=6 ∧ carry F 5=0 ∧ carry F (K-5)=1 := by omega
    have gFive : G 4=13 ∧ carry G 5=1 ∧ carry G (K-5)=0 := by omega
    have eSix : E 5≤3 := by omega
    have fSix : F 5=10 ∨ F 5=11 := by omega
    have gSmall : G 5≤5 := by rcases fSix with ten | eleven <;> omega
    have hFour :
        (H 3=4 ∧ carry H 4=0 ∧ extended H L (L-4)=4+carry H (L-4)) ∨
        (H 3=13 ∧ carry H 4=1 ∧ extended H L (L-4)=3+carry H (L-4)) := by
      omega
    have hFive :
        (H 4=9 ∧ carry H 5=0 ∧ extended H L (L-5)=9) ∨
        (H 4=18 ∧ carry H 5=1 ∧ 8≤extended H L (L-5)) := by
      rcases hFour with firstCell | second <;> omega
    have gLarge : 8≤G 5 := by rcases hFive with nine | eighteen <;> omega
    omega

theorem actual_canonical_source_sixth_window_impossible
    (t K : Nat) (c : Nat → Nat)
    (canonical : Canonical (orbit 196 t) c K) (room : 7≤K)
    (window : CanonicalSourceSixthWindowAt K c) : False := by
  have head := window.1
  have second := window.2.1
  have third := window.2.2.1
  obtain ⟨d,e,f,g,h,L,history⟩ :=
    actual_source_window_history t K c canonical room head second third
  exact source_window_history_impossible t K c d e f g h L history window

theorem same_supplied_c14_seventeen_late_one_excluded
    (u Jc : Nat) (v w c : Nat → Nat)
    (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (rows : C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c)
    (columns : ∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiOne : carry (ActualColumns ((u-17)-2))
      (ActualWidth ((u-17)-1)-4)=1) :
    ((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)) ∧
    (((C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c) ∧
      C14FourthFifthAt (ActualWidth ((u-17)-3)) Jc
        (columnSum v (ActualWidth ((u-17)-3)))
        (columnSum w (ActualWidth ((u-17)-3))) (columnSum c Jc)) ∧
      ActualWidth ((u-17)-3)=ActualWidth ((u-17)-3) ∧
      ActualColumns ((u-17)-3) 4≤9) ∧
    C14SeventeenLateOneFifthAt u) ∧ C14SeventeenLateOneSixthAt u Jc w c) ∧ False := by
  have whole := same_supplied_c14_seventeen_late_one_sixth u Jc v w c
    held secondOne previous epsilonZero alphaFourteen rows columns zero
    seventeen xiOne
  have fifth := whole.1.2.1.1.2
  have sixth := whole.2
  dsimp only [C14SeventeenLateOneSixthAt] at sixth
  obtain ⟨_gamma,_uFour,_tFour,_sFour,_rFour,_qFour,_pFour,_gFour,_fFour,
    _tFive,_sFive,_rFive,_qFive,_pFive,_gFive,_fFive,_eFive,_dFive,
    _tRefSix,_rRefSix,_qRefSix,_pRefFive,_gRefFive,_fRefFive,_fRefSix,
    _eRefFive,_eRefSix,_dRefFive,_dRefSix,_wcFour,_wcOrdFive,_wcRefFive,
    cFourth,cFifth,cNext⟩ := sixth
  have window : CanonicalSourceSixthWindowAt Jc c := by
    change columnSum c Jc 0=16 ∧ columnSum c Jc 1=10 ∧
      columnSum c Jc 2=14 ∧ (columnSum c Jc 3=3 ∨ columnSum c Jc 3=12) ∧
      ((columnSum c Jc 4=9 ∧ columnSum c Jc 3=3 ∧
          (columnSum c Jc 5=2 ∨ columnSum c Jc 5=7)) ∨
       (columnSum c Jc 4=18 ∧
          (columnSum c Jc 5=2 ∨ columnSum c Jc 5=7 ∨
           columnSum c Jc 5=11 ∨ columnSum c Jc 5=16)))
    refine ⟨rows.cHead,rows.cSecond,rows.cThird,cFourth,?_⟩
    rcases cFifth with low | high
    · left
      refine ⟨low.1,low.2.1,?_⟩
      rcases cNext with lowU | highU
      · rcases lowU.2.2.2.2 with two | eleven <;> omega
      · rcases highU.2.2.2.2 with seven | sixteen <;> omega
    · right
      refine ⟨high.1,?_⟩
      rcases cNext with lowU | highU
      · rcases lowU.2.2.2.2 with two | eleven <;> omega
      · rcases highU.2.2.2.2 with seven | sixteen <;> omega
  have impossible := actual_canonical_source_sixth_window_impossible
    (((u-17)-3)-2) Jc c rows.cCanonical fifth.sourceRoom window
  exact ⟨whole,impossible⟩


theorem actual_sixteen_ten_fourteen_predecessors
    (t K : Nat) (c : Nat → Nat)
    (canonical : Canonical (orbit 196 t) c K) (room : 7≤K)
    (head : columnSum c K 0=16) (second : columnSum c K 1=10)
    (third : columnSum c K 2=14) :
    ∃ (d e f g h : Nat → Nat) (L : Nat),
      (7≤t) ∧
      (7≤K) ∧
      (L+1=K) ∧
      (Canonical (orbit 196 t) c K) ∧
      (Canonical (orbit 196 (t-1)) d K) ∧
      (Canonical (orbit 196 (t-2)) e K) ∧
      (Canonical (orbit 196 (t-3)) f K) ∧
      (Canonical (orbit 196 (t-4)) g K) ∧
      (Canonical (orbit 196 (t-5)) h L) ∧
      (SameIncomingDigits d c K K) ∧
      (SameIncomingDigits e d K K) ∧
      (SameIncomingDigits f e K K) ∧
      (SameIncomingDigits g f K K) ∧
      (SameIncomingDigits h g L K) ∧
      (carry (columnSum d K) K=0) ∧
      (carry (columnSum e K) K=0) ∧
      (carry (columnSum f K) K=0) ∧
      (carry (columnSum g K) K=0) ∧
      (carry (columnSum h L) L=1) ∧
      (columnSum d K 0=8 ∧ columnSum d K 1=5 ∧ columnSum d K 2=7) ∧
      (columnSum e K 0=4 ∧ columnSum e K 1=2 ∧ columnSum e K 2=13) ∧
      (columnSum f K 0=2 ∧ columnSum f K 1=1 ∧ columnSum f K 2=6) ∧
      (columnSum g K 0=1 ∧ columnSum g K 1=0 ∧ columnSum g K 2=13) ∧
      (columnSum h L 0=10 ∧ columnSum h L 1=9 ∧ columnSum h L 2=3) ∧
      (carry (columnSum d K) 3=0 ∧ carry (columnSum d K) (K-3)=0) ∧
      (carry (columnSum e K) 3=1 ∧ carry (columnSum e K) (K-3)=1) ∧
      (carry (columnSum f K) 3=0 ∧ carry (columnSum f K) (K-3)=1) ∧
      (carry (columnSum g K) 3=1 ∧ carry (columnSum g K) (K-3)=0) ∧
      (carry (columnSum h L) 1=1 ∧ carry (columnSum h L) (L-1)=0 ∧
    carry (columnSum h L) 2=1 ∧ carry (columnSum h L) (L-2)=0) ∧
      (carry (columnSum h L) 3=0) ∧
      (extended (columnSum h L) L (L-3)=3+carry (columnSum h L) (L-3)) := by
  obtain ⟨d,e,f,g,h,L,history⟩ :=
    actual_source_window_history t K c canonical room head second third
  exact ⟨d,e,f,g,h,L,
    history.time,history.room,history.width,history.cCanonical,history.dCanonical,history.eCanonical,history.fCanonical,history.gCanonical,history.hCanonical,history.dMap,history.eMap,history.fMap,history.gMap,history.hMap,history.dFlat,history.eFlat,history.fFlat,history.gFlat,history.hGrow,history.dPrefix,history.ePrefix,history.fPrefix,history.gPrefix,history.hPrefix,history.dThirdCuts,history.eThirdCuts,history.fThirdCuts,history.gThirdCuts,history.hInitialCuts,history.hThirdCut,history.hThirdDelay⟩

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneExcluded
