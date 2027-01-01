import P196.Direct196Overflow.COneAOneG47FirstKNext
import P196.Direct196Overflow.COneAOneG47FirstKSeventeen

/-!
SOURCE_ONLY_UNCOMPILED.
The entire SAME first-K correlated history remains the first conjunct.
The K17 exclusion selects K18, then the SAME actual L/M witnesses and
the accepted paired-nine step yield four correlated coordinate10 states.
Both still-free M/J reflected successor bits remain free.
No new inverse row, finite enumeration, or all-nine suffix is asserted.
-/
namespace Direct196Overflow.COneAOneG47FirstKEighteen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG47PairedHistory
open Direct196Overflow.COneAOneG47NextColumn
open Direct196Overflow.COneAOneG47FirstKNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def EighteenNextCases (m l k j h g cK aJ cH aG : Nat) : Prop :=
  (m=5 ∧ l=15 ∧ k=11 ∧ j=3 ∧ h=11 ∧ g=2 ∧ cK=0 ∧ aJ=0 ∧ cH=0 ∧ aG=0) ∨
  (m=6 ∧ l=16 ∧ k=13 ∧ j=7 ∧ h=15 ∧ g=11 ∧ cK=0 ∧ aJ=0 ∧ cH=1 ∧ aG=1) ∨
  (m=7 ∧ l=17 ∧ k=15 ∧ j=12 ∧ h=11 ∧ g=2 ∧ cK=1 ∧ aJ=1 ∧ cH=0 ∧ aG=0) ∨
  (m=8 ∧ l=18 ∧ k=17 ∧ j=16 ∧ h=15 ∧ g=11 ∧ cK=1 ∧ aJ=1 ∧ cH=1 ∧ aG=1)

private theorem eighteen_next_nat
    (m l k j h g cM cL cK aJ cJ cH aG : Nat)
    (mBound : m≤18) (lBound : l≤18) (kBound : k≤18)
    (jBound : j≤18) (hBound : h≤18) (gBound : g≤18)
    (mBit : cM≤1) (lBit : cL≤1) (kBit : cK≤1)
    (jBit : aJ≤1) (jNextBit : cJ≤1) (hBit : cH≤1) (gBit : aG≤1)
    (reverseM : 0=(m+cM)/10)
    (emittedM : l=(m+1)%10+9)
    (reverseL : 1=(l+cL)/10)
    (emittedL : k=l%10+(l+cL)%10)
    (reverseK : 1=(k+cK)/10)
    (emittedK : j=(k+1)%10+(k+cK)%10)
    (reverseJ : aJ=(j+cJ)/10)
    (emittedJ : h=(j+1)%10+(17+aJ)%10)
    (reverseH : 1=(h+cH)/10)
    (emittedH : g=h%10+(h+cH)%10)
    (emittedG : 9=(g+1)%10+(16+aG)%10)
    (gCases : g=2 ∨ g=11) :
    cL=1 ∧ EighteenNextCases m l k j h g cK aJ cH aG := by
  have jCases : aJ=0 ∨ aJ=1 := by omega
  rcases gCases with gCase | gCase <;> rcases jCases with jCase | jCase
  · rw [gCase] at emittedH emittedG
    have hData : h=11 ∧ cH=0 := by omega
    rw [hData.1,jCase] at emittedJ
    rw [jCase] at reverseJ
    have jValue : j=3 := by omega
    rw [jValue] at emittedK
    have kData : k=11 ∧ cK=0 := by omega
    rw [kData.1] at emittedL
    have lData : l=15 ∧ cL=1 := by omega
    rw [lData.1] at emittedM
    have mValue : m=5 := by omega
    have gPort : aG=0 := by omega
    refine ⟨lData.2,?_⟩
    unfold EighteenNextCases
    left
    exact ⟨mValue,lData.1,kData.1,jValue,hData.1,gCase,
      kData.2,jCase,hData.2,gPort⟩
  · rw [gCase] at emittedH emittedG
    have hData : h=11 ∧ cH=0 := by omega
    rw [hData.1,jCase] at emittedJ
    rw [jCase] at reverseJ
    have jValue : j=12 := by omega
    rw [jValue] at emittedK
    have kData : k=15 ∧ cK=1 := by omega
    rw [kData.1] at emittedL
    have lData : l=17 ∧ cL=1 := by omega
    rw [lData.1] at emittedM
    have mValue : m=7 := by omega
    have gPort : aG=0 := by omega
    refine ⟨lData.2,?_⟩
    unfold EighteenNextCases
    right; right; left
    exact ⟨mValue,lData.1,kData.1,jValue,hData.1,gCase,
      kData.2,jCase,hData.2,gPort⟩
  · rw [gCase] at emittedH emittedG
    have hData : h=15 ∧ cH=1 := by omega
    rw [hData.1,jCase] at emittedJ
    rw [jCase] at reverseJ
    have jValue : j=7 := by omega
    rw [jValue] at emittedK
    have kData : k=13 ∧ cK=0 := by omega
    rw [kData.1] at emittedL
    have lData : l=16 ∧ cL=1 := by omega
    rw [lData.1] at emittedM
    have mValue : m=6 := by omega
    have gPort : aG=1 := by omega
    refine ⟨lData.2,?_⟩
    unfold EighteenNextCases
    right; left
    exact ⟨mValue,lData.1,kData.1,jValue,hData.1,gCase,
      kData.2,jCase,hData.2,gPort⟩
  · rw [gCase] at emittedH emittedG
    have hData : h=15 ∧ cH=1 := by omega
    rw [hData.1,jCase] at emittedJ
    rw [jCase] at reverseJ
    have jValue : j=16 := by omega
    rw [jValue] at emittedK
    have kData : k=17 ∧ cK=1 := by omega
    rw [kData.1] at emittedL
    have lData : l=18 ∧ cL=1 := by omega
    rw [lData.1] at emittedM
    have mValue : m=8 := by omega
    have gPort : aG=1 := by omega
    refine ⟨lData.2,?_⟩
    unfold EighteenNextCases
    right; right; right
    exact ⟨mValue,lData.1,kData.1,jValue,hData.1,gCase,
      kData.2,jCase,hData.2,gPort⟩

theorem actual_first_k_eighteen_next_cases
    (t n H J : Nat) (d h j r p current : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ k,k<n+1 → nextColumns (columnSum d n) n k=r k)
    (mapR : ∀ k,k<n+1 → nextColumns r (n+1) k=p k)
    (mapP : ∀ k,k<n+1 → nextColumns p (n+1) k=current k)
    (cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9)
    (K : Nat) (k : Nat → Nat)
    (canK : Canonical (orbit 196 (t-3)) k K)
    (headK : wordPrefix (columnSum k K) 7=[7,1,4,9,4,9,3])
    (nextK : nextWidth (columnSum k K) K=J)
    (mapK : ∀ i,i<J → nextColumns (columnSum k K) K i=columnSum j J i) :
    (((G47PairedHistoryAt t n H J d h j ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    (r 9=3 ∨ r 9=4 ∨ r 9=9)) ∧
    NextColumnCases (columnSum j J 9) (columnSum h H 9)
      (columnSum d n 9) (r 9)
      (carry (columnSum h H) (H-10)) (carry (columnSum d n) (n-9)) ∧
    carry (columnSum j J) 10=1 ∧
    carry (columnSum h H) 10=0 ∧
    carry (columnSum d n) 10=carry (columnSum d n) (n-9)) ∧
    (columnSum k K 7=0 ∧ columnSum k K 8=9 ∧
    carry (columnSum k K) 7=0 ∧ carry (columnSum k K) (K-7)=0 ∧
    carry (columnSum k K) 8=0 ∧ carry (columnSum k K) (K-8)=1 ∧
    carry (columnSum k K) 9=0 ∧ carry (columnSum k K) (K-9)=1) ∧
    FirstKNextCases (columnSum k K 9) (columnSum j J 9)
      (columnSum h H 9) (columnSum d n 9) (r 9)
      (carry (columnSum k K) (K-10)) (carry (columnSum h H) (H-10))
      (carry (columnSum d n) (n-9)) ∧
    carry (columnSum k K) 10=1 ∧
    carry (columnSum d n) (n-9)=1 ∧ carry (columnSum d n) 10=1) ∧
    columnSum k K 9=18 ∧ columnSum j J 9=17 ∧
    columnSum h H 9=7 ∧ columnSum d n 9=16 ∧ r 9=9 ∧
    r 10=9 ∧ p 9=9 ∧ p 10=9 ∧ OneZeroCut (n+1) 11 r p ∧
    (1≤r 11 ∧ (r 11≤4 ∨ r 11=9)) ∧
    13≤K ∧ 19≤t-3 ∧
    ∃ (l m : Nat → Nat) (L M : Nat),
      Canonical (orbit 196 (t-4)) l L ∧
      Canonical (orbit 196 (t-5)) m M ∧
      nextWidth (columnSum l L) L=K ∧
      nextWidth (columnSum m M) M=L ∧
      (∀ i,i<K → nextColumns (columnSum l L) L i=columnSum k K i) ∧
      (∀ i,i<L → nextColumns (columnSum m M) M i=columnSum l L i) ∧
      L=K ∧ M+1=L ∧
      wordPrefix (columnSum l L) 7=[3,10,11,14,1,9,11] ∧
      wordPrefix (columnSum m M) 7 ∈ fastPrefixPredecessors [3,10,11,14,1,9,11] ∧
      columnSum m M 0=12 ∧ (columnSum m M 6=4 ∨ columnSum m M 6=13) ∧
      carry (columnSum l L) L=0 ∧ carry (columnSum m M) M=1 ∧
      columnSum l L 7=9 ∧ columnSum l L 8=14 ∧ columnSum l L 9=8 ∧
      carry (columnSum l L) 9=1 ∧ carry (columnSum l L) (L-9)=0 ∧
      ((columnSum m M 7=5 ∧ carry (columnSum m M) 8=0) ∨
       (columnSum m M 7=14 ∧ carry (columnSum m M) 8=1)) ∧
      columnSum m M 8=18 ∧ columnSum m M 9=9 ∧
      carry (columnSum m M) (M-8)=1 ∧
      carry (columnSum m M) (M-9)=0 ∧ carry (columnSum m M) (M-10)=0 ∧
      carry (columnSum m M) 9=1 ∧ carry (columnSum m M) 10=1 ∧
      carry (columnSum l L) (L-10)=1 ∧ carry (columnSum l L) 10=0 ∧
      EighteenNextCases (columnSum m M 10) (columnSum l L 10)
        (columnSum k K 10) (columnSum j J 10) (columnSum h H 10)
        (columnSum d n 10) (carry (columnSum k K) (K-11))
        (carry (columnSum j J) (J-10)) (carry (columnSum h H) (H-11))
        (carry (columnSum d n) (n-10)) ∧
      carry (columnSum l L) (L-11)=1 ∧
      carry (columnSum m M) 11=0 ∧ carry (columnSum l L) 11=1 ∧
      carry (columnSum k K) 11=1 ∧ carry (columnSum h H) 11=1 ∧
      carry (columnSum j J) 11=carry (columnSum j J) (J-10) ∧
      carry (columnSum d n) 11=carry (columnSum d n) (n-10) := by
  have retained := actual_first_k_next_cases
    t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ
    adR adP zeroR zeroP mapG mapR mapP cut nine K k canK headK nextK mapK
  have earlier := retained.1
  have imageK := retained.2.1
  have nextCases := retained.2.2.1
  have lowK10 := retained.2.2.2.1
  have lowG10 := retained.2.2.2.2.2
  have lowJ10 := earlier.2.2.1
  have lowH10 := earlier.2.2.2.1
  have noSeventeen :=
    Direct196Overflow.COneAOneG47FirstKSeventeen.actual_first_k_tenth_ne_seventeen
      (t-3) K k canK headK imageK.1 imageK.2.1
  have selected :
      columnSum k K 9=18 ∧ columnSum j J 9=17 ∧
      columnSum h H 9=7 ∧ columnSum d n 9=16 ∧ r 9=9 ∧
      carry (columnSum k K) (K-10)=1 ∧ carry (columnSum h H) (H-10)=1 := by
    have choices := nextCases
    unfold FirstKNextCases at choices
    rcases choices with firstCase | secondCase | finalCase
    · exact False.elim (noSeventeen firstCase.1)
    · exact False.elim (noSeventeen secondCase.1)
    · rcases finalCase with ⟨kValue,jValue,hValue,gValue,rValue,kFar,hFar,gFar⟩
      exact ⟨kValue,jValue,hValue,gValue,rValue,kFar,hFar⟩
  rcases selected with ⟨kEighteen,jSeventeen,hSeven9,gSixteen9,rNine,kFar10,hFar10⟩
  rcases earlier.1 with ⟨history,rEight,pSeven,pEight,cutNine,rStock⟩
  rcases history with
    ⟨_canG,_canH,_canJ,_nextH,_nextJ,_mapH,_mapJ,_headG,room,_clock,
      _headH,zeroH,exactH,oneJ,exactJ,_j0,_jSixCuts,_jSeven,_jEight,
      _hSeven,_hEight,_gSeven,gEight,_low7H,_far7H,_low8H,_far8H,
      _low9H,_far9H,_jLowEight,_jFarSeven,_jFarEight,_jLowNine,_jFarNine,
      _gLowSeven,_gLowEight,_gLowNine,_gFarSeven,_gFarEight⟩
  have adG := canonical_admissible _ _ _ canG
  have adH := canonical_admissible _ _ _ canH
  have adJ := canonical_admissible _ _ _ canJ
  have adK := canonical_admissible _ _ _ canK
  have g0 : columnSum d n 0=10 :=
    congrArg (fun w : List Nat => w.getD 0 0) headG
  have k0 : columnSum k K 0=7 :=
    congrArg (fun w : List Nat => w.getD 0 0) headK
  have growingG := OverflowNormalizationNine.outer_large_overflow
    (columnSum d n) n adG (by omega)
  have zeroK := outer_small_no_overflow (columnSum k K) K adK (by omega)
  have exactK : K=J := by
    simpa only [nextWidth,zeroK,if_true] using nextK
  have paired := growing_paired_nine_advance n 9
    (columnSum d n) r p current (by decide) (by omega)
    adG adR adP growingG zeroR zeroP mapG mapR mapP cutNine
    (Or.inl gEight) rNine
  rcases paired with ⟨rTen,pNine,pTen,cutEleven,_gNineCases,gTenCases⟩
  have nextBounds := one_zero_cut_advance (n+1) 11 r p current
    (by omega) adR adP zeroR zeroP mapR mapP cutEleven
  have lastEmission := reuseG47FirstKLift[growing_emission]
    (columnSum d n) n 11 adG (by decide) (by omega) growingG
  rw [mapG 11 (by omega),show (11:Nat)-1=10 by decide] at lastEmission
  have lastBit := carry_bounded (columnSum d n) n adG.2.2.1 (n-11) (by omega)
  have lowerR11 : 1≤r 11 := by
    rcases gTenCases with two | eleven
    · rw [two] at lastEmission
      omega
    · rw [eleven] at lastEmission
      omega
  obtain ⟨roomK,clockK,l,m,L,M,canL,canM,nextL,nextM,mapL,mapM,
    sameL,growingWidth,headL,memberM,mZero,mSix,zeroL,oneM,
    lSeven,lEight,lNine,lowL9,farL9,mSeven,mEight,mNine,
    farM8,farM9,farM10,lowM9,lowM10⟩ :=
    Direct196Overflow.COneAOneG47FirstKOlder.actual_first_k_high_middle_state
      (t-3) K k canK headK imageK.1 imageK.2.1 (by omega)
  rw [show t-3-1=t-4 by omega] at canL
  rw [show t-3-2=t-5 by omega] at canM
  have adL := canonical_admissible _ _ _ canL
  have adM := canonical_admissible _ _ _ canM
  have lowL10 : carry (columnSum l L) 10=0 := by
    change (columnSum l L 9+carry (columnSum l L) 9)/10=0
    rw [lNine,lowL9]
  have emitted9L := folded_emission_no_overflow (columnSum l L) L 9
    (by omega) adL.2.2.2.1 zeroL
  rw [mapL 9 (by omega),kEighteen,lNine,lowL9,
    show L-1-9=L-10 by omega] at emitted9L
  have farL10 : carry (columnSum l L) (L-10)=1 := by
    have bit := carry_bounded (columnSum l L) L adL.2.2.1 (L-10) (by omega)
    omega
  have reverseM := (folded_carry_transition (columnSum m M) M 10
    (by omega) adM.2.2.2.1).2
  rw [farM10,show M-1-10=M-11 by omega] at reverseM
  have emittedM := reuseG47FirstKLift[growing_emission]
    (columnSum m M) M 10 adM (by decide) (by omega) oneM
  rw [mapM 10 (by omega),lowM10,farM10,
    show (10:Nat)-1=9 by decide,mNine] at emittedM
  simp only [Nat.add_zero,show (9:Nat)%10=9 by decide] at emittedM
  have reverseL := (folded_carry_transition (columnSum l L) L 10
    (by omega) adL.2.2.2.1).2
  rw [farL10,show L-1-10=L-11 by omega] at reverseL
  have emittedL := folded_emission_no_overflow (columnSum l L) L 10
    (by omega) adL.2.2.2.1 zeroL
  rw [mapL 10 (by omega),lowL10,show L-1-10=L-11 by omega] at emittedL
  simp only [Nat.add_zero] at emittedL
  have reverseK := (folded_carry_transition (columnSum k K) K 10
    (by omega) adK.2.2.2.1).2
  rw [kFar10,show K-1-10=K-11 by omega] at reverseK
  have emittedK := folded_emission_no_overflow (columnSum k K) K 10
    (by omega) adK.2.2.2.1 zeroK
  rw [mapK 10 (by omega),lowK10,show K-1-10=K-11 by omega] at emittedK
  have reverseJ := (folded_carry_transition (columnSum j J) J 10
    (by omega) adJ.2.2.2.1).2
  rw [show J-1-10=J-11 by omega] at reverseJ
  have emittedJ := reuseG47FirstKLift[growing_emission]
    (columnSum j J) J 10 adJ (by decide) (by omega) oneJ
  rw [mapJ 10 (by omega),lowJ10,
    show (10:Nat)-1=9 by decide,jSeventeen] at emittedJ
  have reverseH := (folded_carry_transition (columnSum h H) H 10
    (by omega) adH.2.2.2.1).2
  rw [hFar10,show H-1-10=H-11 by omega] at reverseH
  have emittedH := folded_emission_no_overflow (columnSum h H) H 10
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH 10 (by omega),lowH10,show H-1-10=H-11 by omega] at emittedH
  simp only [Nat.add_zero] at emittedH
  have emittedG := reuseG47FirstKLift[growing_emission]
    (columnSum d n) n 10 adG (by decide) (by omega) growingG
  rw [mapG 10 (by omega),rTen,lowG10,
    show (10:Nat)-1=9 by decide,gSixteen9] at emittedG
  have coupled := eighteen_next_nat
    (columnSum m M 10) (columnSum l L 10) (columnSum k K 10)
    (columnSum j J 10) (columnSum h H 10) (columnSum d n 10)
    (carry (columnSum m M) (M-11)) (carry (columnSum l L) (L-11))
    (carry (columnSum k K) (K-11)) (carry (columnSum j J) (J-10))
    (carry (columnSum j J) (J-11)) (carry (columnSum h H) (H-11))
    (carry (columnSum d n) (n-10))
    (adM.2.2.1 10 (by omega)) (adL.2.2.1 10 (by omega))
    (adK.2.2.1 10 (by omega)) (adJ.2.2.1 10 (by omega))
    (adH.2.2.1 10 (by omega)) (adG.2.2.1 10 (by omega))
    (carry_bounded (columnSum m M) M adM.2.2.1 (M-11) (by omega))
    (carry_bounded (columnSum l L) L adL.2.2.1 (L-11) (by omega))
    (carry_bounded (columnSum k K) K adK.2.2.1 (K-11) (by omega))
    (carry_bounded (columnSum j J) J adJ.2.2.1 (J-10) (by omega))
    (carry_bounded (columnSum j J) J adJ.2.2.1 (J-11) (by omega))
    (carry_bounded (columnSum h H) H adH.2.2.1 (H-11) (by omega))
    (carry_bounded (columnSum d n) n adG.2.2.1 (n-10) (by omega))
    reverseM emittedM reverseL emittedL reverseK emittedK
    reverseJ emittedJ reverseH emittedH emittedG gTenCases
  have ordinaryM := (folded_carry_transition (columnSum m M) M 10
    (by omega) adM.2.2.2.1).1
  have ordinaryL := (folded_carry_transition (columnSum l L) L 10
    (by omega) adL.2.2.2.1).1
  have ordinaryK := (folded_carry_transition (columnSum k K) K 10
    (by omega) adK.2.2.2.1).1
  have ordinaryJ := (folded_carry_transition (columnSum j J) J 10
    (by omega) adJ.2.2.2.1).1
  have ordinaryH := (folded_carry_transition (columnSum h H) H 10
    (by omega) adH.2.2.2.1).1
  have ordinaryG := (folded_carry_transition (columnSum d n) n 10
    (by omega) adG.2.2.2.1).1
  rw [lowM10] at ordinaryM
  rw [lowL10] at ordinaryL
  rw [lowK10] at ordinaryK
  rw [lowJ10] at ordinaryJ
  rw [lowH10] at ordinaryH
  rw [lowG10] at ordinaryG
  have ports :
      carry (columnSum m M) 11=0 ∧ carry (columnSum l L) 11=1 ∧
      carry (columnSum k K) 11=1 ∧ carry (columnSum h H) 11=1 ∧
      carry (columnSum j J) 11=carry (columnSum j J) (J-10) ∧
      carry (columnSum d n) 11=carry (columnSum d n) (n-10) := by
    have choices := coupled.2
    unfold EighteenNextCases at choices
    rcases choices with branch | branch | branch | branch
    all_goals
      rcases branch with ⟨mValue,lValue,kValue,jValue,hValue,gValue,kPort,jPort,hPort,gPort⟩
      rw [mValue] at ordinaryM
      rw [lValue] at ordinaryL
      rw [kValue] at ordinaryK
      rw [jValue] at ordinaryJ
      rw [hValue] at ordinaryH
      rw [gValue] at ordinaryG
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨retained,kEighteen,jSeventeen,hSeven9,gSixteen9,rNine,
    rTen,pNine,pTen,cutEleven,⟨lowerR11,nextBounds.1⟩,
    roomK,clockK,l,m,L,M,canL,canM,nextL,nextM,mapL,mapM,
    sameL,growingWidth,headL,memberM,mZero,mSix,zeroL,oneM,
    lSeven,lEight,lNine,lowL9,farL9,mSeven,mEight,mNine,
    farM8,farM9,farM10,lowM9,lowM10,farL10,lowL10,coupled.2,coupled.1,ports⟩

#print axioms EighteenNextCases
#print axioms actual_first_k_eighteen_next_cases
end Direct196Overflow.COneAOneG47FirstKEighteen
