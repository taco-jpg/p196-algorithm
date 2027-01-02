import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightSeventhHistory
import P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction

/-! SOURCE_ONLY_UNCOMPILED. A SAME-history continuation for the
source fifth-eight, sixth-ten arm. The original widths and return remain explicit. -/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory

open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenSmallFourthRestriction
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightSeventhHistory
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem sixth_ten_profile
    (e u v x y en vn xn yn : Nat)
    (eChoice : e=7 ∨ e=8) (uLower : 15≤u) (uUpper : u≤17)
    (uv : u=v+1) (xLower : 9≤x) (xUpper : x≤14) (yUpper : y≤9)
    (enBit : en≤1) (vnBit : vn≤1) (xnBit : xn≤1) (ynBit : yn≤1)
    (eu : u=2*e+1+en)
    (vx : x+20=2*v+1+vn)
    (xy : y+20=2*x+1+xn)
    (ys : 10+10*((y+1)/10)=2*y+1+yn)
    (yReverse : 0=(y+yn)/10) :
    e=7 ∧ en=1 ∧ u=16 ∧ v=15 ∧ vn=0 ∧
      x=11 ∧ xn=1 ∧ y=4 ∧ yn=1 := by
  rcases eChoice with seven | eight <;> omega

private theorem seventh_ten_profiles
    (e u uh v x y z en un vn xn yn : Nat)
    (eBound : e≤12) (uBound : u≤18)
    (enBit : en≤1) (unBit : un≤1) (vnBit : vn≤1)
    (xnBit : xn≤1) (ynBit : yn≤1)
    (eReverse : 1=(e+en)/10)
    (uReverse : uh=(u+un)/10)
    (vReverse : 0=(v+vn)/10)
    (xReverse : 1=(x+xn)/10)
    (yReverse : 1=(y+yn)/10)
    (eu : u=e%10+(e+en)%10)
    (uv : v=(u+1)%10+(16+uh)%10)
    (vx : x=(v+1)%10+(v+vn)%10)
    (xy : y=(x+1)%10+(x+xn)%10)
    (ys : z=y%10+(y+yn)%10)
    (choices : z=8 ∨ z=17) :
    (z=8 ∧ e=9 ∧ en=1 ∧ u=9 ∧ uh=1 ∧ un=1 ∧
      v=7 ∧ vn=1 ∧ x=16 ∧ xn=1 ∧ y=14 ∧ yn=0) ∨
    (z=8 ∧ e=10 ∧ en=0 ∧ u=0 ∧ uh=0 ∧
      v=7 ∧ vn=1 ∧ x=16 ∧ xn=1 ∧ y=14 ∧ yn=0) ∨
    (z=17 ∧ e=10 ∧ en=1 ∧ u=1 ∧ uh=0 ∧
      v=8 ∧ vn=1 ∧ x=18 ∧ xn=1 ∧ y=18 ∧ yn=1) := by
  have uhBit : uh≤1 := by omega
  rcases choices with eight | seventeen
  · by_cases neutral : e=9
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

private theorem seventh_neutral_eighth_impossible
    (e u v en un vn : Nat)
    (eBound : e≤18) (enBit : en≤1) (unBit : un≤1) (vnBit : vn≤1)
    (eReverse : 1=(e+en)/10)
    (uReverse : 1=(u+un)/10)
    (vReverse : 1=(v+vn)/10)
    (eu : u=e%10+(e+en)%10)
    (uv : v=(u+1)%10) : False := by
  omega

private theorem seventh_seventeen_eighth_impossible
    (v x y vn xn yn : Nat)
    (vBound : v≤11) (vnBit : vn≤1) (xnBit : xn≤1) (ynBit : yn≤1)
    (vReverse : 1=(v+vn)/10)
    (xReverse : 1=(x+xn)/10)
    (yReverse : 1=(y+yn)/10)
    (vx : x=v%10+(v+vn)%10)
    (xy : y=(x+1)%10+(x+xn)%10) : False := by
  omega

private theorem eighth_upstream_profile
    (e u uh v x y z en un vn xn yn : Nat)
    (eLower : 7≤e) (eBound : e≤18) (uBound : u≤18)
    (enBit : en≤1) (unBit : un≤1) (vnBit : vn≤1)
    (xnBit : xn≤1) (ynBit : yn≤1)
    (eReverse : 0=(e+en)/10)
    (uReverse : uh=(u+un)/10)
    (vReverse : 1=(v+vn)/10)
    (xReverse : 1=(x+xn)/10)
    (eu : u=(e+1)%10+(e+en)%10)
    (uv : v=u%10+uh)
    (vx : x=v%10+(v+vn)%10)
    (xy : y=(x+1)%10+(x+xn)%10)
    (ys : z=(y+1)%10+(y+yn)%10) :
    (e=8 ∨ e=9) ∧ v=9 ∧ vn=1 ∧ x=9 ∧ xn=1 ∧ y=0 ∧ z=1+yn ∧
    (e=8 → en=1 ∧ u=18 ∧ uh=1) ∧
    (e=9 → en=0 ∧ u=9 ∧ uh=0 ∧ un=0) := by
  have uhBit : uh≤1 := by omega
  have vBound : v≤10 := by omega
  have fixed : v=9 ∧ vn=1 ∧ x=9 ∧ xn=1 ∧ y=0 := by omega
  obtain ⟨vNine,vnOne,xNine,xnOne,yZero⟩ := fixed
  refine ⟨?_,vNine,vnOne,xNine,xnOne,yZero,?_,?_,?_⟩
  · omega
  · omega
  · intro eight
    omega
  · intro nine
    omega

private theorem eighth_outgoing_profile
    (z sh p pn r rn q : Nat)
    (zLower : 1≤z) (zUpper : z≤2) (shBit : sh≤1)
    (pnBit : pn≤1) (rnBit : rn≤1)
    (pMap : p=z+8+sh)
    (pReverse : 1=(p+pn)/10)
    (rMap : r=p%10+(p+pn)%10)
    (rReverse : 1=(r+rn)/10)
    (qMap : q=(r+1)%10+(r+rn)%10) :
    z=1 ∧ sh=0 ∧ p=9 ∧ pn=1 ∧ r=9 ∧ rn=1 ∧ q=0 := by
  omega

theorem refine_supplied_zero_seventeen_one_eight_ten_eighth
    (b s r W L : Nat) (Q B : Nat → Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (one : ActualColumns r 4=1)
    (eight : ActualColumns r 5=8)
    (ten : ActualColumns r 6=10) :
    ((((((FreshFourteenSmallFourthPortsData b s r W ∧
      6≤ActualWidth b ∧
      carry (ActualColumns (b+1)) (ActualWidth s-4)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-4)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-4)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-4)=0 ∧
      ActualColumns (b+1) 4=9 ∧
      ActualColumns s 4=9 ∧
      (ActualColumns b 4=9 ∨ ActualColumns b 4=18) ∧
      (ActualColumns b 4=9 →
        carry (ActualColumns b) (ActualWidth b-4)=0 ∧
        carry (ActualColumns b) (ActualWidth b-5)=0) ∧
      (ActualColumns b 4=18 →
        carry (ActualColumns b) (ActualWidth b-4)=1) ∧
      (wordPrefix (ActualColumns b) 5=[14,3,11,0,9] ∨
        wordPrefix (ActualColumns b) 5=[14,3,11,0,18]) ∧
      ActualColumns (s+1) 4≤15 ∧
      ActualColumns (s+2) 4≤11 ∧
      ActualColumns (s+3) 4≤4 ∧
      ActualColumns r 4≤9) ∧
      ActualColumns r 4≤6) ∧
    (FreshFourteenSmallFourthPortsData b s r W ∧
      SourceNineSeventeenSmallFourthData (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
      ActualColumns b 3=0 ∧
      (ActualColumns r 4=1 ∨ ActualColumns r 4=3 ∨ ActualColumns r 4=5 ∨
        ActualColumns r 4=7 ∨ ActualColumns r 4=8)) ∧
    (ActualColumns r 4=1 ∨ ActualColumns r 4=3 ∨ ActualColumns r 4=5)) ∧
    (ReturnRows (ActualWidth r) W L (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
    ReturnInteriorAt (ActualWidth r) W (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2 ∧
    (ActualColumns r) 2=9 ∧ (ActualColumns r) 3=17 ∧ (ActualColumns r) 4=1 ∧
    (ActualColumns (r+1)) 2=17 ∧ (ActualColumns (r+2)) 2=14 ∧ Q 2=9 ∧
    carry (ActualColumns r) ((ActualWidth r)-4)=0 ∧ carry (ActualColumns r) 4=1 ∧ carry (ActualColumns r) 5=0 ∧
    (ActualColumns (r+1)) 3=7 ∧ (ActualColumns (r+1)) 4=9 ∧ carry (ActualColumns (r+1)) (W-4)=1 ∧ carry (ActualColumns (r+1)) (W-5)=1 ∧
    (ActualColumns (r+2)) 3=16 ∧ (ActualColumns (r+2)) 4=9 ∧ carry (ActualColumns (r+2)) (W-4)=1 ∧ carry (ActualColumns (r+2)) (W-5)=1 ∧
    Q 3=14 ∧ Q 4=0 ∧
    ((ActualColumns r) 5=8 ∨ (ActualColumns r) 5=17) ∧ (ActualColumns (r+1)) 5=9 ∧ (ActualColumns (r+2)) 5=9 ∧ Q 5=0 ∧
    carry (ActualColumns (r+1)) (W-6)=1 ∧ carry (ActualColumns (r+2)) (W-6)=1 ∧
    ((ActualColumns r) 5=8 → carry (ActualColumns r) ((ActualWidth r)-5)=0) ∧
    ((ActualColumns r) 5=17 → carry (ActualColumns r) ((ActualWidth r)-5)=1))) ∧
    9≤ActualWidth b ∧
    carry (ActualColumns s) (ActualWidth s-4)=0 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-5)=1 ∧
    carry (ActualColumns s) (ActualWidth s-5)=0 ∧
    carry (ActualColumns (s+1)) (ActualWidth r-5)=1 ∧
    carry (ActualColumns (s+2)) (ActualWidth r-5)=1 ∧
    carry (ActualColumns (s+3)) (ActualWidth r-5)=1 ∧
    ActualColumns (s+1) 4=14 ∧
    ActualColumns (s+2) 4=9 ∧
    ActualColumns (s+3) 4=0 ∧
    (ActualColumns r 5=8 →
      ActualColumns (b+1) 5=14 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-6)=0 ∧
      ActualColumns s 5=8 ∧
      ActualColumns (s+1) 5=17 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-6)=1 ∧
      ActualColumns (s+2) 5=16 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-6)=1 ∧
      ActualColumns (s+3) 5=14 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-6)=0) ∧
    (ActualColumns r 5=17 →
      (ActualColumns (b+1) 5=9 ∨ ActualColumns (b+1) 5=14) ∧
      carry (ActualColumns (b+1)) (ActualWidth s-6)=1 ∧
      ActualColumns s 5=9 ∧
      carry (ActualColumns s) (ActualWidth s-6)=0 ∧
      ActualColumns (s+1) 5=18 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-6)=1 ∧
      ActualColumns (s+2) 5=18 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-6)=1 ∧
      ActualColumns (s+3) 5=18 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-6)=1)) ∧
    13≤ActualWidth b ∧
    (ActualColumns b 5=5 ∨ ActualColumns b 5=14) ∧
    (ActualColumns b 6=2 ∨ ActualColumns b 6=3 ∨
      ActualColumns b 6=11 ∨ ActualColumns b 6=12) ∧
    carry (ActualColumns s) (ActualWidth s-6)=1 ∧
    (ActualColumns (b+1) 6=7 ∨ ActualColumns (b+1) 6=8) ∧
    15≤ActualColumns s 6 ∧ ActualColumns s 6≤17 ∧
    ActualColumns s 6=ActualColumns (s+1) 6+1 ∧
    14≤ActualColumns (s+1) 6 ∧ ActualColumns (s+1) 6≤16 ∧
    9≤ActualColumns (s+2) 6 ∧ ActualColumns (s+2) 6≤14 ∧
    ActualColumns (s+3) 6≤9 ∧
    1≤ActualColumns r 6 ∧
    (ActualColumns r 6=1 →
      ActualColumns (b+1) 6=7 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-7)=0 ∧
      ActualColumns s 6=15 ∧
      ActualColumns (s+1) 6=14 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-7)=0 ∧
      ActualColumns (s+2) 6=9 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-7)=1 ∧
      ActualColumns (s+3) 6=0 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-7)=0)) ∧
    ActualColumns (b+1) 6=7 ∧ ActualColumns s 6=16 ∧
    ActualColumns (s+1) 6=15 ∧ ActualColumns (s+2) 6=11 ∧ ActualColumns (s+3) 6=4 ∧
    (ActualColumns b 6=2 ∨ ActualColumns b 6=11) ∧
    ActualColumns r 7=8 ∧ ActualColumns (b+1) 7=10 ∧ ActualColumns s 7=0 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-8)=0 ∧
    carry (ActualColumns s) (ActualWidth s-7)=0 ∧
    (ActualColumns b 7=8 ∨ ActualColumns b 7=17) ∧
    ActualColumns (s+1) 7=7 ∧ ActualColumns (s+2) 7=16 ∧ ActualColumns (s+3) 7=14 ∧
    (ActualColumns (b+1) 8=8 ∨ ActualColumns (b+1) 8=9) ∧
    ActualColumns (s+1) 8=9 ∧ ActualColumns (s+2) 8=9 ∧ ActualColumns (s+3) 8=0 ∧
    ActualColumns r 8=1 ∧ carry (ActualColumns (s+3)) (ActualWidth r-9)=0 ∧
    ActualColumns (r+1) 8=9 ∧ ActualColumns (r+2) 8=9 ∧ Q 8=0 ∧
    carry (ActualColumns (r+1)) (W-9)=1 ∧
    carry (ActualColumns (r+2)) (W-9)=1 ∧
    (ActualColumns (b+1) 8=8 →
      carry (ActualColumns (b+1)) (ActualWidth s-9)=1 ∧ ActualColumns s 8=18 ∧
      carry (ActualColumns s) (ActualWidth s-8)=1) ∧
    (ActualColumns (b+1) 8=9 →
      carry (ActualColumns (b+1)) (ActualWidth s-9)=0 ∧ ActualColumns s 8=9 ∧
      carry (ActualColumns s) (ActualWidth s-8)=0 ∧
      carry (ActualColumns s) (ActualWidth s-9)=0) := by
  have kept := refine_supplied_zero_seventeen_one_eight_seventh
    b s r W L Q B ports rows event zero seventeen one eight
  obtain ⟨sourceRoom,bFiveChoices,bSixChoices,uHighSix,eSixChoices,
    uLower,uUpper,uvSixRelation,vLower,vUpper,xLower,xUpper,yUpper,
    _sLower,_oneProfile⟩ := kept.2
  obtain ⟨_roomNine,_uHighFour,_eHighFive,_uHighFive,
    _vHighFive,_xHighFive,_yHighFive,_vFour,_xFour,_yFour,
    eightProfile,_seventeenProfile⟩ := kept.1.2
  obtain ⟨eFive,eHighSix,uFive,vFive,vHighSix,xFive,xHighSix,yFive,yHighSix⟩ :=
    eightProfile eight
  have generic := kept.1.1.2
  have nine := generic.2.2.1
  have outgoing := supplied_source_nine_seventeen_one_sixth_ten_seventh
    (ActualWidth r) W L (ActualColumns r) (ActualColumns (r+1))
    (ActualColumns (r+2)) Q B rows event nine seventeen one ten
  obtain ⟨_generic,pSix,rSix,_qSix,_pHighSeven,_rHighSeven,
    choices,pSeven,rSeven,_qSeven,pHighEight,rHighEight,_sEight,_sSeventeen⟩ := outgoing
  have history := ports.1.1.2.1
  have cells := ports.1.1.2.2.1
  obtain ⟨time,_uHead,_vHead,_xHead,_yHead,_rHead,
    uGrowing,vFlat,xFlat,yFlat,_vHigh,_xHigh,_yHigh,_width⟩ :=
    ports.1.1.1.2.1.1
  obtain ⟨sourceTime,_bHead,_eHead,bGrowing,eFlat,_oldSourceWidth⟩ :=
    ports.1.1.1.1
  have sourceWidth := cells.sourceWidth
  have nextWidth := cells.nextWidth
  have bAd := history.2.1 b (by omega)
  have eAd := history.2.1 (b+1) (by omega)
  have uAd := history.2.1 s (by omega)
  have vAd := history.2.1 (s+1) (by omega)
  have xAd := history.2.1 (s+2) (by omega)
  have yAd := history.2.1 (s+3) (by omega)
  change carry (ActualColumns b) (ActualWidth b)=1 at bGrowing
  change carry (ActualColumns (b+1)) (ActualWidth (b+1))=0 at eFlat
  change carry (ActualColumns s) (ActualWidth s)=1 at uGrowing
  change carry (ActualColumns (s+1)) (ActualWidth (s+1))=0 at vFlat
  change carry (ActualColumns (s+2)) (ActualWidth (s+2))=0 at xFlat
  change carry (ActualColumns (s+3)) (ActualWidth (s+3))=0 at yFlat
  rw [cells.middleWidth] at eAd eFlat
  rw [cells.vWidth] at vAd vFlat
  rw [cells.xWidth] at xAd xFlat
  rw [cells.yWidth] at yAd yFlat
  have bMap := history.2.2.1 b (by omega)
  have eMap := history.2.2.1 (b+1) (by omega)
  have uMap := history.2.2.1 s (by omega)
  have vMap := history.2.2.1 (s+1) (by omega)
  have xMap := history.2.2.1 (s+2) (by omega)
  have yMap := history.2.2.1 (s+3) (by omega)
  have uTime : (b+1)+1=s := by omega
  have xTime : (s+1)+1=s+2 := by omega
  have yTime : (s+2)+1=s+3 := by omega
  have finalTime : (s+3)+1=r := by omega
  have beMap : ∀j,j<ActualWidth s →
      nextColumns (ActualColumns b) (ActualWidth b) j=ActualColumns (b+1) j := by
    intro j room
    exact (bMap.2 j (by rw [cells.middleWidth]; exact room)).symm
  have uvMap : ∀j,j<ActualWidth r →
      nextColumns (ActualColumns s) (ActualWidth s) j=ActualColumns (s+1) j := by
    intro j room
    exact (uMap.2 j (by rw [cells.vWidth]; exact room)).symm
  have bBit := carry_bounded (ActualColumns b) (ActualWidth b) bAd.2.2.1
  have bCut6 : ActualWidth b-1-6=ActualWidth b-7 := by omega
  have bCut7 : ActualWidth b-1-7=ActualWidth b-8 := by omega
  have bCut8 : ActualWidth b-1-8=ActualWidth b-9 := by omega
  have bReverse6 := (folded_carry_transition (ActualColumns b) (ActualWidth b) 6
    (by omega) bAd.2.2.2.1).2
  rw [bCut6] at bReverse6
  have bReverse7 := (folded_carry_transition (ActualColumns b) (ActualWidth b) 7
    (by omega) bAd.2.2.2.1).2
  rw [bCut7] at bReverse7
  have bReverse8 := (folded_carry_transition (ActualColumns b) (ActualWidth b) 8
    (by omega) bAd.2.2.2.1).2
  rw [bCut8] at bReverse8
  have eBit := carry_bounded (ActualColumns (b+1)) (ActualWidth s) eAd.2.2.1
  have eCut6 : ActualWidth s-1-6=ActualWidth s-7 := by omega
  have eCut7 : ActualWidth s-1-7=ActualWidth s-8 := by omega
  have eCut8 : ActualWidth s-1-8=ActualWidth s-9 := by omega
  have eReverse6 := (folded_carry_transition (ActualColumns (b+1)) (ActualWidth s) 6
    (by omega) eAd.2.2.2.1).2
  rw [eCut6] at eReverse6
  have eReverse7 := (folded_carry_transition (ActualColumns (b+1)) (ActualWidth s) 7
    (by omega) eAd.2.2.2.1).2
  rw [eCut7] at eReverse7
  have eReverse8 := (folded_carry_transition (ActualColumns (b+1)) (ActualWidth s) 8
    (by omega) eAd.2.2.2.1).2
  rw [eCut8] at eReverse8
  have uBit := carry_bounded (ActualColumns s) (ActualWidth s) uAd.2.2.1
  have uCut6 : ActualWidth s-1-6=ActualWidth s-7 := by omega
  have uCut7 : ActualWidth s-1-7=ActualWidth s-8 := by omega
  have uCut8 : ActualWidth s-1-8=ActualWidth s-9 := by omega
  have uReverse6 := (folded_carry_transition (ActualColumns s) (ActualWidth s) 6
    (by omega) uAd.2.2.2.1).2
  rw [uCut6] at uReverse6
  have uReverse7 := (folded_carry_transition (ActualColumns s) (ActualWidth s) 7
    (by omega) uAd.2.2.2.1).2
  rw [uCut7] at uReverse7
  have uReverse8 := (folded_carry_transition (ActualColumns s) (ActualWidth s) 8
    (by omega) uAd.2.2.2.1).2
  rw [uCut8] at uReverse8
  have vBit := carry_bounded (ActualColumns (s+1)) (ActualWidth r) vAd.2.2.1
  have vCut6 : ActualWidth r-1-6=ActualWidth r-7 := by omega
  have vCut7 : ActualWidth r-1-7=ActualWidth r-8 := by omega
  have vCut8 : ActualWidth r-1-8=ActualWidth r-9 := by omega
  have vReverse6 := (folded_carry_transition (ActualColumns (s+1)) (ActualWidth r) 6
    (by omega) vAd.2.2.2.1).2
  rw [vCut6] at vReverse6
  have vReverse7 := (folded_carry_transition (ActualColumns (s+1)) (ActualWidth r) 7
    (by omega) vAd.2.2.2.1).2
  rw [vCut7] at vReverse7
  have vReverse8 := (folded_carry_transition (ActualColumns (s+1)) (ActualWidth r) 8
    (by omega) vAd.2.2.2.1).2
  rw [vCut8] at vReverse8
  have xBit := carry_bounded (ActualColumns (s+2)) (ActualWidth r) xAd.2.2.1
  have xCut6 : ActualWidth r-1-6=ActualWidth r-7 := by omega
  have xCut7 : ActualWidth r-1-7=ActualWidth r-8 := by omega
  have xCut8 : ActualWidth r-1-8=ActualWidth r-9 := by omega
  have xReverse6 := (folded_carry_transition (ActualColumns (s+2)) (ActualWidth r) 6
    (by omega) xAd.2.2.2.1).2
  rw [xCut6] at xReverse6
  have xReverse7 := (folded_carry_transition (ActualColumns (s+2)) (ActualWidth r) 7
    (by omega) xAd.2.2.2.1).2
  rw [xCut7] at xReverse7
  have xReverse8 := (folded_carry_transition (ActualColumns (s+2)) (ActualWidth r) 8
    (by omega) xAd.2.2.2.1).2
  rw [xCut8] at xReverse8
  have yBit := carry_bounded (ActualColumns (s+3)) (ActualWidth r) yAd.2.2.1
  have yCut6 : ActualWidth r-1-6=ActualWidth r-7 := by omega
  have yCut7 : ActualWidth r-1-7=ActualWidth r-8 := by omega
  have yCut8 : ActualWidth r-1-8=ActualWidth r-9 := by omega
  have yReverse6 := (folded_carry_transition (ActualColumns (s+3)) (ActualWidth r) 6
    (by omega) yAd.2.2.2.1).2
  rw [yCut6] at yReverse6
  have yReverse7 := (folded_carry_transition (ActualColumns (s+3)) (ActualWidth r) 7
    (by omega) yAd.2.2.2.1).2
  rw [yCut7] at yReverse7
  have yReverse8 := (folded_carry_transition (ActualColumns (s+3)) (ActualWidth r) 8
    (by omega) yAd.2.2.2.1).2
  rw [yCut8] at yReverse8
  have eFlatMap (i : Nat) (room : i<ActualWidth s) :
      ActualColumns s i=(ActualColumns (b+1) i+carry (ActualColumns (b+1)) i)%10+
        (ActualColumns (b+1) i+carry (ActualColumns (b+1)) (ActualWidth s-1-i))%10 := by
    have mapped := eMap.2 i (by rw [uTime]; exact room)
    rw [uTime,cells.middleWidth] at mapped
    have equation := folded_emission_no_overflow (ActualColumns (b+1)) (ActualWidth s) i
      room eAd.2.2.2.1 eFlat
    rw [←mapped] at equation
    exact equation
  have eFlatLinear (i : Nat) (room : i<ActualWidth s) :
      ActualColumns s i+10*(carry (ActualColumns (b+1)) (i+1)+carry (ActualColumns (b+1)) (ActualWidth s-i))=
        2*ActualColumns (b+1) i+carry (ActualColumns (b+1)) i+carry (ActualColumns (b+1)) (ActualWidth s-1-i) := by
    have mapped := eMap.2 i (by rw [uTime]; exact room)
    rw [uTime,cells.middleWidth] at mapped
    have equation := next_column_no_overflow (ActualColumns (b+1)) (ActualWidth s) i
      room eAd.2.2.2.1 eFlat
    rw [←mapped] at equation
    exact equation
  have vFlatMap (i : Nat) (room : i<ActualWidth r) :
      ActualColumns (s+2) i=(ActualColumns (s+1) i+carry (ActualColumns (s+1)) i)%10+
        (ActualColumns (s+1) i+carry (ActualColumns (s+1)) (ActualWidth r-1-i))%10 := by
    have mapped := vMap.2 i (by rw [xTime,cells.xWidth]; exact room)
    rw [xTime,cells.vWidth] at mapped
    have equation := folded_emission_no_overflow (ActualColumns (s+1)) (ActualWidth r) i
      room vAd.2.2.2.1 vFlat
    rw [←mapped] at equation
    exact equation
  have vFlatLinear (i : Nat) (room : i<ActualWidth r) :
      ActualColumns (s+2) i+10*(carry (ActualColumns (s+1)) (i+1)+carry (ActualColumns (s+1)) (ActualWidth r-i))=
        2*ActualColumns (s+1) i+carry (ActualColumns (s+1)) i+carry (ActualColumns (s+1)) (ActualWidth r-1-i) := by
    have mapped := vMap.2 i (by rw [xTime,cells.xWidth]; exact room)
    rw [xTime,cells.vWidth] at mapped
    have equation := next_column_no_overflow (ActualColumns (s+1)) (ActualWidth r) i
      room vAd.2.2.2.1 vFlat
    rw [←mapped] at equation
    exact equation
  have xFlatMap (i : Nat) (room : i<ActualWidth r) :
      ActualColumns (s+3) i=(ActualColumns (s+2) i+carry (ActualColumns (s+2)) i)%10+
        (ActualColumns (s+2) i+carry (ActualColumns (s+2)) (ActualWidth r-1-i))%10 := by
    have mapped := xMap.2 i (by rw [yTime,cells.yWidth]; exact room)
    rw [yTime,cells.xWidth] at mapped
    have equation := folded_emission_no_overflow (ActualColumns (s+2)) (ActualWidth r) i
      room xAd.2.2.2.1 xFlat
    rw [←mapped] at equation
    exact equation
  have xFlatLinear (i : Nat) (room : i<ActualWidth r) :
      ActualColumns (s+3) i+10*(carry (ActualColumns (s+2)) (i+1)+carry (ActualColumns (s+2)) (ActualWidth r-i))=
        2*ActualColumns (s+2) i+carry (ActualColumns (s+2)) i+carry (ActualColumns (s+2)) (ActualWidth r-1-i) := by
    have mapped := xMap.2 i (by rw [yTime,cells.yWidth]; exact room)
    rw [yTime,cells.xWidth] at mapped
    have equation := next_column_no_overflow (ActualColumns (s+2)) (ActualWidth r) i
      room xAd.2.2.2.1 xFlat
    rw [←mapped] at equation
    exact equation
  have yFlatMap (i : Nat) (room : i<ActualWidth r) :
      ActualColumns r i=(ActualColumns (s+3) i+carry (ActualColumns (s+3)) i)%10+
        (ActualColumns (s+3) i+carry (ActualColumns (s+3)) (ActualWidth r-1-i))%10 := by
    have mapped := yMap.2 i (by rw [finalTime]; exact room)
    rw [finalTime,cells.yWidth] at mapped
    have equation := folded_emission_no_overflow (ActualColumns (s+3)) (ActualWidth r) i
      room yAd.2.2.2.1 yFlat
    rw [←mapped] at equation
    exact equation
  have yFlatLinear (i : Nat) (room : i<ActualWidth r) :
      ActualColumns r i+10*(carry (ActualColumns (s+3)) (i+1)+carry (ActualColumns (s+3)) (ActualWidth r-i))=
        2*ActualColumns (s+3) i+carry (ActualColumns (s+3)) i+carry (ActualColumns (s+3)) (ActualWidth r-1-i) := by
    have mapped := yMap.2 i (by rw [finalTime]; exact room)
    rw [finalTime,cells.yWidth] at mapped
    have equation := next_column_no_overflow (ActualColumns (s+3)) (ActualWidth r) i
      room yAd.2.2.2.1 yFlat
    rw [←mapped] at equation
    exact equation
  have bHigh7Bit := bBit (ActualWidth b-7) (by omega)
  have bHigh8Bit := bBit (ActualWidth b-8) (by omega)
  have bHigh9Bit := bBit (ActualWidth b-9) (by omega)
  have bLow5Bit := bBit 5 (by omega)
  have bLow6Bit := bBit 6 (by omega)
  have bBound7 := bAd.2.2.1 7 (by omega)
  have bBound8 := bAd.2.2.1 8 (by omega)
  have eHigh7Bit := eBit (ActualWidth s-7) (by omega)
  have eHigh8Bit := eBit (ActualWidth s-8) (by omega)
  have eHigh9Bit := eBit (ActualWidth s-9) (by omega)
  have eLow5Bit := eBit 5 (by omega)
  have eLow6Bit := eBit 6 (by omega)
  have eBound7 := eAd.2.2.1 7 (by omega)
  have eBound8 := eAd.2.2.1 8 (by omega)
  have uHigh7Bit := uBit (ActualWidth s-7) (by omega)
  have uHigh8Bit := uBit (ActualWidth s-8) (by omega)
  have uHigh9Bit := uBit (ActualWidth s-9) (by omega)
  have uLow5Bit := uBit 5 (by omega)
  have uLow6Bit := uBit 6 (by omega)
  have uBound7 := uAd.2.2.1 7 (by omega)
  have uBound8 := uAd.2.2.1 8 (by omega)
  have vHigh7Bit := vBit (ActualWidth r-7) (by omega)
  have vHigh8Bit := vBit (ActualWidth r-8) (by omega)
  have vHigh9Bit := vBit (ActualWidth r-9) (by omega)
  have vLow5Bit := vBit 5 (by omega)
  have vLow6Bit := vBit 6 (by omega)
  have vBound7 := vAd.2.2.1 7 (by omega)
  have vBound8 := vAd.2.2.1 8 (by omega)
  have xHigh7Bit := xBit (ActualWidth r-7) (by omega)
  have xHigh8Bit := xBit (ActualWidth r-8) (by omega)
  have xHigh9Bit := xBit (ActualWidth r-9) (by omega)
  have xLow5Bit := xBit 5 (by omega)
  have xLow6Bit := xBit 6 (by omega)
  have xBound7 := xAd.2.2.1 7 (by omega)
  have xBound8 := xAd.2.2.1 8 (by omega)
  have yHigh7Bit := yBit (ActualWidth r-7) (by omega)
  have yHigh8Bit := yBit (ActualWidth r-8) (by omega)
  have yHigh9Bit := yBit (ActualWidth r-9) (by omega)
  have yLow5Bit := yBit 5 (by omega)
  have yLow6Bit := yBit 6 (by omega)
  have yBound7 := yAd.2.2.1 7 (by omega)
  have yBound8 := yAd.2.2.1 8 (by omega)
  have eLowSix : carry (ActualColumns (b+1)) 6=1 := by
    change (ActualColumns (b+1) 5+carry (ActualColumns (b+1)) 5)/10=1
    rw [eFive]
    omega
  have uLowSix : carry (ActualColumns s) 6=0 := by
    change (ActualColumns s 5+carry (ActualColumns s) 5)/10=0
    rw [uFive]
    omega
  have vLowSix : carry (ActualColumns (s+1)) 6=1 := by
    change (ActualColumns (s+1) 5+carry (ActualColumns (s+1)) 5)/10=1
    rw [vFive]
    omega
  have xLowSix : carry (ActualColumns (s+2)) 6=1 := by
    change (ActualColumns (s+2) 5+carry (ActualColumns (s+2)) 5)/10=1
    rw [xFive]
    omega
  have yLowSix : carry (ActualColumns (s+3)) 6=1 := by
    change (ActualColumns (s+3) 5+carry (ActualColumns (s+3)) 5)/10=1
    rw [yFive]
    omega
  have eLowSeven : carry (ActualColumns (b+1)) 7=0 := by
    change (ActualColumns (b+1) 6+carry (ActualColumns (b+1)) 6)/10=0
    rw [eLowSix]
    rcases eSixChoices with seven | eightAtE <;> omega
  have uLowSeven : carry (ActualColumns s) 7=1 := by
    change (ActualColumns s 6+carry (ActualColumns s) 6)/10=1
    rw [uLowSix]
    omega
  have vLowSeven : carry (ActualColumns (s+1)) 7=1 := by
    change (ActualColumns (s+1) 6+carry (ActualColumns (s+1)) 6)/10=1
    rw [vLowSix]
    omega
  have xLowSeven : carry (ActualColumns (s+2)) 7=1 := by
    change (ActualColumns (s+2) 6+carry (ActualColumns (s+2)) 6)/10=1
    rw [xLowSix]
    omega
  have yOrdinarySeven : carry (ActualColumns (s+3)) 7=
      (ActualColumns (s+3) 6+1)/10 := by
    change (ActualColumns (s+3) 6+carry (ActualColumns (s+3)) 6)/10=_
    rw [yLowSix]
  have eLinear6 := eFlatLinear 6 (by omega)
  rw [eCut6,eLowSeven,eHighSix,eLowSix] at eLinear6
  have vLinear6 := vFlatLinear 6 (by omega)
  rw [vCut6,vLowSeven,vHighSix,vLowSix] at vLinear6
  have xLinear6 := xFlatLinear 6 (by omega)
  rw [xCut6,xLowSeven,xHighSix,xLowSix] at xLinear6
  have yLinear6 := yFlatLinear 6 (by omega)
  rw [yCut6,ten,yHighSix,yLowSix,yOrdinarySeven] at yLinear6
  rw [yHighSix] at yReverse6
  have profileSix := sixth_ten_profile
    (ActualColumns (b+1) 6) (ActualColumns s 6) (ActualColumns (s+1) 6)
    (ActualColumns (s+2) 6) (ActualColumns (s+3) 6)
    (carry (ActualColumns (b+1)) (ActualWidth s-7))
    (carry (ActualColumns (s+1)) (ActualWidth r-7))
    (carry (ActualColumns (s+2)) (ActualWidth r-7))
    (carry (ActualColumns (s+3)) (ActualWidth r-7))
    eSixChoices uLower uUpper uvSixRelation xLower xUpper yUpper
    eHigh7Bit vHigh7Bit xHigh7Bit yHigh7Bit
    (by omega) (by omega) (by omega) (by omega) yReverse6
  obtain ⟨eSix,eHighSeven,uSix,vSix,vHighSeven,xSix,xHighSeven,ySix,yHighSeven⟩ :=
    profileSix
  have yLowSeven : carry (ActualColumns (s+3)) 7=0 := by omega
  have bOrdinarySix := (folded_carry_transition (ActualColumns b)
    (ActualWidth b) 5 (by omega) bAd.2.2.2.1).1
  have bEmissionSix := tenSeventhInterior[growing_row]
    (ActualWidth b) (ActualWidth s) (ActualColumns b) (ActualColumns (b+1))
    bAd sourceWidth bGrowing beMap 6 (by omega) (by omega)
  rw [eSix] at bEmissionSix
  have bSix : ActualColumns b 6=2 ∨ ActualColumns b 6=11 := by
    rcases bFiveChoices with five | fourteen <;>
      rcases bSixChoices with two | three | eleven | twelve <;> omega
  have bEmissionSeven := tenSeventhInterior[growing_row]
    (ActualWidth b) (ActualWidth s) (ActualColumns b) (ActualColumns (b+1))
    bAd sourceWidth bGrowing beMap 7 (by omega) (by omega)
  have bSeventhDelayBound :
      (ActualColumns b 6+carry (ActualColumns b) (ActualWidth b-7))%10≤3 := by
    rcases bSix with two | eleven <;> omega
  have eSevenBound : ActualColumns (b+1) 7≤12 := by
    have digit := Nat.mod_lt (ActualColumns b 7+carry (ActualColumns b) 7)
      (by decide : 0<10)
    omega
  have eEmissionSeven := eFlatMap 7 (by omega)
  rw [eCut7,eLowSeven,Nat.add_zero] at eEmissionSeven
  have uEmissionSeven := tenSeventhInterior[growing_row]
    (ActualWidth s) (ActualWidth r) (ActualColumns s) (ActualColumns (s+1))
    uAd nextWidth uGrowing uvMap 7 (by omega) (by omega)
  rw [uLowSeven,uSix] at uEmissionSeven
  have vEmissionSeven := vFlatMap 7 (by omega)
  rw [vCut7,vLowSeven] at vEmissionSeven
  have xEmissionSeven := xFlatMap 7 (by omega)
  rw [xCut7,xLowSeven] at xEmissionSeven
  have yEmissionSeven := yFlatMap 7 (by omega)
  rw [yCut7,yLowSeven,Nat.add_zero] at yEmissionSeven
  rw [eHighSeven] at eReverse7
  rw [vHighSeven] at vReverse7
  rw [xHighSeven] at xReverse7
  rw [yHighSeven] at yReverse7
  have profiles := seventh_ten_profiles
    (ActualColumns (b+1) 7) (ActualColumns s 7)
    (carry (ActualColumns s) (ActualWidth s-7))
    (ActualColumns (s+1) 7) (ActualColumns (s+2) 7)
    (ActualColumns (s+3) 7) (ActualColumns r 7)
    (carry (ActualColumns (b+1)) (ActualWidth s-8))
    (carry (ActualColumns s) (ActualWidth s-8))
    (carry (ActualColumns (s+1)) (ActualWidth r-8))
    (carry (ActualColumns (s+2)) (ActualWidth r-8))
    (carry (ActualColumns (s+3)) (ActualWidth r-8))
    eSevenBound uBound7 eHigh8Bit uHigh8Bit vHigh8Bit xHigh8Bit yHigh8Bit
    eReverse7 uReverse7 vReverse7 xReverse7 yReverse7
    eEmissionSeven uEmissionSeven vEmissionSeven xEmissionSeven yEmissionSeven choices
  have middle :
      ActualColumns r 7=8 ∧ ActualColumns (b+1) 7=10 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-8)=0 ∧
      ActualColumns s 7=0 ∧ carry (ActualColumns s) (ActualWidth s-7)=0 ∧
      ActualColumns (s+1) 7=7 ∧ carry (ActualColumns (s+1)) (ActualWidth r-8)=1 ∧
      ActualColumns (s+2) 7=16 ∧ carry (ActualColumns (s+2)) (ActualWidth r-8)=1 ∧
      ActualColumns (s+3) 7=14 ∧ carry (ActualColumns (s+3)) (ActualWidth r-8)=0 := by
    rcases profiles with neutral | middle | high
    · obtain ⟨_source,eSeven,eHighEight,uSeven,_uHighSeven,uHighEight,
        _vSeven,vHighEight,_xSeven,_xHighEight,_ySeven,_yHighEight⟩ := neutral
      have eLowEight : carry (ActualColumns (b+1)) 8=0 := by
        change (ActualColumns (b+1) 7+carry (ActualColumns (b+1)) 7)/10=0
        rw [eSeven,eLowSeven]
        decide
      have uLowEight : carry (ActualColumns s) 8=1 := by
        change (ActualColumns s 7+carry (ActualColumns s) 7)/10=1
        rw [uSeven,uLowSeven]
        decide
      have em := eFlatMap 8 (by omega)
      rw [eCut8,eLowEight,Nat.add_zero] at em
      have um := tenSeventhInterior[growing_row]
        (ActualWidth s) (ActualWidth r) (ActualColumns s) (ActualColumns (s+1))
        uAd nextWidth uGrowing uvMap 8 (by omega) (by omega)
      rw [uLowEight,uSeven,uHighEight] at um
      have reduced : ActualColumns (s+1) 8=(ActualColumns s 8+1)%10 := um
      rw [eHighEight] at eReverse8
      rw [uHighEight] at uReverse8
      rw [vHighEight] at vReverse8
      exact False.elim (seventh_neutral_eighth_impossible
        (ActualColumns (b+1) 8) (ActualColumns s 8) (ActualColumns (s+1) 8)
        (carry (ActualColumns (b+1)) (ActualWidth s-9))
        (carry (ActualColumns s) (ActualWidth s-9))
        (carry (ActualColumns (s+1)) (ActualWidth r-9))
        eBound8 eHigh9Bit uHigh9Bit vHigh9Bit eReverse8 uReverse8 vReverse8 em reduced)
    · exact middle
    · obtain ⟨_source,_eSeven,_eHighEight,uSeven,_uHighSeven,
        vSeven,vHighEight,xSeven,xHighEight,_ySeven,yHighEight⟩ := high
      have uLowEight : carry (ActualColumns s) 8=0 := by
        change (ActualColumns s 7+carry (ActualColumns s) 7)/10=0
        rw [uSeven,uLowSeven]
        decide
      have vLowEight : carry (ActualColumns (s+1)) 8=0 := by
        change (ActualColumns (s+1) 7+carry (ActualColumns (s+1)) 7)/10=0
        rw [vSeven,vLowSeven]
        decide
      have xLowEight : carry (ActualColumns (s+2)) 8=1 := by
        change (ActualColumns (s+2) 7+carry (ActualColumns (s+2)) 7)/10=1
        rw [xSeven,xLowSeven]
        decide
      have um := tenSeventhInterior[growing_row]
        (ActualWidth s) (ActualWidth r) (ActualColumns s) (ActualColumns (s+1))
        uAd nextWidth uGrowing uvMap 8 (by omega) (by omega)
      rw [uLowEight,uSeven,Nat.add_zero] at um
      have delay : (1+carry (ActualColumns s) (ActualWidth s-8))%10=
          1+carry (ActualColumns s) (ActualWidth s-8) :=
        Nat.mod_eq_of_lt (by omega)
      rw [delay] at um
      have digit := Nat.mod_lt (ActualColumns s 8) (by decide : 0<10)
      have vSmall : ActualColumns (s+1) 8≤11 := by omega
      have vm := vFlatMap 8 (by omega)
      rw [vCut8,vLowEight,Nat.add_zero] at vm
      have xm := xFlatMap 8 (by omega)
      rw [xCut8,xLowEight] at xm
      rw [vHighEight] at vReverse8
      rw [xHighEight] at xReverse8
      rw [yHighEight] at yReverse8
      exact False.elim (seventh_seventeen_eighth_impossible
        (ActualColumns (s+1) 8) (ActualColumns (s+2) 8) (ActualColumns (s+3) 8)
        (carry (ActualColumns (s+1)) (ActualWidth r-9))
        (carry (ActualColumns (s+2)) (ActualWidth r-9))
        (carry (ActualColumns (s+3)) (ActualWidth r-9))
        vSmall vHigh9Bit xHigh9Bit yHigh9Bit vReverse8 xReverse8 yReverse8 vm xm)
  obtain ⟨sSeven,eSeven,eHighEight,uSeven,uHighSeven,
    vSeven,vHighEight,xSeven,xHighEight,ySeven,yHighEight⟩ := middle
  have bOrdinarySeven := (folded_carry_transition (ActualColumns b)
    (ActualWidth b) 6 (by omega) bAd.2.2.2.1).1
  have bSeven : ActualColumns b 7=8 ∨ ActualColumns b 7=17 := by
    rw [eSeven] at bEmissionSeven
    rcases bSix with two | eleven <;> omega
  have bEmissionEight := tenSeventhInterior[growing_row]
    (ActualWidth b) (ActualWidth s) (ActualColumns b) (ActualColumns (b+1))
    bAd sourceWidth bGrowing beMap 8 (by omega) (by omega)
  have bEighthDelayLower :
      7≤(ActualColumns b 7+carry (ActualColumns b) (ActualWidth b-8))%10 := by
    rcases bSeven with eightAtB | seventeenAtB <;> omega
  have eEightLower : 7≤ActualColumns (b+1) 8 := by omega
  have eLowEight : carry (ActualColumns (b+1)) 8=1 := by
    change (ActualColumns (b+1) 7+carry (ActualColumns (b+1)) 7)/10=1
    rw [eSeven,eLowSeven]
    decide
  have uLowEight : carry (ActualColumns s) 8=0 := by
    change (ActualColumns s 7+carry (ActualColumns s) 7)/10=0
    rw [uSeven,uLowSeven]
    decide
  have vLowEight : carry (ActualColumns (s+1)) 8=0 := by
    change (ActualColumns (s+1) 7+carry (ActualColumns (s+1)) 7)/10=0
    rw [vSeven,vLowSeven]
    decide
  have xLowEight : carry (ActualColumns (s+2)) 8=1 := by
    change (ActualColumns (s+2) 7+carry (ActualColumns (s+2)) 7)/10=1
    rw [xSeven,xLowSeven]
    decide
  have yLowEight : carry (ActualColumns (s+3)) 8=1 := by
    change (ActualColumns (s+3) 7+carry (ActualColumns (s+3)) 7)/10=1
    rw [ySeven,yLowSeven]
    decide
  have eEmissionEight := eFlatMap 8 (by omega)
  rw [eCut8,eLowEight] at eEmissionEight
  have uEmissionEight := tenSeventhInterior[growing_row]
    (ActualWidth s) (ActualWidth r) (ActualColumns s) (ActualColumns (s+1))
    uAd nextWidth uGrowing uvMap 8 (by omega) (by omega)
  rw [uLowEight,uSeven,Nat.add_zero,Nat.zero_add] at uEmissionEight
  have smallDelay : carry (ActualColumns s) (ActualWidth s-8)%10=
      carry (ActualColumns s) (ActualWidth s-8) := Nat.mod_eq_of_lt (by omega)
  rw [smallDelay] at uEmissionEight
  have vEmissionEight := vFlatMap 8 (by omega)
  rw [vCut8,vLowEight,Nat.add_zero] at vEmissionEight
  have xEmissionEight := xFlatMap 8 (by omega)
  rw [xCut8,xLowEight] at xEmissionEight
  have yEmissionEight := yFlatMap 8 (by omega)
  rw [yCut8,yLowEight] at yEmissionEight
  rw [eHighEight] at eReverse8
  rw [vHighEight] at vReverse8
  rw [xHighEight] at xReverse8
  have profileEight := eighth_upstream_profile
    (ActualColumns (b+1) 8) (ActualColumns s 8)
    (carry (ActualColumns s) (ActualWidth s-8))
    (ActualColumns (s+1) 8) (ActualColumns (s+2) 8)
    (ActualColumns (s+3) 8) (ActualColumns r 8)
    (carry (ActualColumns (b+1)) (ActualWidth s-9))
    (carry (ActualColumns s) (ActualWidth s-9))
    (carry (ActualColumns (s+1)) (ActualWidth r-9))
    (carry (ActualColumns (s+2)) (ActualWidth r-9))
    (carry (ActualColumns (s+3)) (ActualWidth r-9))
    eEightLower eBound8 uBound8 eHigh9Bit uHigh9Bit vHigh9Bit xHigh9Bit yHigh9Bit
    eReverse8 uReverse8 vReverse8 xReverse8
    eEmissionEight uEmissionEight vEmissionEight xEmissionEight yEmissionEight
  obtain ⟨eEightChoices,vEight,_vHighNine,xEight,_xHighNine,yEight,
    sEightFormula,eEightCase,eNineCase⟩ := profileEight
  obtain ⟨sAd,pAd,rAd,_qAd,_bAd,width,_nextWidth,sGrow,pFlat,rFlat,
    _qGrow,_bFlat,sp,pr,rq,_qb,_sZero,_sOne,_pZero,_pOne,_rZero,_rOne,
    _qZero,_qOne,_pHigh,_rHigh,_guards,_nonlow,_restrictions⟩ := rows
  obtain ⟨_keptRows,_keptEvent,_sTwo,_sThree,_sFour,_pTwo,_rTwo,_qTwo,
    _sHigh4,_sLow4,_sLow5,pThree,pFour,_pHigh4,_pHigh5,
    rThree,rFour,_rHigh4,_rHigh5,_qThree,_qFour,
    _choices,pFive,rFive,_qFive,_pHigh6,_rHigh6,_sEightHigh,_sSeventeenHigh⟩ := generic
  have sourceBits := carry_bounded (ActualColumns r) (ActualWidth r) sAd.2.2.1
  have pBits := carry_bounded (ActualColumns (r+1)) W pAd.2.2.1
  have rBits := carry_bounded (ActualColumns (r+2)) W rAd.2.2.1
  have sourceLow6Bit := sourceBits 6 (by omega)
  have sourceHigh8Bit := sourceBits (ActualWidth r-8) (by omega)
  have pHigh9Bit := pBits (W-9) (by omega)
  have rHigh9Bit := rBits (W-9) (by omega)
  have sEightLower : 1≤ActualColumns r 8 := by omega
  have sEightUpper : ActualColumns r 8≤2 := by omega
  have sLowSeven : carry (ActualColumns r) 7=1 := by
    change (ActualColumns r 6+carry (ActualColumns r) 6)/10=1
    rw [ten]
    omega
  have sLowEight : carry (ActualColumns r) 8=0 := by
    change (ActualColumns r 7+carry (ActualColumns r) 7)/10=0
    rw [sSeven,sLowSeven]
    decide
  have pLow3Bit := pBits 3 (by omega)
  have rLow3Bit := rBits 3 (by omega)
  have pLowFour : carry (ActualColumns (r+1)) 4=0 := by
    change (ActualColumns (r+1) 3+carry (ActualColumns (r+1)) 3)/10=0
    rw [pThree]
    omega
  have rLowFour : carry (ActualColumns (r+2)) 4=1 := by
    change (ActualColumns (r+2) 3+carry (ActualColumns (r+2)) 3)/10=1
    rw [rThree]
    omega
  have pLowFive : carry (ActualColumns (r+1)) 5=0 := by
    change (ActualColumns (r+1) 4+carry (ActualColumns (r+1)) 4)/10=0
    rw [pFour,pLowFour]
    decide
  have rLowFive : carry (ActualColumns (r+2)) 5=1 := by
    change (ActualColumns (r+2) 4+carry (ActualColumns (r+2)) 4)/10=1
    rw [rFour,rLowFour]
    decide
  have pLowSix : carry (ActualColumns (r+1)) 6=0 := by
    change (ActualColumns (r+1) 5+carry (ActualColumns (r+1)) 5)/10=0
    rw [pFive,pLowFive]
    decide
  have rLowSix : carry (ActualColumns (r+2)) 6=1 := by
    change (ActualColumns (r+2) 5+carry (ActualColumns (r+2)) 5)/10=1
    rw [rFive,rLowFive]
    decide
  have pLowSeven : carry (ActualColumns (r+1)) 7=0 := by
    change (ActualColumns (r+1) 6+carry (ActualColumns (r+1)) 6)/10=0
    rw [pSix,pLowSix]
    decide
  have rLowSeven : carry (ActualColumns (r+2)) 7=1 := by
    change (ActualColumns (r+2) 6+carry (ActualColumns (r+2)) 6)/10=1
    rw [rSix,rLowSix]
    decide
  have pLowEight : carry (ActualColumns (r+1)) 8=0 := by
    change (ActualColumns (r+1) 7+carry (ActualColumns (r+1)) 7)/10=0
    rw [pSeven,pLowSeven]
    decide
  have rLowEight : carry (ActualColumns (r+2)) 8=1 := by
    change (ActualColumns (r+2) 7+carry (ActualColumns (r+2)) 7)/10=1
    rw [rSeven,rLowSeven]
    decide
  have pEmissionEight := tenSeventhInterior[growing_row]
    (ActualWidth r) W (ActualColumns r) (ActualColumns (r+1))
    sAd width sGrow sp 8 (by omega) (by omega)
  rw [sLowEight,sSeven,Nat.add_zero] at pEmissionEight
  have smallSource : ActualColumns r 8%10=ActualColumns r 8 :=
    Nat.mod_eq_of_lt (by omega)
  have sourceDelay : (8+carry (ActualColumns r) (ActualWidth r-8))%10=
      8+carry (ActualColumns r) (ActualWidth r-8) := Nat.mod_eq_of_lt (by omega)
  rw [smallSource,sourceDelay] at pEmissionEight
  have wCutEight : W-1-8=W-9 := by omega
  have pReverseEight := (folded_carry_transition (ActualColumns (r+1)) W 8
    (by omega) pAd.2.2.2.1).2
  rw [wCutEight,pHighEight] at pReverseEight
  have rEmissionEight := folded_emission_no_overflow (ActualColumns (r+1)) W 8
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 8 (by omega),wCutEight,pLowEight,Nat.add_zero] at rEmissionEight
  have rReverseEight := (folded_carry_transition (ActualColumns (r+2)) W 8
    (by omega) rAd.2.2.2.1).2
  rw [wCutEight,rHighEight] at rReverseEight
  have qEmissionEight := folded_emission_no_overflow (ActualColumns (r+2)) W 8
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 8 (by omega),wCutEight,rLowEight] at qEmissionEight
  have outgoingEight := eighth_outgoing_profile
    (ActualColumns r 8) (carry (ActualColumns r) (ActualWidth r-8))
    (ActualColumns (r+1) 8) (carry (ActualColumns (r+1)) (W-9))
    (ActualColumns (r+2) 8) (carry (ActualColumns (r+2)) (W-9)) (Q 8)
    sEightLower sEightUpper sourceHigh8Bit pHigh9Bit rHigh9Bit
    (by omega) pReverseEight rEmissionEight rReverseEight qEmissionEight
  obtain ⟨sEight,_sHighEight,pEight,pHighNine,rEight,rHighNine,qEight⟩ := outgoingEight
  have yHighNine : carry (ActualColumns (s+3)) (ActualWidth r-9)=0 := by omega
  exact ⟨kept,eSix,uSix,vSix,xSix,ySix,bSix,sSeven,eSeven,uSeven,
    eHighEight,uHighSeven,bSeven,vSeven,xSeven,ySeven,eEightChoices,
    vEight,xEight,yEight,sEight,yHighNine,pEight,rEight,qEight,
    pHighNine,rHighNine,eEightCase,eNineCase⟩

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory.refine_supplied_zero_seventeen_one_eight_ten_eighth

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory
