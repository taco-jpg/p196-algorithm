import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory

/-! SOURCE_ONLY_UNCOMPILED. The original ninth-column join eliminates
the remaining earlier eighth-eight alternative on the SAME supplied history. -/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenNinthHistory

open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenSmallFourthRestriction
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightSeventhHistory
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem ninth_upstream_profiles
    (v x y z vn xn yn : Nat)
    (vBound : v≤18) (vnBit : vn≤1) (xnBit : xn≤1) (ynBit : yn≤1)
    (vReverse : 1=(v+vn)/10)
    (xReverse : 1=(x+xn)/10)
    (yReverse : 0=(y+yn)/10)
    (vx : x=v%10+(v+vn)%10)
    (xy : y=(x+1)%10+(x+xn)%10)
    (ys : z=y%10+(y+yn)%10)
    (choices : z=8 ∨ z=17) :
    15≤v ∧ v≤16 ∧ vn=1 ∧ xn=1 ∧
    (z=8 → v=15 ∧ x=11 ∧ y=4 ∧ yn=0) ∧
    (z=17 → v=16 ∧ x=13 ∧ y=8 ∧ yn=1) := by
  have common : 15≤v ∧ v≤16 ∧ vn=1 ∧ xn=1 := by
    rcases choices with eight | seventeen <;> omega
  refine ⟨common.1,common.2.1,common.2.2.1,common.2.2.2,?_,?_⟩
  · intro eight
    omega
  · intro seventeen
    omega

private theorem eighth_eight_ninth_impossible
    (e u uh v en un : Nat)
    (eBound : e≤10) (uBound : u≤18)
    (enBit : en≤1) (unBit : un≤1)
    (eReverse : 1=(e+en)/10)
    (uReverse : uh=(u+un)/10)
    (eu : u=e%10+(e+en)%10)
    (uv : v=(u+1)%10+(18+uh)%10)
    (vLower : 15≤v) : False := by
  omega

private theorem ninth_earlier_profile
    (e u v en un : Nat)
    (eBound : e≤18) (enBit : en≤1) (unBit : un≤1)
    (eReverse : 0=(e+en)/10)
    (uReverse : 0=(u+un)/10)
    (eu : u=(e+1)%10+(e+en)%10)
    (uv : v=u%10+9)
    (vLower : 15≤v) (vUpper : v≤16) :
    (e=2 ∨ e=3) ∧
    (v=15 → e=2 ∧ en=1 ∧ u=6) ∧
    (v=16 → e=3 ∧ en=0 ∧ u=7) := by
  refine ⟨?_,?_,?_⟩
  · omega
  · intro fifteen
    omega
  · intro sixteen
    omega

theorem refine_supplied_zero_seventeen_one_eight_ten_ninth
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
    (((((((FreshFourteenSmallFourthPortsData b s r W ∧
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
      carry (ActualColumns s) (ActualWidth s-9)=0)) ∧
    18≤ActualWidth b ∧ ActualColumns (b+1) 8=9 ∧ ActualColumns s 8=9 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-9)=0 ∧
    carry (ActualColumns s) (ActualWidth s-9)=0 ∧
    (ActualColumns b 8=1 ∨ ActualColumns b 8=10) ∧
    (ActualColumns (b+1) 9=2 ∨ ActualColumns (b+1) 9=3) ∧
    (ActualColumns r 9=8 ∨ ActualColumns r 9=17) ∧
    ActualColumns (r+1) 9=9 ∧ ActualColumns (r+2) 9=9 ∧ Q 9=0 ∧
    carry (ActualColumns (r+1)) (W-10)=1 ∧
    carry (ActualColumns (r+2)) (W-10)=1 ∧
    carry (ActualColumns (s+1)) (ActualWidth r-10)=1 ∧
    carry (ActualColumns (s+2)) (ActualWidth r-10)=1 ∧
    (ActualColumns r 9=8 →
      ActualColumns (b+1) 9=2 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-10)=1 ∧
      ActualColumns s 9=6 ∧ ActualColumns (s+1) 9=15 ∧
      ActualColumns (s+2) 9=11 ∧ ActualColumns (s+3) 9=4 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-10)=0 ∧
      (ActualColumns b 9=1 ∨ ActualColumns b 9=10)) ∧
    (ActualColumns r 9=17 →
      19≤ActualWidth b ∧ ActualColumns (b+1) 9=3 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-10)=0 ∧
      ActualColumns s 9=7 ∧ ActualColumns (s+1) 9=16 ∧
      ActualColumns (s+2) 9=13 ∧ ActualColumns (s+3) 9=8 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-10)=1 ∧
      (ActualColumns b 9=2 ∨ ActualColumns b 9=11)) := by
  have kept := refine_supplied_zero_seventeen_one_eight_ten_eighth
    b s r W L Q B ports rows event zero seventeen one eight ten
  have sourceRoom := kept.1.2.1
  have bFiveChoices := kept.1.2.2.1
  have current := kept
  obtain ⟨_old,eSix,uSix,vSix,xSix,ySix,bSix,sSeven,eSeven,uSeven,
    eHighEight,uHighSeven,bSeven,vSeven,xSeven,ySeven,eEightChoices,
    vEight,xEight,yEight,sEight,yHighNine,pEight,rEight,qEight,
    pHighNine,rHighNine,eEightCase,eNineCase⟩ := current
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
  have bCut8 : ActualWidth b-1-8=ActualWidth b-9 := by omega
  have bCut9 : ActualWidth b-1-9=ActualWidth b-10 := by omega
  have bReverse8 := (folded_carry_transition (ActualColumns b) (ActualWidth b) 8
    (by omega) bAd.2.2.2.1).2
  rw [bCut8] at bReverse8
  have bReverse9 := (folded_carry_transition (ActualColumns b) (ActualWidth b) 9
    (by omega) bAd.2.2.2.1).2
  rw [bCut9] at bReverse9
  have bHigh8Bit := bBit (ActualWidth b-8) (by omega)
  have bHigh9Bit := bBit (ActualWidth b-9) (by omega)
  have bHigh10Bit := bBit (ActualWidth b-10) (by omega)
  have bLow6Bit := bBit 6 (by omega)
  have bLow7Bit := bBit 7 (by omega)
  have bLow8Bit := bBit 8 (by omega)
  have bBound8 := bAd.2.2.1 8 (by omega)
  have bBound9 := bAd.2.2.1 9 (by omega)
  have eBit := carry_bounded (ActualColumns (b+1)) (ActualWidth s) eAd.2.2.1
  have eCut8 : ActualWidth s-1-8=ActualWidth s-9 := by omega
  have eCut9 : ActualWidth s-1-9=ActualWidth s-10 := by omega
  have eReverse8 := (folded_carry_transition (ActualColumns (b+1)) (ActualWidth s) 8
    (by omega) eAd.2.2.2.1).2
  rw [eCut8] at eReverse8
  have eReverse9 := (folded_carry_transition (ActualColumns (b+1)) (ActualWidth s) 9
    (by omega) eAd.2.2.2.1).2
  rw [eCut9] at eReverse9
  have eHigh8Bit := eBit (ActualWidth s-8) (by omega)
  have eHigh9Bit := eBit (ActualWidth s-9) (by omega)
  have eHigh10Bit := eBit (ActualWidth s-10) (by omega)
  have eLow6Bit := eBit 6 (by omega)
  have eLow7Bit := eBit 7 (by omega)
  have eLow8Bit := eBit 8 (by omega)
  have eBound8 := eAd.2.2.1 8 (by omega)
  have eBound9 := eAd.2.2.1 9 (by omega)
  have uBit := carry_bounded (ActualColumns s) (ActualWidth s) uAd.2.2.1
  have uCut8 : ActualWidth s-1-8=ActualWidth s-9 := by omega
  have uCut9 : ActualWidth s-1-9=ActualWidth s-10 := by omega
  have uReverse8 := (folded_carry_transition (ActualColumns s) (ActualWidth s) 8
    (by omega) uAd.2.2.2.1).2
  rw [uCut8] at uReverse8
  have uReverse9 := (folded_carry_transition (ActualColumns s) (ActualWidth s) 9
    (by omega) uAd.2.2.2.1).2
  rw [uCut9] at uReverse9
  have uHigh8Bit := uBit (ActualWidth s-8) (by omega)
  have uHigh9Bit := uBit (ActualWidth s-9) (by omega)
  have uHigh10Bit := uBit (ActualWidth s-10) (by omega)
  have uLow6Bit := uBit 6 (by omega)
  have uLow7Bit := uBit 7 (by omega)
  have uLow8Bit := uBit 8 (by omega)
  have uBound8 := uAd.2.2.1 8 (by omega)
  have uBound9 := uAd.2.2.1 9 (by omega)
  have vBit := carry_bounded (ActualColumns (s+1)) (ActualWidth r) vAd.2.2.1
  have vCut8 : ActualWidth r-1-8=ActualWidth r-9 := by omega
  have vCut9 : ActualWidth r-1-9=ActualWidth r-10 := by omega
  have vReverse8 := (folded_carry_transition (ActualColumns (s+1)) (ActualWidth r) 8
    (by omega) vAd.2.2.2.1).2
  rw [vCut8] at vReverse8
  have vReverse9 := (folded_carry_transition (ActualColumns (s+1)) (ActualWidth r) 9
    (by omega) vAd.2.2.2.1).2
  rw [vCut9] at vReverse9
  have vHigh8Bit := vBit (ActualWidth r-8) (by omega)
  have vHigh9Bit := vBit (ActualWidth r-9) (by omega)
  have vHigh10Bit := vBit (ActualWidth r-10) (by omega)
  have vLow6Bit := vBit 6 (by omega)
  have vLow7Bit := vBit 7 (by omega)
  have vLow8Bit := vBit 8 (by omega)
  have vBound8 := vAd.2.2.1 8 (by omega)
  have vBound9 := vAd.2.2.1 9 (by omega)
  have xBit := carry_bounded (ActualColumns (s+2)) (ActualWidth r) xAd.2.2.1
  have xCut8 : ActualWidth r-1-8=ActualWidth r-9 := by omega
  have xCut9 : ActualWidth r-1-9=ActualWidth r-10 := by omega
  have xReverse8 := (folded_carry_transition (ActualColumns (s+2)) (ActualWidth r) 8
    (by omega) xAd.2.2.2.1).2
  rw [xCut8] at xReverse8
  have xReverse9 := (folded_carry_transition (ActualColumns (s+2)) (ActualWidth r) 9
    (by omega) xAd.2.2.2.1).2
  rw [xCut9] at xReverse9
  have xHigh8Bit := xBit (ActualWidth r-8) (by omega)
  have xHigh9Bit := xBit (ActualWidth r-9) (by omega)
  have xHigh10Bit := xBit (ActualWidth r-10) (by omega)
  have xLow6Bit := xBit 6 (by omega)
  have xLow7Bit := xBit 7 (by omega)
  have xLow8Bit := xBit 8 (by omega)
  have xBound8 := xAd.2.2.1 8 (by omega)
  have xBound9 := xAd.2.2.1 9 (by omega)
  have yBit := carry_bounded (ActualColumns (s+3)) (ActualWidth r) yAd.2.2.1
  have yCut8 : ActualWidth r-1-8=ActualWidth r-9 := by omega
  have yCut9 : ActualWidth r-1-9=ActualWidth r-10 := by omega
  have yReverse8 := (folded_carry_transition (ActualColumns (s+3)) (ActualWidth r) 8
    (by omega) yAd.2.2.2.1).2
  rw [yCut8] at yReverse8
  have yReverse9 := (folded_carry_transition (ActualColumns (s+3)) (ActualWidth r) 9
    (by omega) yAd.2.2.2.1).2
  rw [yCut9] at yReverse9
  have yHigh8Bit := yBit (ActualWidth r-8) (by omega)
  have yHigh9Bit := yBit (ActualWidth r-9) (by omega)
  have yHigh10Bit := yBit (ActualWidth r-10) (by omega)
  have yLow6Bit := yBit 6 (by omega)
  have yLow7Bit := yBit 7 (by omega)
  have yLow8Bit := yBit 8 (by omega)
  have yBound8 := yAd.2.2.1 8 (by omega)
  have yBound9 := yAd.2.2.1 9 (by omega)
  have eFlatMap (i : Nat) (room : i<ActualWidth s) :
      ActualColumns s i=(ActualColumns (b+1) i+carry (ActualColumns (b+1)) i)%10+
        (ActualColumns (b+1) i+carry (ActualColumns (b+1)) (ActualWidth s-1-i))%10 := by
    have mapped := eMap.2 i (by rw [uTime]; exact room)
    rw [uTime,cells.middleWidth] at mapped
    have equation := folded_emission_no_overflow (ActualColumns (b+1)) (ActualWidth s) i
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
  have xFlatMap (i : Nat) (room : i<ActualWidth r) :
      ActualColumns (s+3) i=(ActualColumns (s+2) i+carry (ActualColumns (s+2)) i)%10+
        (ActualColumns (s+2) i+carry (ActualColumns (s+2)) (ActualWidth r-1-i))%10 := by
    have mapped := xMap.2 i (by rw [yTime,cells.yWidth]; exact room)
    rw [yTime,cells.xWidth] at mapped
    have equation := folded_emission_no_overflow (ActualColumns (s+2)) (ActualWidth r) i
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
  obtain ⟨sAd,pAd,rAd,_qAd,_bAd,width,_nextWidth,sGrow,pFlat,rFlat,
    _qGrow,_bFlat,sp,pr,rq,_qb,_sZero,_sOne,_pZero,_pOne,_rZero,_rOne,
    _qZero,_qOne,_pHigh,_rHigh,_guards,_nonlow,_restrictions⟩ := rows
  have sBits := carry_bounded (ActualColumns r) (ActualWidth r) sAd.2.2.1
  have pBits := carry_bounded (ActualColumns (r+1)) W pAd.2.2.1
  have rBits := carry_bounded (ActualColumns (r+2)) W rAd.2.2.1
  have sLow8Bit := sBits 8 (by omega)
  have pLow8Bit := pBits 8 (by omega)
  have rLow8Bit := rBits 8 (by omega)
  have sHigh9Bit := sBits (ActualWidth r-9) (by omega)
  have sHigh10Bit := sBits (ActualWidth r-10) (by omega)
  have pHigh10Bit := pBits (W-10) (by omega)
  have rHigh10Bit := rBits (W-10) (by omega)
  have wCut8 : W-1-8=W-9 := by omega
  have wCut9 : W-1-9=W-10 := by omega
  have sourceCut9 : ActualWidth r-1-9=ActualWidth r-10 := by omega
  have pEmission8 := folded_emission_no_overflow (ActualColumns (r+1)) W 8
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 8 (by omega),wCut8,pEight,rEight,pHighNine] at pEmission8
  have pLowEight : carry (ActualColumns (r+1)) 8=0 := by omega
  have rEmission8 := folded_emission_no_overflow (ActualColumns (r+2)) W 8
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 8 (by omega),wCut8,rEight,qEight,rHighNine] at rEmission8
  have rLowEight : carry (ActualColumns (r+2)) 8=1 := by omega
  have sLowNine : carry (ActualColumns r) 9=0 := by
    change (ActualColumns r 8+carry (ActualColumns r) 8)/10=0
    rw [sEight]
    omega
  have pLowNine : carry (ActualColumns (r+1)) 9=0 := by
    change (ActualColumns (r+1) 8+carry (ActualColumns (r+1)) 8)/10=0
    rw [pEight,pLowEight] <;> decide
  have rLowNine : carry (ActualColumns (r+2)) 9=1 := by
    change (ActualColumns (r+2) 8+carry (ActualColumns (r+2)) 8)/10=1
    rw [rEight,rLowEight] <;> decide
  have sReverseNine := (folded_carry_transition (ActualColumns r) (ActualWidth r) 9
    (by omega) sAd.2.2.2.1).2
  rw [sourceCut9] at sReverseNine
  have pEmissionNine := tenSeventhInterior[growing_row]
    (ActualWidth r) W (ActualColumns r) (ActualColumns (r+1))
    sAd width sGrow sp 9 (by omega) (by omega)
  rw [sLowNine,sEight,Nat.add_zero] at pEmissionNine
  have sourceDelay : (1+carry (ActualColumns r) (ActualWidth r-9))%10=
      1+carry (ActualColumns r) (ActualWidth r-9) := Nat.mod_eq_of_lt (by omega)
  rw [sourceDelay] at pEmissionNine
  have pReverseNine := (folded_carry_transition (ActualColumns (r+1)) W 9
    (by omega) pAd.2.2.2.1).2
  rw [wCut9,pHighNine] at pReverseNine
  have rEmissionNine := folded_emission_no_overflow (ActualColumns (r+1)) W 9
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 9 (by omega),wCut9,pLowNine,Nat.add_zero] at rEmissionNine
  have rReverseNine := (folded_carry_transition (ActualColumns (r+2)) W 9
    (by omega) rAd.2.2.2.1).2
  rw [wCut9,rHighNine] at rReverseNine
  have qEmissionNine := folded_emission_no_overflow (ActualColumns (r+2)) W 9
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 9 (by omega),wCut9,rLowNine] at qEmissionNine
  have sourceBound9 := sAd.2.2.1 9 (by omega)
  have outgoingNine := tenSeventhScalar[sixth_one_join]
    (ActualColumns r 9) (carry (ActualColumns r) (ActualWidth r-9))
    (carry (ActualColumns r) (ActualWidth r-10))
    (ActualColumns (r+1) 9) (carry (ActualColumns (r+1)) (W-10))
    (ActualColumns (r+2) 9) (carry (ActualColumns (r+2)) (W-10)) (Q 9)
    sourceBound9 sHigh10Bit pHigh10Bit rHigh10Bit sReverseNine
    (by omega) pReverseNine rEmissionNine rReverseNine qEmissionNine
  obtain ⟨sNineChoices,pNine,rNine,qNine,pHighTen,rHighTen,
    _sNineEightHigh,_sNineSeventeenHigh⟩ := outgoingNine
  have eLowEight : carry (ActualColumns (b+1)) 8=1 := by
    change (ActualColumns (b+1) 7+carry (ActualColumns (b+1)) 7)/10=1
    rw [eSeven]
    omega
  have uLowEight : carry (ActualColumns s) 8=0 := by
    change (ActualColumns s 7+carry (ActualColumns s) 7)/10=0
    rw [uSeven]
    omega
  have vLowEight : carry (ActualColumns (s+1)) 8=0 := by
    change (ActualColumns (s+1) 7+carry (ActualColumns (s+1)) 7)/10=0
    rw [vSeven]
    omega
  have xLowEight : carry (ActualColumns (s+2)) 8=1 := by
    change (ActualColumns (s+2) 7+carry (ActualColumns (s+2)) 7)/10=1
    rw [xSeven]
    omega
  have yLowEight : carry (ActualColumns (s+3)) 8=1 := by
    change (ActualColumns (s+3) 7+carry (ActualColumns (s+3)) 7)/10=1
    rw [ySeven]
    omega
  have vLowNine : carry (ActualColumns (s+1)) 9=0 := by
    change (ActualColumns (s+1) 8+carry (ActualColumns (s+1)) 8)/10=0
    rw [vEight,vLowEight] <;> decide
  have xLowNine : carry (ActualColumns (s+2)) 9=1 := by
    change (ActualColumns (s+2) 8+carry (ActualColumns (s+2)) 8)/10=1
    rw [xEight,xLowEight] <;> decide
  have yLowNine : carry (ActualColumns (s+3)) 9=0 := by
    change (ActualColumns (s+3) 8+carry (ActualColumns (s+3)) 8)/10=0
    rw [yEight,yLowEight] <;> decide
  have vEmissionEight := vFlatMap 8 (by omega)
  rw [vCut8,vEight,xEight,vLowEight,Nat.add_zero] at vEmissionEight
  have vHighNine : carry (ActualColumns (s+1)) (ActualWidth r-9)=1 := by omega
  have xEmissionEight := xFlatMap 8 (by omega)
  rw [xCut8,xEight,yEight,xLowEight] at xEmissionEight
  have xHighNine : carry (ActualColumns (s+2)) (ActualWidth r-9)=1 := by omega
  rw [vHighNine] at vReverse9
  rw [xHighNine] at xReverse9
  rw [yHighNine] at yReverse9
  have vEmissionNine := vFlatMap 9 (by omega)
  rw [vCut9,vLowNine,Nat.add_zero] at vEmissionNine
  have xEmissionNine := xFlatMap 9 (by omega)
  rw [xCut9,xLowNine] at xEmissionNine
  have yEmissionNine := yFlatMap 9 (by omega)
  rw [yCut9,yLowNine,Nat.add_zero] at yEmissionNine
  have profileNine := ninth_upstream_profiles
    (ActualColumns (s+1) 9) (ActualColumns (s+2) 9) (ActualColumns (s+3) 9)
    (ActualColumns r 9)
    (carry (ActualColumns (s+1)) (ActualWidth r-10))
    (carry (ActualColumns (s+2)) (ActualWidth r-10))
    (carry (ActualColumns (s+3)) (ActualWidth r-10))
    vBound9 vHigh10Bit xHigh10Bit yHigh10Bit vReverse9 xReverse9 yReverse9
    vEmissionNine xEmissionNine yEmissionNine sNineChoices
  obtain ⟨vNineLower,vNineUpper,vHighTen,xHighTen,eightProfile,seventeenProfile⟩ := profileNine
  have bOrdinaryEight := (folded_carry_transition (ActualColumns b)
    (ActualWidth b) 7 (by omega) bAd.2.2.2.1).1
  have bEmissionEight := tenSeventhInterior[growing_row]
    (ActualWidth b) (ActualWidth s) (ActualColumns b) (ActualColumns (b+1))
    bAd sourceWidth bGrowing beMap 8 (by omega) (by omega)
  have bEmissionNine := tenSeventhInterior[growing_row]
    (ActualWidth b) (ActualWidth s) (ActualColumns b) (ActualColumns (b+1))
    bAd sourceWidth bGrowing beMap 9 (by omega) (by omega)
  have noEight : ActualColumns (b+1) 8≠8 := by
    intro eightAtE
    obtain ⟨eHighNine,uEight,_uHighEight⟩ := eEightCase eightAtE
    have bEighth : ActualColumns b 8=0 ∨
        (ActualColumns b 8=9 ∧ carry (ActualColumns b) (ActualWidth b-9)=1) := by
      rw [eightAtE] at bEmissionEight
      rcases bSeven with eightAtB | seventeenAtB <;> omega
    have delayBound :
        (ActualColumns b 8+carry (ActualColumns b) (ActualWidth b-9))%10≤1 := by
      rcases bEighth with zeroAtB | nineAtB
      · omega
      · omega
    have digit := Nat.mod_lt (ActualColumns b 9+carry (ActualColumns b) 9)
      (by decide : 0<10)
    have eSmall : ActualColumns (b+1) 9≤10 := by omega
    have eLowNine : carry (ActualColumns (b+1)) 9=0 := by
      change (ActualColumns (b+1) 8+carry (ActualColumns (b+1)) 8)/10=0
      rw [eightAtE,eLowEight] <;> decide
    have uLowNine : carry (ActualColumns s) 9=1 := by
      change (ActualColumns s 8+carry (ActualColumns s) 8)/10=1
      rw [uEight,uLowEight] <;> decide
    have em := eFlatMap 9 (by omega)
    rw [eCut9,eLowNine,Nat.add_zero] at em
    have um := tenSeventhInterior[growing_row]
      (ActualWidth s) (ActualWidth r) (ActualColumns s) (ActualColumns (s+1))
      uAd nextWidth uGrowing uvMap 9 (by omega) (by omega)
    rw [uLowNine,uEight] at um
    rw [eHighNine] at eReverse9
    exact eighth_eight_ninth_impossible
      (ActualColumns (b+1) 9) (ActualColumns s 9)
      (carry (ActualColumns s) (ActualWidth s-9)) (ActualColumns (s+1) 9)
      (carry (ActualColumns (b+1)) (ActualWidth s-10))
      (carry (ActualColumns s) (ActualWidth s-10))
      eSmall uBound9 eHigh10Bit uHigh10Bit eReverse9 uReverse9 em um vNineLower
  have eEightValue : ActualColumns (b+1) 8=9 := by omega
  obtain ⟨eHighNine,uEightNine,_uHighEight,uHighNine⟩ := eNineCase eEightValue
  have eLowNine : carry (ActualColumns (b+1)) 9=1 := by
    change (ActualColumns (b+1) 8+carry (ActualColumns (b+1)) 8)/10=1
    rw [eEightValue,eLowEight] <;> decide
  have uLowNine : carry (ActualColumns s) 9=0 := by
    change (ActualColumns s 8+carry (ActualColumns s) 8)/10=0
    rw [uEightNine,uLowEight] <;> decide
  have eEmissionNine := eFlatMap 9 (by omega)
  rw [eCut9,eLowNine] at eEmissionNine
  have uEmissionNine := tenSeventhInterior[growing_row]
    (ActualWidth s) (ActualWidth r) (ActualColumns s) (ActualColumns (s+1))
    uAd nextWidth uGrowing uvMap 9 (by omega) (by omega)
  rw [uLowNine,uEightNine,uHighNine,Nat.add_zero] at uEmissionNine
  have reducedU : ActualColumns (s+1) 9=ActualColumns s 9%10+9 := uEmissionNine
  rw [eHighNine] at eReverse9
  rw [uHighNine] at uReverse9
  have earlierNine := ninth_earlier_profile
    (ActualColumns (b+1) 9) (ActualColumns s 9) (ActualColumns (s+1) 9)
    (carry (ActualColumns (b+1)) (ActualWidth s-10))
    (carry (ActualColumns s) (ActualWidth s-10))
    eBound9 eHigh10Bit uHigh10Bit eReverse9 uReverse9
    eEmissionNine reducedU vNineLower vNineUpper
  obtain ⟨eNinthChoices,forFifteen,forSixteen⟩ := earlierNine
  have bEightChoices : ActualColumns b 8=1 ∨ ActualColumns b 8=10 := by
    rw [eEightValue] at bEmissionEight
    rcases bSeven with eightAtB | seventeenAtB <;> omega
  have bOrdinaryNine := (folded_carry_transition (ActualColumns b)
    (ActualWidth b) 8 (by omega) bAd.2.2.2.1).1
  have bNinthForTwo (two : ActualColumns (b+1) 9=2) :
      ActualColumns b 9=1 ∨ ActualColumns b 9=10 := by
    have equation := bEmissionNine
    rw [two] at equation
    rcases bEightChoices with oneAtB | tenAtB <;> omega
  have bNinthForThree (three : ActualColumns (b+1) 9=3) :
      ActualColumns b 9=2 ∨ ActualColumns b 9=11 := by
    have equation := bEmissionNine
    rw [three] at equation
    rcases bEightChoices with oneAtB | tenAtB <;> omega
  have bNinthChoices :
      ActualColumns b 9=1 ∨ ActualColumns b 9=10 ∨
      ActualColumns b 9=2 ∨ ActualColumns b 9=11 := by
    rcases eNinthChoices with two | three
    · have alternatives := bNinthForTwo two
      omega
    · have alternatives := bNinthForThree three
      omega
  have sourceRoom18 : 18≤ActualWidth b := by
    apply Classical.byContradiction
    intro short
    have possibilities : ActualWidth b=13 ∨ ActualWidth b=14 ∨
        ActualWidth b=15 ∨ ActualWidth b=16 ∨ ActualWidth b=17 := by omega
    rcases possibilities with thirteen | fourteen | fifteen | sixteen | seventeenAtB
    · have mirrored := bAd.2.2.2.1 5 (by omega)
      rw [thirteen] at mirrored
      change ActualColumns b 5=ActualColumns b 7 at mirrored
      omega
    · have mirrored := bAd.2.2.2.1 6 (by omega)
      rw [fourteen] at mirrored
      change ActualColumns b 6=ActualColumns b 7 at mirrored
      omega
    · have mirrored := bAd.2.2.2.1 6 (by omega)
      rw [fifteen] at mirrored
      change ActualColumns b 6=ActualColumns b 8 at mirrored
      omega
    · have mirrored := bAd.2.2.2.1 7 (by omega)
      rw [sixteen] at mirrored
      change ActualColumns b 7=ActualColumns b 8 at mirrored
      omega
    · have mirrored := bAd.2.2.2.1 7 (by omega)
      rw [seventeenAtB] at mirrored
      change ActualColumns b 7=ActualColumns b 9 at mirrored
      omega
  refine ⟨kept,sourceRoom18,eEightValue,uEightNine,eHighNine,uHighNine,
    bEightChoices,eNinthChoices,sNineChoices,pNine,rNine,qNine,
    pHighTen,rHighTen,vHighTen,xHighTen,?_,?_⟩
  · intro eightAtS
    obtain ⟨vValue,xValue,yValue,yHighValue⟩ := eightProfile eightAtS
    obtain ⟨eValue,eHighValue,uValue⟩ := forFifteen vValue
    exact ⟨eValue,eHighValue,uValue,vValue,xValue,yValue,yHighValue,bNinthForTwo eValue⟩
  · intro seventeenAtS
    obtain ⟨vValue,xValue,yValue,yHighValue⟩ := seventeenProfile seventeenAtS
    obtain ⟨eValue,eHighValue,uValue⟩ := forSixteen vValue
    have bChoices := bNinthForThree eValue
    have sourceRoom19 : 19≤ActualWidth b := by
      apply Classical.byContradiction
      intro short
      have width18 : ActualWidth b=18 := by omega
      have mirrored := bAd.2.2.2.1 8 (by omega)
      rw [width18] at mirrored
      change ActualColumns b 8=ActualColumns b 9 at mirrored
      omega
    exact ⟨sourceRoom19,eValue,eHighValue,uValue,vValue,xValue,yValue,yHighValue,bChoices⟩

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenNinthHistory.refine_supplied_zero_seventeen_one_eight_ten_ninth

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenNinthHistory
