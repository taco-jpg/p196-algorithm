import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenSmallFourthRestriction
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightSeventhHistory
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction

example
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
      carry (ActualColumns s) (ActualWidth s-9)=0) :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory.refine_supplied_zero_seventeen_one_eight_ten_eighth b s r W L Q B ports rows event zero seventeen one eight ten

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory.refine_supplied_zero_seventeen_one_eight_ten_eighth

macro "eightTenAudit[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

namespace EightTenEighthPrivateAudit

theorem sixth_ten_profile_contract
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
      x=11 ∧ xn=1 ∧ y=4 ∧ yn=1 :=
  eightTenAudit[sixth_ten_profile] e u v x y en vn xn yn eChoice uLower uUpper uv xLower xUpper yUpper enBit vnBit xnBit ynBit eu vx xy ys yReverse

#print axioms EightTenEighthPrivateAudit.sixth_ten_profile_contract

theorem seventh_ten_profiles_contract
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
      v=8 ∧ vn=1 ∧ x=18 ∧ xn=1 ∧ y=18 ∧ yn=1) :=
  eightTenAudit[seventh_ten_profiles] e u uh v x y z en un vn xn yn eBound uBound enBit unBit vnBit xnBit ynBit eReverse uReverse vReverse xReverse yReverse eu uv vx xy ys choices

#print axioms EightTenEighthPrivateAudit.seventh_ten_profiles_contract

theorem seventh_neutral_eighth_impossible_contract
    (e u v en un vn : Nat)
    (eBound : e≤18) (enBit : en≤1) (unBit : un≤1) (vnBit : vn≤1)
    (eReverse : 1=(e+en)/10)
    (uReverse : 1=(u+un)/10)
    (vReverse : 1=(v+vn)/10)
    (eu : u=e%10+(e+en)%10)
    (uv : v=(u+1)%10) : False :=
  eightTenAudit[seventh_neutral_eighth_impossible] e u v en un vn eBound enBit unBit vnBit eReverse uReverse vReverse eu uv

#print axioms EightTenEighthPrivateAudit.seventh_neutral_eighth_impossible_contract

theorem seventh_seventeen_eighth_impossible_contract
    (v x y vn xn yn : Nat)
    (vBound : v≤11) (vnBit : vn≤1) (xnBit : xn≤1) (ynBit : yn≤1)
    (vReverse : 1=(v+vn)/10)
    (xReverse : 1=(x+xn)/10)
    (yReverse : 1=(y+yn)/10)
    (vx : x=v%10+(v+vn)%10)
    (xy : y=(x+1)%10+(x+xn)%10) : False :=
  eightTenAudit[seventh_seventeen_eighth_impossible] v x y vn xn yn vBound vnBit xnBit ynBit vReverse xReverse yReverse vx xy

#print axioms EightTenEighthPrivateAudit.seventh_seventeen_eighth_impossible_contract

theorem eighth_upstream_profile_contract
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
    (e=9 → en=0 ∧ u=9 ∧ uh=0 ∧ un=0) :=
  eightTenAudit[eighth_upstream_profile] e u uh v x y z en un vn xn yn eLower eBound uBound enBit unBit vnBit xnBit ynBit eReverse uReverse vReverse xReverse eu uv vx xy ys

#print axioms EightTenEighthPrivateAudit.eighth_upstream_profile_contract

theorem eighth_outgoing_profile_contract
    (z sh p pn r rn q : Nat)
    (zLower : 1≤z) (zUpper : z≤2) (shBit : sh≤1)
    (pnBit : pn≤1) (rnBit : rn≤1)
    (pMap : p=z+8+sh)
    (pReverse : 1=(p+pn)/10)
    (rMap : r=p%10+(p+pn)%10)
    (rReverse : 1=(r+rn)/10)
    (qMap : q=(r+1)%10+(r+rn)%10) :
    z=1 ∧ sh=0 ∧ p=9 ∧ pn=1 ∧ r=9 ∧ rn=1 ∧ q=0 :=
  eightTenAudit[eighth_outgoing_profile] z sh p pn r rn q zLower zUpper shBit pnBit rnBit pMap pReverse rMap rReverse qMap

#print axioms EightTenEighthPrivateAudit.eighth_outgoing_profile_contract

end EightTenEighthPrivateAudit

example
    (b s r W L : Nat) (Q B : Nat → Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (one : ActualColumns r 4=1)
    (eight : ActualColumns r 5=8) :
    (((((FreshFourteenSmallFourthPortsData b s r W ∧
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
      carry (ActualColumns (s+3)) (ActualWidth r-7)=0) :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightSeventhHistory.refine_supplied_zero_seventeen_one_eight_seventh b s r W L Q B ports rows event zero seventeen one eight

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightSeventhHistory.refine_supplied_zero_seventeen_one_eight_seventh

example
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17) (one : S 4=1)
    (sixthTen : S 6=10) :
    (ReturnRows K W L S P R Q B ∧
    ReturnInteriorAt K W S P R Q 2 ∧
    S 2=9 ∧ S 3=17 ∧ S 4=1 ∧
    P 2=17 ∧ R 2=14 ∧ Q 2=9 ∧
    carry S (K-4)=0 ∧ carry S 4=1 ∧ carry S 5=0 ∧
    P 3=7 ∧ P 4=9 ∧ carry P (W-4)=1 ∧ carry P (W-5)=1 ∧
    R 3=16 ∧ R 4=9 ∧ carry R (W-4)=1 ∧ carry R (W-5)=1 ∧
    Q 3=14 ∧ Q 4=0 ∧
    (S 5=8 ∨ S 5=17) ∧ P 5=9 ∧ R 5=9 ∧ Q 5=0 ∧
    carry P (W-6)=1 ∧ carry R (W-6)=1 ∧
    (S 5=8 → carry S (K-5)=0) ∧
    (S 5=17 → carry S (K-5)=1)) ∧
    P 6=9 ∧ R 6=9 ∧ Q 6=0 ∧
    carry P (W-7)=1 ∧ carry R (W-7)=1 ∧
    ((S 7=8 ∨ S 7=17) ∧ P 7=9 ∧ R 7=9 ∧ Q 7=0 ∧
      carry P (W-8)=1 ∧ carry R (W-8)=1 ∧
      (S 7=8 → carry S (K-7)=0) ∧
      (S 7=17 → carry S (K-7)=1)) :=
  @P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction.supplied_source_nine_seventeen_one_sixth_ten_seventh K W L S P R Q B rows event nine seventeen one sixthTen

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction.supplied_source_nine_seventeen_one_sixth_ten_seventh

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  @DecimalDigits.carry_bounded q L hq

#print axioms DecimalDigits.carry_bounded

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  @FoldedDecimal.folded_carry_transition q L i hi hs

#print axioms FoldedDecimal.folded_carry_transition

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 :=
  @FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

#print axioms FoldedDecimal.folded_emission_no_overflow

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =
      2 * q i + carry q i + carry q (L - 1 - i) :=
  @FoldedDecimal.next_column_no_overflow q L i hi hs hc

#print axioms FoldedDecimal.next_column_no_overflow

namespace EightTenEighthPrivateAudit

theorem original_growing_row_contract (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 :=
  tenSeventhInterior[growing_row] K W S P admissible width growing mapped i positive room

#print axioms EightTenEighthPrivateAudit.original_growing_row_contract

end EightTenEighthPrivateAudit
