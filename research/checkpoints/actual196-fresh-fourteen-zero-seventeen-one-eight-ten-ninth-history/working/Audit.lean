import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenNinthHistory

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
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenEighthHistory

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
      (ActualColumns b 9=2 ∨ ActualColumns b 9=11)) :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenNinthHistory.refine_supplied_zero_seventeen_one_eight_ten_ninth b s r W L Q B ports rows event zero seventeen one eight ten

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenNinthHistory.refine_supplied_zero_seventeen_one_eight_ten_ninth

macro "eightTenNinthAudit[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenNinthHistory
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenOneEightTenNinthHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

namespace EightTenNinthPrivateAudit

theorem ninth_upstream_profiles_contract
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
    (z=17 → v=16 ∧ x=13 ∧ y=8 ∧ yn=1) :=
  eightTenNinthAudit[ninth_upstream_profiles] v x y z vn xn yn vBound vnBit xnBit ynBit vReverse xReverse yReverse vx xy ys choices

#print axioms EightTenNinthPrivateAudit.ninth_upstream_profiles_contract

theorem eighth_eight_ninth_impossible_contract
    (e u uh v en un : Nat)
    (eBound : e≤10) (uBound : u≤18)
    (enBit : en≤1) (unBit : un≤1)
    (eReverse : 1=(e+en)/10)
    (uReverse : uh=(u+un)/10)
    (eu : u=e%10+(e+en)%10)
    (uv : v=(u+1)%10+(18+uh)%10)
    (vLower : 15≤v) : False :=
  eightTenNinthAudit[eighth_eight_ninth_impossible] e u uh v en un eBound uBound enBit unBit eReverse uReverse eu uv vLower

#print axioms EightTenNinthPrivateAudit.eighth_eight_ninth_impossible_contract

theorem ninth_earlier_profile_contract
    (e u v en un : Nat)
    (eBound : e≤18) (enBit : en≤1) (unBit : un≤1)
    (eReverse : 0=(e+en)/10)
    (uReverse : 0=(u+un)/10)
    (eu : u=(e+1)%10+(e+en)%10)
    (uv : v=u%10+9)
    (vLower : 15≤v) (vUpper : v≤16) :
    (e=2 ∨ e=3) ∧
    (v=15 → e=2 ∧ en=1 ∧ u=6) ∧
    (v=16 → e=3 ∧ en=0 ∧ u=7) :=
  eightTenNinthAudit[ninth_earlier_profile] e u v en un eBound enBit unBit eReverse uReverse eu uv vLower vUpper

#print axioms EightTenNinthPrivateAudit.ninth_earlier_profile_contract

end EightTenNinthPrivateAudit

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

namespace EightTenNinthPrivateAudit

theorem original_growing_row_contract (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 :=
  tenSeventhInterior[growing_row] K W S P admissible width growing mapped i positive room

#print axioms EightTenNinthPrivateAudit.original_growing_row_contract

theorem original_scalar_contract
    (s sh shNext p pNext r rNext q : Nat)
    (sBound : s≤18) (sBit : shNext≤1)
    (pBit : pNext≤1) (rBit : rNext≤1)
    (sReverse : sh=(s+shNext)/10)
    (pMap : p=s%10+1+sh)
    (pReverse : 1=(p+pNext)/10)
    (rMap : r=p%10+(p+pNext)%10)
    (rReverse : 1=(r+rNext)/10)
    (qMap : q=(r+1)%10+(r+rNext)%10) :
    (s=8 ∨ s=17) ∧ p=9 ∧ r=9 ∧ q=0 ∧
    pNext=1 ∧ rNext=1 ∧ (s=8 → sh=0) ∧ (s=17 → sh=1) :=
  tenSeventhScalar[sixth_one_join] s sh shNext p pNext r rNext q sBound sBit pBit rBit sReverse pMap pReverse rMap rReverse qMap

#print axioms EightTenNinthPrivateAudit.original_scalar_contract

end EightTenNinthPrivateAudit
