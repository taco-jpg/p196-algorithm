import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenForcedFifthOneHistory

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal SevenColumnProjection Direct196Nongrowth
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenSmallFourthRestriction

example
    (b s r W L : Nat) (Q B : Nat → Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17) :
    ((((FreshFourteenSmallFourthPortsData b s r W ∧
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
    (ActualColumns r 4=1 ∨ ActualColumns r 4=3)) ∧ ActualColumns r 4=1 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenForcedFifthOneHistory.refine_supplied_zero_seventeen_fifth_one b s r W L Q B ports rows event zero seventeen

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenForcedFifthOneHistory.refine_supplied_zero_seventeen_fifth_one

example
    (b s r W L : Nat) (Q B : Nat → Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17) :
    (((FreshFourteenSmallFourthPortsData b s r W ∧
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
    (ActualColumns r 4=1 ∨ ActualColumns r 4=3) :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthSeventeenFifthOneThreeHistory.refine_supplied_zero_fourth_seventeen_fifth_one_or_three b s r W L Q B ports rows event zero seventeen

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthSeventeenFifthOneThreeHistory.refine_supplied_zero_fourth_seventeen_fifth_one_or_three

example
    (b s r W L : Nat) (Q B : Nat → Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3) : False :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeExclusion.supplied_zero_seventeen_three_impossible b s r W L Q B ports rows event zero seventeen three

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeExclusion.supplied_zero_seventeen_three_impossible

