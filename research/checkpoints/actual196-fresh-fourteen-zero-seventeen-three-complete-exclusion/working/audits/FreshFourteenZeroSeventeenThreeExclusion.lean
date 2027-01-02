import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeExclusion

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal SevenColumnProjection Direct196Nongrowth
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts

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

example
    (b s r W L : Nat) (Q B : Nat → Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3) :
    ((FreshFourteenSmallFourthPortsData b s r W ∧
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
    (ActualColumns s 4=9 ∧ ActualColumns (s+1) 4=15 ∧
      ActualColumns (s+2) 4=10 ∧ ActualColumns (s+3) 4=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      carry (ActualColumns s) (ActualWidth s-5)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-5)=1 ∧
      ActualColumns s 5=11 ∧ ActualColumns (s+1) 5=1 ∧
      ActualColumns (s+2) 5=4 ∧ ActualColumns (s+3) 5=10 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-6)=1 ∧
      ActualColumns (s+1) 6=9 ∧ ActualColumns (s+2) 6=9 ∧
      ActualColumns (s+3) 6=9 ∧ ActualColumns r 6=0)) ∧
    (((ActualColumns r) 5=1 ∨ (ActualColumns r) 5=10) ∧
      (ActualColumns (r+1)) 4=11 ∧ (ActualColumns (r+2)) 4=2 ∧ Q 3=13 ∧ Q 4=5 ∧ B 4=9 ∧
      carry (ActualColumns (r+1)) (W-5)=0 ∧ carry (ActualColumns (r+2)) (W-5)=0 ∧
      (ActualColumns (r+1)) 5=4 ∧ (ActualColumns (r+2)) 5=9 ∧ Q 5=18 ∧ B 5=14 ∧
      carry (ActualColumns (r+1)) (W-6)=0 ∧ carry (ActualColumns (r+2)) (W-6)=0 ∧ carry Q (W-5)=1) ∧
    ActualColumns r 5=1 ∧ ActualColumns r 6=0 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeForcedOneHistory.supplied_zero_seventeen_three_forced_one_history b s r W L Q B ports rows event zero seventeen three

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeForcedOneHistory.supplied_zero_seventeen_three_forced_one_history

example
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3)
    (one : ActualColumns r 5=1) :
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
    (ActualColumns s 4=9 ∧ ActualColumns (s+1) 4=15 ∧
      ActualColumns (s+2) 4=10 ∧ ActualColumns (s+3) 4=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      carry (ActualColumns s) (ActualWidth s-5)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-5)=1 ∧
      ActualColumns s 5=11 ∧ ActualColumns (s+1) 5=1 ∧
      ActualColumns (s+2) 5=4 ∧ ActualColumns (s+3) 5=10 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-6)=1 ∧
      ActualColumns (s+1) 6=9 ∧ ActualColumns (s+2) 6=9 ∧
      ActualColumns (s+3) 6=9 ∧ ActualColumns r 6=0)) ∧
    11≤ActualWidth b ∧
    (ActualColumns b 5=6 ∨ ActualColumns b 5=15) ∧
    (ActualColumns b 6=7 ∨ ActualColumns b 6=16) ∧
    ActualColumns (b+1) 5=15 ∧ ActualColumns (b+1) 6=13 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-6)=1 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-7)=0 ∧
    ActualColumns s 6=7 ∧ carry (ActualColumns s) (ActualWidth s-6)=0 ∧
    carry (ActualColumns (s+1)) (ActualWidth r-7)=1 ∧
    carry (ActualColumns (s+2)) (ActualWidth r-7)=1 ∧
    carry (ActualColumns (s+3)) (ActualWidth r-7)=1) ∧ ActualColumns r 7≤3 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound.supplied_zero_seventeen_three_one_seventh_le_three b s r W ports zero seventeen three one

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound.supplied_zero_seventeen_three_one_seventh_le_three

example
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17) (three : S 4=3)
    (one : S 5=1) (zeroSix : S 6=0) (smallSeven : S 7≤3) : False :=
  @P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeOneZeroSmallSeventhExclusion.supplied_source_nine_seventeen_three_one_zero_small_seventh_impossible K W L S P R Q B rows event nine seventeen three one zeroSix smallSeven

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeOneZeroSmallSeventhExclusion.supplied_source_nine_seventeen_three_one_zero_small_seventh_impossible

