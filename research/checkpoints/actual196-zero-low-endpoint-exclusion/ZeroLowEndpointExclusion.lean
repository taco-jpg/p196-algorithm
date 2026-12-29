import P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing
import P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion

/-! SOURCE_ONLY_UNCOMPILED. Consume the accepted actual1173 exclusion on
the SAME rows of the existing ZeroLow history. No own-width restriction. -/
namespace P196.Actual196NongrowthAdjacency.ZeroLowEndpointExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.BTenEighteenZeroNineReturn
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_five_nine_zero_nine_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[5,9,0,9]) : False := by
  have history := FiveNineZeroNineLowGrowing.actual196_five_nine_zero_nine_low_growing_history
    k W d hcanon hprefix
  obtain ⟨_earlier,_clock,_width,_lower,q,R,_canQ,_adQ,_sameQ,_roomQ,
    _nextQ,_joinQ,_zeroQ,_prefixQ,_lowQ,_farQ,_cut1,_cut2,_cut3,_cornerQ,
    growing,_last⟩ := history
  obtain ⟨_clockQ,_roomR,_lowerQ,s,J,canS,_adS,_widthS,_roomS,_clockS,
    _nextS,_joinS,_oneS,b,c,e,_hb,_hc,_he,_prefixS,
    _zeroS,_oneLow,_zeroLow,_bitLow,_far1,_far2,_far3,_far4,
    _low4,_reverse,_emitted,_cornerS,roomSix,_bZero,word,_fourth⟩ := growing
  exact ElevenSevenThreeExclusion.actual196_eleven_seven_three_impossible
    ((k-1)-1) J s (by omega) canS word

theorem actual196_ten_eighteen_zero_selected_fourth_history
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,18,0]) :
    TenEighteenEarlierAt k W 0 d ∧ 6 ≤ k ∧ 7 ≤ W ∧ 14 ≤ columnSum d W 3 ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      L=W ∧ 7≤L ∧ nextWidth (columnSum p L) L=W ∧
      (∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i) ∧
      carry (columnSum p L) L=0 ∧ wordPrefix (columnSum p L) 3=[5,9,0] ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3]=[0,0,0,0] ∧
      [carry (columnSum p L) L,carry (columnSum p L) (L-1),
       carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)]=[0,0,0,0] ∧
      actualState L (columnSum p L) 1=⟨0,0,0,-1,true⟩ ∧
      actualState L (columnSum p L) 2=⟨0,0,0,-1,true⟩ ∧
      actualState L (columnSum p L) 3=⟨0,0,0,-1,true⟩ ∧
      SevenColumn.NoOverflow [10,18,0,columnSum d W 3]
        (wordPrefix (columnSum p L) 4) 0 0 ∧
      (FiveNineEarlierAt (k-1) L 0 p ∧ 5 ≤ (k-1) ∧ 7 ≤ L ∧ 7 ≤ columnSum p L 3 ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 ((k-1)-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=L ∧ 7 ≤ R ∧ nextWidth (columnSum q R) R=L ∧
      (∀ i, i<L → nextColumns (columnSum q R) R i=columnSum p L i) ∧
      carry (columnSum q R) R=0 ∧ wordPrefix (columnSum q R) 3=[2,9,10] ∧
      [carry (columnSum q R) 0,carry (columnSum q R) 1,
       carry (columnSum q R) 2,carry (columnSum q R) 3]=[0,0,0,1] ∧
      [carry (columnSum q R) R,carry (columnSum q R) (R-1),
       carry (columnSum q R) (R-2),carry (columnSum q R) (R-3)]=[0,1,1,0] ∧
      actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 3=⟨0,1,0,-1,true⟩ ∧
      (R=5 ∨ 7≤R) ∧
      (4 ≤ ((k-1)-1) ∧ 6 ≤ R ∧ 3 ≤ columnSum q R 3 ∧
    ∃ (s : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (((k-1)-1)-1)) s J ∧
      Admissible J (columnSum s J) ∧
      J+1 = R ∧ 5 ≤ J ∧ 3 ≤ ((k-1)-1)-1 ∧
      nextWidth (columnSum s J) J = R ∧
      (∀ i, i < R → nextColumns (columnSum s J) J i = columnSum q R i) ∧
      carry (columnSum s J) J = 1 ∧
      ∃ (b c e : Nat), b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
        wordPrefix (columnSum s J) 3 = [11,7,3+9*b] ∧
        carry (columnSum s J) 0 = 0 ∧
        carry (columnSum s J) 1 = 1 ∧
        carry (columnSum s J) 2 = 0 ∧
        carry (columnSum s J) 3 = b ∧
        carry (columnSum s J) (J-1) = 0 ∧
        carry (columnSum s J) (J-2) = b ∧
        carry (columnSum s J) (J-3) = c ∧
        carry (columnSum s J) (J-4) = e ∧
        carry (columnSum s J) 4 = (columnSum s J 3+b)/10 ∧
        c = (columnSum s J 3+e)/10 ∧
        columnSum q R 3 =
          (columnSum s J 3+b)%10+(3+9*b+c)%10 ∧
        (R=6 → b=1 ∧ columnSum s J 3=7 ∧ c=0 ∧ columnSum q R 3=10)) ∧
      ∃ f : Nat, f≤1 ∧ f=carry (columnSum q R) (R-4) ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        0=(columnSum q R 3+f)/10 ∧
        columnSum p L 3+10*carry (columnSum q R) 4=2*columnSum q R 3+1+f ∧
        3≤columnSum q R 3 ∧ columnSum q R 3≤9 ∧
        (columnSum q R 3=9 → f=0 ∧ columnSum p L 3=9)) ∧
      ∃ c : Nat, c<2 ∧ carry (columnSum p L) (L-4)=c ∧
        (columnSum p L 3+c)/10=0 ∧
        columnSum d W 3=columnSum p L 3%10+(columnSum p L 3+c)%10 ∧
        actualState L (columnSum p L) 4=⟨0,columnSum p L 3/10,c,-1,true⟩ ∧
        columnSum p L 3≤9 ∧ columnSum d W 3=2*columnSum p L 3+c ∧
        (columnSum p L 3=9 → c=0 ∧ columnSum d W 3=18) ∧
        (columnSum p L 3=7 ∨ columnSum p L 3=8) ∧
        14≤columnSum d W 3 ∧ columnSum d W 3≤17 := by
  have parent := FiveNineZeroStrongFourth.actual196_ten_eighteen_zero_fourth_lower_history
    k W d hcanon hprefix
  obtain ⟨earlier,clock,width,lower,p,L,canP,adP,same,room,next,join,zero,word,
    low,far,cut1,cut2,cut3,no,inner,c,hc,physical,reverse,modEq,cut4,
    upper,emitted,edge⟩ := parent
  have lowerP : 7≤columnSum p L 3 := inner.2.2.2.1
  have notNine : columnSum p L 3≠9 := by
    intro nine
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
    have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
    change columnSum p L 0=5 at h0
    change columnSum p L 1=9 at h1
    change columnSum p L 2=0 at h2
    have four : wordPrefix (columnSum p L) 4=[5,9,0,9] := by
      rw [prefix_four,h0,h1,h2,nine]
    exact actual196_five_nine_zero_nine_impossible (k-1) L p canP four
  have selected : columnSum p L 3=7 ∨ columnSum p L 3=8 := by omega
  exact ⟨earlier,clock,width,lower,p,L,canP,adP,same,room,next,join,zero,word,
    low,far,cut1,cut2,cut3,no,inner,c,hc,physical,reverse,modEq,cut4,
    upper,emitted,edge,selected,by omega,by omega⟩

theorem actual196_ten_eighteen_zero_fourth_range
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,18,0]) :
    14≤columnSum d W 3 ∧ columnSum d W 3≤17 := by
  obtain ⟨_earlier,_clock,_width,lower,p,L,_canP,_adP,_same,_room,_next,_join,
    _zero,_word,_low,_far,_cut1,_cut2,_cut3,_no,_inner,c,_hc,_physical,
    _reverse,_modEq,_cut4,_upper,_emitted,_edge,_selected,_lowerAgain,upper⟩ :=
    actual196_ten_eighteen_zero_selected_fourth_history k W d hcanon hprefix
  exact ⟨lower,upper⟩

theorem actual196_ten_eighteen_zero_eighteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[10,18,0,18]) : False := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  change columnSum d W 0=10 at h0
  change columnSum d W 1=18 at h1
  change columnSum d W 2=0 at h2
  change columnSum d W 3=18 at h3
  have three : wordPrefix (columnSum d W) 3=[10,18,0] := by
    rw [prefix_three,h0,h1,h2]
  have bound := actual196_ten_eighteen_zero_fourth_range k W d hcanon three
  omega

end P196.Actual196NongrowthAdjacency.ZeroLowEndpointExclusion

#print axioms P196.Actual196NongrowthAdjacency.ZeroLowEndpointExclusion.actual196_five_nine_zero_nine_impossible

#print axioms P196.Actual196NongrowthAdjacency.ZeroLowEndpointExclusion.actual196_ten_eighteen_zero_selected_fourth_history

#print axioms P196.Actual196NongrowthAdjacency.ZeroLowEndpointExclusion.actual196_ten_eighteen_zero_fourth_range

#print axioms P196.Actual196NongrowthAdjacency.ZeroLowEndpointExclusion.actual196_ten_eighteen_zero_eighteen_impossible
