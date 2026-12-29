import P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion
import P196.Actual196NongrowthAdjacency.FiveNineZeroStrongFourth
import P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion

/-! SOURCE_ONLY_UNCOMPILED. Generic actual2910 high-source selection. -/
namespace P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.BTenEighteenZeroNineReturn
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem inverse_eleven_seven_twelve (s : List Nat)
    (h : SevenColumn.NoOverflow [11,7,12] s 0 0) : s=[5,13,15] := by
  have computed : SevenColumn.noOverflowPred [11,7,12] 0 0=[[5,13,15]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

private theorem eleven_seven_twelve_width_five_impossible
    (k : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d 5)
    (hprefix : wordPrefix (columnSum d 5) 3=[11,7,12]) : False := by
  have mode : ∀ q K, Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[11,7,12] → DecimalDigits.carry q K=0 := by
    intro q K ad _room image
    have head := congrArg (fun xs : List Nat => xs.getD 0 0) image
    change nextColumns q K 0=11 at head
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨e,K,_can,width,_next,_join,_zero,word⟩ :=
    sevenEightCP154[actual_nongrowing_three]
      k 5 11 7 12 5 13 15 d (by decide) hcanon hprefix mode inverse_eleven_seven_twelve
  have center := congrArg (fun xs : List Nat => xs.getD 2 0) word
  change columnSum e K 2=15 at center
  have K5 : K=5 := width
  simp only [columnSum,reflected,K5,Nat.reduceSub] at center
  omega

theorem actual196_two_nine_ten_high_growing_history
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3 = [2,9,10]) :
    4 ≤ k ∧ 6 ≤ W ∧ 3 ≤ columnSum d W 3 ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧
      L+1 = W ∧ 5 ≤ L ∧ 3 ≤ k-1 ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      carry (columnSum p L) L = 1 ∧
      ∃ (b c e : Nat), b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
        wordPrefix (columnSum p L) 3 = [11,7,3+9*b] ∧
        carry (columnSum p L) 0 = 0 ∧
        carry (columnSum p L) 1 = 1 ∧
        carry (columnSum p L) 2 = 0 ∧
        carry (columnSum p L) 3 = b ∧
        carry (columnSum p L) (L-1) = 0 ∧
        carry (columnSum p L) (L-2) = b ∧
        carry (columnSum p L) (L-3) = c ∧
        carry (columnSum p L) (L-4) = e ∧
        carry (columnSum p L) 4 = (columnSum p L 3+b)/10 ∧
        c = (columnSum p L 3+e)/10 ∧
        columnSum d W 3 =
          (columnSum p L 3+b)%10+(3+9*b+c)%10 ∧
        (W=6 → b=1 ∧ columnSum p L 3=7 ∧ c=0 ∧ columnSum d W 3=10) ∧
        b=1 ∧ 6≤L ∧ 7≤W ∧ wordPrefix (columnSum p L) 4=[11,7,12,0] ∧
        columnSum p L 3=0 ∧ c=0 ∧ columnSum d W 3=3 := by
  have parent := TwoNineTenGrowingFourth.actual196_two_nine_ten_growing_history
    k W d hcanon hprefix
  obtain ⟨clock,room,lower,p,L,canP,adP,width,roomP,clockP,next,join,one,
    b,c,e,hb,hc,he,word,zero,oneLow,zeroLow,bitLow,far1,far2,far3,far4,
    low4,reverse,emitted,corner⟩ := parent
  have bOne : b=1 := by
    by_cases bZero : b=0
    · have low : wordPrefix (columnSum p L) 3=[11,7,3] := by
        simpa only [bZero,Nat.mul_zero,Nat.add_zero] using word
      exact False.elim (ElevenSevenThreeExclusion.actual196_eleven_seven_three_impossible
        (k-1) L p roomP canP low)
    · omega
  have high : wordPrefix (columnSum p L) 3=[11,7,12] := by
    simpa only [bOne,Nat.reduceMul,Nat.reduceAdd] using word
  have six : 6≤L := by
    by_cases large : 6≤L
    · exact large
    · exfalso
      have five : L=5 := by omega
      exact eleven_seven_twelve_width_five_impossible (k-1) p
        (by simpa only [five] using canP) (by simpa only [five] using high)
  have zeroFourth := FiveThirteenFifteenUpperExclusion.actual196_eleven_seven_twelve_fourth_zero
    (k-1) L p six canP high
  have cZero : c=0 := by
    rw [zeroFourth,Nat.zero_add,Nat.div_eq_of_lt (by omega : e<10)] at reverse
    exact reverse
  have current : columnSum d W 3=3 := by
    simpa only [zeroFourth,bOne,cZero,Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] using emitted
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) high
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) high
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) high
  change columnSum p L 0=11 at h0
  change columnSum p L 1=7 at h1
  change columnSum p L 2=12 at h2
  have four : wordPrefix (columnSum p L) 4=[11,7,12,0] := by
    rw [prefix_four,h0,h1,h2,zeroFourth]
  exact ⟨clock,room,lower,p,L,canP,adP,width,roomP,clockP,next,join,one,
    b,c,e,hb,hc,he,word,zero,oneLow,zeroLow,bitLow,far1,far2,far3,far4,
    low4,reverse,emitted,corner,bOne,six,by omega,four,zeroFourth,cZero,current⟩

theorem actual196_two_nine_ten_fourth_eq_three
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[2,9,10]) : columnSum d W 3=3 := by
  obtain ⟨_clock,_room,_lower,p,L,_canP,_adP,_width,_roomP,_clockP,_next,_join,
    _one,b,c,e,_hb,_hc,_he,_word,_zero,_oneLow,_zeroLow,_bitLow,_far1,_far2,
    _far3,_far4,_low4,_reverse,_emitted,_corner,_bOne,_six,_seven,_four,
    _zeroFourth,_cZero,current⟩ := actual196_two_nine_ten_high_growing_history k W d hcanon hprefix
  exact current

theorem actual196_five_nine_zero_selected_fourth_history
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[5,9,0]) :
    FiveNineEarlierAt k W 0 d ∧ 5 ≤ k ∧ 7 ≤ W ∧ 7 ≤ columnSum d W 3 ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (k-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=W ∧ 7 ≤ R ∧ nextWidth (columnSum q R) R=W ∧
      (∀ i, i<W → nextColumns (columnSum q R) R i=columnSum d W i) ∧
      carry (columnSum q R) R=0 ∧ wordPrefix (columnSum q R) 3=[2,9,10] ∧
      [carry (columnSum q R) 0,carry (columnSum q R) 1,
       carry (columnSum q R) 2,carry (columnSum q R) 3]=[0,0,0,1] ∧
      [carry (columnSum q R) R,carry (columnSum q R) (R-1),
       carry (columnSum q R) (R-2),carry (columnSum q R) (R-3)]=[0,1,1,0] ∧
      actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 3=⟨0,1,0,-1,true⟩ ∧
      (R=5 ∨ 7≤R) ∧
      (4 ≤ (k-1) ∧ 6 ≤ R ∧ 3 ≤ columnSum q R 3 ∧
    ∃ (s : Nat → Nat) (J : Nat),
      Canonical (orbit 196 ((k-1)-1)) s J ∧
      Admissible J (columnSum s J) ∧
      J+1 = R ∧ 5 ≤ J ∧ 3 ≤ (k-1)-1 ∧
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
        columnSum d W 3+10*carry (columnSum q R) 4=2*columnSum q R 3+1+f ∧
        3≤columnSum q R 3 ∧ columnSum q R 3≤9 ∧
        (columnSum q R 3=9 → f=0 ∧ columnSum d W 3=9) ∧
        columnSum q R 3=3 ∧ columnSum d W 3=7+f ∧
        (columnSum d W 3=7 ∨ columnSum d W 3=8) := by
  have parent := FiveNineZeroStrongFourth.actual196_five_nine_zero_fourth_lower_history
    k W d hcanon hprefix
  obtain ⟨earlier,clock,width,lower,q,R,canQ,adQ,same,room,next,join,zero,
    word,low,far,cut1,cut2,cut3,corner,growing,f,hf,physical,low4,reverse,
    emitted,sourceLower,sourceUpper,edge⟩ := parent
  have sourceThree := actual196_two_nine_ten_fourth_eq_three (k-1) R q canQ word
  have lowZero : carry (columnSum q R) 4=0 := by
    simpa only [sourceThree,Nat.reduceAdd,Nat.reduceDiv] using low4
  have form : columnSum d W 3=7+f := by
    simpa only [sourceThree,lowZero,Nat.mul_zero,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] using emitted
  have selected : columnSum d W 3=7 ∨ columnSum d W 3=8 := by omega
  exact ⟨earlier,clock,width,lower,q,R,canQ,adQ,same,room,next,join,zero,
    word,low,far,cut1,cut2,cut3,corner,growing,f,hf,physical,low4,reverse,
    emitted,sourceLower,sourceUpper,edge,sourceThree,form,selected⟩

theorem actual196_five_nine_zero_fourth_seven_or_eight
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[5,9,0]) :
    columnSum d W 3=7 ∨ columnSum d W 3=8 := by
  obtain ⟨_earlier,_clock,_width,_lower,q,R,_canQ,_adQ,_same,_room,_next,_join,_zero,
    _word,_low,_far,_cut1,_cut2,_cut3,_corner,_growing,f,_hf,_physical,_low4,_reverse,
    _emitted,_sourceLower,_sourceUpper,_edge,_sourceThree,_form,selected⟩ :=
    actual196_five_nine_zero_selected_fourth_history k W d hcanon hprefix
  exact selected

end P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection

#print axioms P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_two_nine_ten_high_growing_history

#print axioms P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_two_nine_ten_fourth_eq_three

#print axioms P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_five_nine_zero_selected_fourth_history

#print axioms P196.Actual196NongrowthAdjacency.TwoNineTenHighSelection.actual196_five_nine_zero_fourth_seven_or_eight
