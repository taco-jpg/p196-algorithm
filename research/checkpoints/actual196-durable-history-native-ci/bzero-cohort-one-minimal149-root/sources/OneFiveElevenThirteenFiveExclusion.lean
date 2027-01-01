import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveTwelveExclusion
import P196.Actual196BandP1TerminalHistories

/-! SOURCE_ONLY_UNCOMPILED.
The whole actual [1,5,11,13,5] prefix is excluded. Its existing growing
source alternatives are retained; the remaining [10,4,7,15,9] row reaches
[1,5,10,13,18] through the SAME actual nongrowing witnesses.
Accepted Band terminal mode and scalar contracts are reused directly.
No inverse or forward evaluator is used. -/
namespace P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.TenFourSevenSixteenNeutralSourceExclusion
open P196.Actual196NongrowthAdjacency.TenFourSixteenFifteenNineExclusion
set_option autoImplicit false
set_option Elab.async false

macro "neutralFiveRightCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFourSixteenFifteenNineExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

macro "neutralFiveSourceCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFourSevenSixteenNeutralSourceExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

macro "neutralFiveSaturatedCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveTwelveExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem five_ends_wide
    (q : Nat → Nat) (W A B C D E : Nat) (ad : Admissible W q)
    (room : 5≤W) (ends : A≠E)
    (word : wordPrefix q 5=[A,B,C,D,E]) : 6≤W := by
  by_cases five : W=5
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have last := congrArg (fun xs : List Nat => xs.getD 4 0) word
    change q 0=A at first
    change q 4=E at last
    have reflection := ad.2.2.2.1 0 (by omega)
    rw [five] at reflection
    change q 0=q 4 at reflection
    exact False.elim (ends (first.symm.trans (reflection.trans last)))
  · omega

private theorem image_five
    (q : Nat → Nat) (K W : Nat) (d : Nat → Nat) (room : 5≤W)
    (columns : ∀ i, i<W → nextColumns q K i=columnSum d W i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d W) 5 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega)]

private theorem head_one_five_tail
    (q : Nat → Nat) (K A B C D : Nat)
    (ad : Admissible K q) (room : 5≤K)
    (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix (nextColumns q K) 5=[1,A,B,C,D]) :
    q 0=10 ∧
      OverflowTail [A,B,C,D] (segment q 1 4) 10 1 1 := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (nextColumns q K) 4=[1,A,B,C] at four
  have frame := Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    1 A B C (by decide) (by decide) q K ad (by omega) mode four
  have head : q 0=10 := frame.1
  have tail := actual_overflowTail q K 1 4 ad (by decide) (by omega) mode
  rw [Nat.sub_self,show K-1+1=K by omega,mode] at tail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at tail
  have rest := congrArg List.tail word
  change segment (nextColumns q K) 1 4=[A,B,C,D] at rest
  rw [rest,head] at tail
  change OverflowTail [A,B,C,D] (segment q 1 4) 10 1 1 at tail
  exact ⟨head,tail⟩

private theorem one_five_ten_thirteen_cap
    (V : Nat) (s : List Nat)
    (tail : OverflowTail [5,10,13,V] s 10 1 1) : V≤17 := by
  obtain ⟨A,z,_s1,_list1,hA,hz,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,u,_s2,_list2,hB,hu,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,v,_s3,_list3,hC,hv,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨D,w,_s4,_list4,_hD,hw,reverseC,fifth,_tail4⟩ := overflow_uncons tail3
  have first := growing_source_balance 1 4 1 A z u
    (by decide) (by decide) (by decide) hA hz hu outer second reverseA
  rw [first.1] at reverseA
  rw [first.2,first.1] at third
  have middleBalance := growing_source_balance 4 6 z B u v
    (by decide) (by decide) hz hB hu hv reverseA third reverseB
  rw [middleBalance.1] at reverseB
  rw [first.2,middleBalance.2,middleBalance.1] at fourth
  have last := growing_source_balance 6 7 u C v w
    (by decide) (by decide) hu hC hv hw reverseB fourth reverseC
  rw [last.1] at reverseC
  rw [first.2,middleBalance.2,last.2,last.1] at fifth
  exact (growing_output_bounds 7 v V D w hv hw reverseC fifth).2

theorem actual_one_five_ten_thirteen_fifth_le_seventeen
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,5,10,13]) :
    columnSum d W 4≤17 := by
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change columnSum d W 0=1 at first
  change columnSum d W 1=5 at second
  change columnSum d W 2=10 at third
  change columnSum d W 3=13 at fourth
  have currentRoom : 6≤W := by
    by_cases five : W=5
    · have reflection := (canonical_admissible _ _ _ can).2.2.2.1 1 (by omega)
      have index : W-1-1=3 := by omega
      rw [index,second,fourth] at reflection
      omega
    · omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sourceWidth : K+1=W := by simpa [nextWidth,mode] using width
  have sourceRoom : 5≤K := by omega
  have five : wordPrefix (columnSum d W) 5=
      [1,5,10,13,columnSum d W 4] := by
    change [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4]=_
    rw [first,second,third,fourth]
  have image := (image_five (columnSum e K) K W d room columns).trans five
  have tail := (head_one_five_tail (columnSum e K) K 5 10 13
    (columnSum d W 4) (canonical_admissible _ _ _ ce) sourceRoom mode image).2
  exact one_five_ten_thirteen_cap _ _ tail

private theorem two_eleven_one_eight_source
    (s : List Nat) (no : NoOverflow [2,11,1,8,17] s 0 0) :
    s=[1,5,10,13,18] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=1 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 11 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=5 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 1 A2 0 1 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=10 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 8 A3 1 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=13 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 1=1 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    nongrowing_uncons tail4
  have value4 := (nongrowing_inverse_unique 17 A4 1 1 z4
    (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 image4).1
  change A4=18 at value4
  cases tail5
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]

private theorem five_two_three_seventeen_source
    (s : List Nat) (no : NoOverflow [5,2,3,17,14] s 0 0) :
    s=[2,11,1,8,17] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 5 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=2 at value0
  change z0=1 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 2 A1 0 1 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=11 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=1 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 3 A2 1 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=1 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 1=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 17 A3 0 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=8 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=0 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    nongrowing_uncons tail4
  have value4 := (nongrowing_inverse_unique 14 A4 0 1 z4
    (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 image4).1
  change A4=17 at value4
  cases tail5
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]

private theorem ten_four_seven_fifteen_source
    (s : List Nat) (no : NoOverflow [10,4,7,15,9] s 0 0) :
    s=[5,2,3,17,14] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 4 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=2 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 7 A2 0 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=3 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 15 A3 0 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=17 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    nongrowing_uncons tail4
  have value4 := neutralFiveRightCore[low_one_high_one_nine]
    A4 z4 bound4 bit4 reverse4 image4
  cases tail5
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]

private theorem actual_two_eleven_one_eight_seventeen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,11,1,8,17]) : False := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[2,11,1,8] at four
  obtain ⟨e,K,ce,sameWidth,_width,columns,mode,_fourNo⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      t W 1 8 d room can four
  have image := (image_five (columnSum e K) K W d room columns).trans word
  have no := nongrowing_prefix (columnSum e K) K 5 [2,11,1,8,17]
    (canonical_admissible _ _ _ ce) (by omega) mode image
  have source := two_eleven_one_eight_source _ no
  have sourceFour := congrArg (fun xs : List Nat => xs.take 4) source
  change wordPrefix (columnSum e K) 4=[1,5,10,13] at sourceFour
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) source
  change columnSum e K 4=18 at fifth
  have bound := actual_one_five_ten_thirteen_fifth_le_seventeen
    (t-1) K e (by omega) ce sourceFour
  omega

private theorem actual_five_two_three_seventeen_fourteen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[5,2,3,17,14]) : False := by
  have currentRoom := five_ends_wide (columnSum d W) W 5 2 3 17 14
    (canonical_admissible _ _ _ can) room (by decide) word
  obtain ⟨e,K,step,sameWidth,no⟩ :=
    neutralFiveRightCore[actual_five_previous]
      t W d [5,2,3,17,14] currentRoom can word
      neutralFiveSourceCore[five_two_mode]
  have source := five_two_three_seventeen_source _ no
  exact actual_two_eleven_one_eight_seventeen_impossible
    (t-1) K e (by omega) step.1 source

theorem actual_ten_four_seven_fifteen_nine_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,7,15,9]) : False := by
  have currentRoom := five_ends_wide (columnSum d W) W 10 4 7 15 9
    (canonical_admissible _ _ _ can) room (by decide) word
  obtain ⟨e,K,step,sameWidth,no⟩ :=
    neutralFiveRightCore[actual_five_previous]
      t W d [10,4,7,15,9] currentRoom can word
      neutralFiveSourceCore[ten_four_seven_mode]
  have source := ten_four_seven_fifteen_source _ no
  exact actual_five_two_three_seventeen_fourteen_impossible
    (t-1) K e (by omega) step.1 source

private theorem actual_saturated_five_source_impossible
    (t W a b : Nat) (d : Nat → Nat) (room : 5≤W) (ha : a<2) (hb : b<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4+9*a,7+9*b,15,9]) : False := by
  have currentRoom := five_ends_wide (columnSum d W) W 10 (4+9*a) (7+9*b) 15 9
    (canonical_admissible _ _ _ can) room (by decide) word
  rcases (show a=0 ∨ a=1 by omega) with aZero | aOne
  · rcases aZero with rfl
    rcases (show b=0 ∨ b=1 by omega) with bZero | bOne
    · rcases bZero with rfl
      exact actual_ten_four_seven_fifteen_nine_impossible
        t W d room can (by simpa only [Nat.mul_zero,Nat.add_zero] using word)
    · rcases bOne with rfl
      exact actual_ten_four_sixteen_fifteen_nine_impossible
        t W d currentRoom can (by simpa only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] using word)
  · rcases aOne with rfl
    have four := congrArg (fun xs : List Nat => xs.take 4) word
    change wordPrefix (columnSum d W) 4=[10,13,7+9*b,15] at four
    exact actual_ten_thirteen_seven_or_sixteen_fifteen_impossible
      t W b d room hb can four

private theorem one_five_eleven_thirteen_five_source
    (s : List Nat)
    (tail : OverflowTail [5,11,13,5] s 10 1 1) :
    ∃ a b, a<2 ∧ b<2 ∧ s=[4+9*a,7+9*b,15,9] := by
  obtain ⟨A,z,s1,list1,hA,hz,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,u,s2,list2,hB,hu,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,v,s3,list3,hC,hv,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨D,w,s4,list4,hD,hw,reverseC,fifth,tail4⟩ := overflow_uncons tail3
  have first := growing_source_balance 1 4 1 A z u
    (by decide) (by decide) (by decide) hA hz hu outer second reverseA
  rw [first.1] at reverseA
  rw [first.2,first.1] at third
  have middleBalance := growing_source_balance 4 7 z B u v
    (by decide) (by decide) hz hB hu hv reverseA third reverseB
  rw [middleBalance.1] at reverseB
  rw [first.2,middleBalance.2,middleBalance.1] at fourth
  have last := growing_source_balance 7 6 u C v w
    (by decide) (by decide) hu hC hv hw reverseB fourth reverseC
  rw [first.2,middleBalance.2,last.2,last.1] at fifth
  change 5=(D+v)%10+(6+9*v+w)%10 at fifth
  cases tail4 with
  | nil terminal =>
      obtain ⟨r,hr,reverseD⟩ := terminal
      change (D+r)/10=w at reverseD
      have chosen := neutralFiveSaturatedCore[fifth_five_scalar]
        D v w r (by omega) hv hw hr reverseD.symm fifth
      obtain ⟨vOne,_wZero,dNine,_rZero⟩ := chosen
      have thirdSource : C=15 := by rw [last.1,vOne]
      refine ⟨z,u,hz,hu,?_⟩
      rw [list1,list2,list3,list4,first.1,middleBalance.1,thirdSource,dNine]

theorem actual_one_five_eleven_thirteen_five_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,5,11,13,5]) : False := by
  have currentRoom := five_ends_wide (columnSum d W) W 1 5 11 13 5
    (canonical_admissible _ _ _ can) room (by decide) word
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at first
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sourceWidth : K+1=W := by simpa [nextWidth,mode] using width
  have sourceRoom : 5≤K := by omega
  have image := (image_five (columnSum e K) K W d room columns).trans word
  obtain ⟨head,tail⟩ := head_one_five_tail (columnSum e K) K 5 11 13 5
    (canonical_admissible _ _ _ ce) sourceRoom mode image
  obtain ⟨a,b,ha,hb,source⟩ := one_five_eleven_thirteen_five_source _ tail
  have five : wordPrefix (columnSum e K) 5=[10,4+9*a,7+9*b,15,9] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 4=_
    rw [head,source]
  exact actual_saturated_five_source_impossible
    (t-1) K a b e sourceRoom ha hb ce five

#print axioms actual_one_five_ten_thirteen_fifth_le_seventeen
#print axioms actual_ten_four_seven_fifteen_nine_impossible
#print axioms actual_one_five_eleven_thirteen_five_impossible
end P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion
