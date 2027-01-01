import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The c=1,u=0 branch retains three SAME nongrowing predecessors and their
SAME growing predecessor. Both original sixth bits remain. The earlier
growing source is [10,4,6,7,9,14+v]; no exclusion of this last row is claimed.
Only accepted scalar/mode contracts and the exact retained parent are used.
No inverse or forward evaluator is called. -/
namespace P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion
set_option autoImplicit false
set_option Elab.async false

macro "cOneBandCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1EscapeRestriction
  let ns := `Actual196BandP1EscapeRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (ns ++ n.getId))).raw⟩

macro "cOneTerminalCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1TerminalHistories
  let ns := `Actual196BandP1TerminalHistories
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (ns ++ n.getId))).raw⟩

macro "cOneCapCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

macro "cOneRightCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFourSixteenFifteenNineExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

macro "cOneSelectedCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem image_six
    (q : Nat → Nat) (K W : Nat) (d : Nat → Nat) (room : 6≤W)
    (columns : ∀ i, i<W → nextColumns q K i=columnSum d W i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d W) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4,columnSum d W 5]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]

private theorem ten_thirteen_six_seven_source
    (s : List Nat) (no : NoOverflow [10,13,6,7] s 0 0) :
    s=[5,6,13,3] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 13 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=6 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 6 A2 0 1 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=13 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have value3 :=
    (nongrowing_inverse_unique 7 A3 1 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3).1
  change A3=3 at value3
  cases tail4
  rw [list0,list1,list2,list3,value0,value1,value2,value3]

private theorem ten_thirteen_fifteen_seven_source
    (s : List Nat) (no : NoOverflow [10,13,15,7] s 0 0) :
    s=[5,6,17,13] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 13 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=6 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 15 A2 0 1 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=17 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have value3 :=
    (nongrowing_inverse_unique 7 A3 1 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3).1
  change A3=13 at value3
  cases tail4
  rw [list0,list1,list2,list3,value0,value1,value2,value3]

private theorem ten_four_fifteen_seven_nine_source
    (s : List Nat) (no : NoOverflow [10,4,15,7,9] s 0 0) :
    s=[5,2,7,13,14] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 4 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=2 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 15 A2 0 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=7 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 7 A3 0 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=13 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have value4 := cOneRightCore[low_one_high_one_nine]
    A4 z4 bound4 bit4 reverse4 image4
  cases tail5
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]

private theorem five_two_seven_thirteen_fourteen_source
    (s : List Nat) (no : NoOverflow [5,2,7,13,14] s 0 0) :
    s=[2,11,3,6,17] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 5 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=2 at value0
  change z0=1 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 2 A1 0 1 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=11 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=1 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 7 A2 1 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=3 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 1=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 13 A3 0 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=6 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=0 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have value4 :=
    (nongrowing_inverse_unique 14 A4 0 1 z4
      (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 image4).1
  change A4=17 at value4
  cases tail5
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]

private theorem two_eleven_three_six_seventeen_source
    (s : List Nat) (no : NoOverflow [2,11,3,6,17] s 0 0) :
    s=[1,5,11,12,18] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=1 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 11 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=5 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 3 A2 0 1 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=11 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 6 A3 1 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=12 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 1=1 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have value4 :=
    (nongrowing_inverse_unique 17 A4 1 1 z4
      (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 image4).1
  change A4=18 at value4
  cases tail5
  rw [list0,list1,list2,list3,list4,value0,value1,value2,value3,value4]


private theorem one_five_eleven_twelve_cap
    (V : Nat) (s : List Nat)
    (tail : OverflowTail [5,11,12,V] s 10 1 1) : V≤15 := by
  obtain ⟨A,z,_s1,_list1,hA,hz,outer,second,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨B,u,_s2,_list2,hB,hu,reverseA,third,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨C,v,_s3,_list3,hC,hv,reverseB,fourth,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨D,w,_s4,_list4,_hD,hw,reverseC,fifth,_tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail3
  have first := growing_source_balance 1 4 1 A z u
    (by decide) (by decide) (by decide) hA hz hu outer second reverseA
  rw [first.1] at reverseA
  rw [first.2,first.1] at third
  have middleBalance := growing_source_balance 4 7 z B u v
    (by decide) (by decide) hz hB hu hv reverseA third reverseB
  rw [middleBalance.1] at reverseB
  rw [first.2,middleBalance.2,middleBalance.1] at fourth
  have last := growing_source_balance 7 5 u C v w
    (by decide) (by decide) hu hC hv hw reverseB fourth reverseC
  rw [last.1] at reverseC
  rw [first.2,middleBalance.2,last.2,last.1] at fifth
  exact (growing_output_bounds 5 v V D w hv hw reverseC fifth).2

private theorem ten_four_fifteen_growing_impossible
    (T : Nat) (s : List Nat)
    (tail : OverflowTail [4,15,T] s 9 0 1) : False := by
  obtain ⟨A,z,_s1,_list1,hA,hz,outer,second,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨B,u,_s2,_list2,_hB,hu,reverseA,third,_tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  have zOne : z=1 := by
    simp only [SevenColumn.carry] at outer
    omega
  have aFourteen : A=14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseA second
    omega
  rw [aFourteen] at third
  change 15=SevenColumn.lowDigit B 1+SevenColumn.lowDigit 14 u at third
  have digit : (B+1)%10<10 := Nat.mod_lt _ (by decide)
  simp only [SevenColumn.lowDigit] at third
  omega

private theorem ten_four_fifteen_seven_mode
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (word : wordPrefix (nextColumns q K) 4=[10,4,15,7]) :
    DecimalDigits.carry q K=0 := by
  by_cases zero : DecimalDigits.carry q K=0
  · exact zero
  · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (by omega)
    have one : DecimalDigits.carry q K=1 := by omega
    have tail := (cOneBandCore[ten_head_growing_four_frame]
      4 15 7 q K ad room one word).2
    exact False.elim (ten_four_fifteen_growing_impossible 7 _ tail)

private theorem actual_one_five_eleven_twelve_eighteen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,5,11,12,18]) : False := by
  have currentRoom : 6≤W :=
    cOneCapCore[five_ends_wide] (columnSum d W) W 1 5 11 12 18
      (canonical_admissible _ _ _ can) room (by decide) word
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at first
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sourceWidth : K+1=W := by simpa [nextWidth,mode] using width
  have image := (cOneCapCore[image_five] (columnSum e K) K W d room columns).trans word
  have tail := (cOneCapCore[head_one_five_tail] (columnSum e K) K 5 11 12 18
    (canonical_admissible _ _ _ ce) (by omega) mode image).2
  have bound := one_five_eleven_twelve_cap 18 _ tail
  omega

theorem actual_ten_four_fifteen_seven_nine_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,15,7,9]) : False := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[10,4,15,7] at four
  obtain ⟨e,K,ce,sameK,_widthE,columnsE,modeE,_noFourE⟩ :=
    actual_nongrowing_four_relation t W 10 4 15 7 d room can four
      ten_four_fifteen_seven_mode
  have imageE := (cOneCapCore[image_five] (columnSum e K) K W d room columnsE).trans word
  have noE := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix (columnSum e K) K 5 [10,4,15,7,9]
    (canonical_admissible _ _ _ ce) (by omega) modeE imageE
  have sourceE := ten_four_fifteen_seven_nine_source _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,7,13] at fourE
  obtain ⟨f,J,cf,sameJ,_widthF,columnsF,modeF,_noFourF⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 2 7 13 e (by omega) ce fourE
      (cOneTerminalCore[five_two_forward_nongrowing] 7 13)
  have imageF := (cOneCapCore[image_five] (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix (columnSum f J) J 5 [5,2,7,13,14]
    (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  have sourceF := five_two_seven_thirteen_fourteen_source _ noF
  have fourF := congrArg (fun xs : List Nat => xs.take 4) sourceF
  change wordPrefix (columnSum f J) 4=[2,11,3,6] at fourF
  obtain ⟨g,N,cg,sameN,_widthG,columnsG,modeG,_noFourG⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      ((t-1)-1) J 3 6 f (by omega) cf fourF
  have imageG := (cOneCapCore[image_five] (columnSum g N) N J f (by omega) columnsG).trans sourceF
  have noG := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix (columnSum g N) N 5 [2,11,3,6,17]
    (canonical_admissible _ _ _ cg) (by omega) modeG imageG
  have sourceG := two_eleven_three_six_seventeen_source _ noG
  exact actual_one_five_eleven_twelve_eighteen_impossible
    (((t-1)-1)-1) N g (by omega) cg sourceG

private theorem actual_ten_thirteen_six_plus_seven_impossible
    (t W b : Nat) (d : Nat → Nat) (room : 5≤W) (hb : b<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[10,13,6+9*b,7]) : False := by
  obtain ⟨e,K,ce,sameK,_width,_columns,_mode,no⟩ :=
    actual_nongrowing_four_relation t W 10 13 (6+9*b) 7 d room can word
      (cOneBandCore[ten_thirteen_forward_nongrowing] (6+9*b) 7)
  by_cases zero : b=0
  · rw [zero] at no
    change NoOverflow [10,13,6,7] (wordPrefix (columnSum e K) 4) 0 0 at no
    have source := ten_thirteen_six_seven_source _ no
    exact Actual196BandP1EscapeRestriction.actual_five_six_thirteen_small_impossible
      (t-1) K 3 e (by omega) (by decide) ce source
  · have one : b=1 := by omega
    rw [one] at no
    change NoOverflow [10,13,15,7] (wordPrefix (columnSum e K) 4) 0 0 at no
    have source := ten_thirteen_fifteen_seven_source _ no
    have impossible := (Actual196BandP1EscapeRestriction.actual_five_six_seventeen_history
      (t-1) K 13 e (by omega) ce source).1
    omega


private theorem ten_four_seven_fifteen_three_source
    (v : Nat) (hv : v<2) (s : List Nat) (no : NoOverflow [10,4,7,15,3,3+9*v] s 0 0) :
    s=[5,2,3,17,11,1+4*v] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 4 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=2 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 7 A2 0 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=3 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 15 A3 0 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=17 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  obtain ⟨value4,upper4,lower4⟩ :=
    nongrowing_inverse_unique 3 A4 1 1 z4
      (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 image4
  change A4=11 at value4
  change z4=0 at upper4
  change SevenColumn.carry A4 1=1 at lower4
  rw [lower4,upper4] at tail5
  obtain ⟨A5,z5,s6,list5,bound5,bit5,reverse5,image5,tail6⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail5
  have value5 :=
    (nongrowing_inverse_unique (3+9*v) A5 1 0 z5
      (by omega) (by omega) (by omega) bound5 (by decide) bit5 reverse5 image5).1
  have sixth : A5=1+4*v := by omega
  cases tail6
  rw [list0,list1,list2,list3,list4,list5,value0,value1,value2,value3,value4,sixth]

private theorem five_two_three_seventeen_eleven_source
    (v : Nat) (hv : v<2) (s : List Nat) (no : NoOverflow [5,2,3,17,11,1+4*v] s 0 0) :
    s=[2,11,1,8,15,10+2*v] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 5 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=2 at value0
  change z0=1 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 2 A1 0 1 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=11 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=1 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 3 A2 1 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=1 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 1=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 17 A3 0 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=8 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=0 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  obtain ⟨value4,upper4,lower4⟩ :=
    nongrowing_inverse_unique 11 A4 0 1 z4
      (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 image4
  change A4=15 at value4
  change z4=1 at upper4
  change SevenColumn.carry A4 0=1 at lower4
  rw [lower4,upper4] at tail5
  obtain ⟨A5,z5,s6,list5,bound5,bit5,reverse5,image5,tail6⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail5
  have value5 :=
    (nongrowing_inverse_unique (1+4*v) A5 1 1 z5
      (by omega) (by omega) (by omega) bound5 (by decide) bit5 reverse5 image5).1
  have sixth : A5=10+2*v := by omega
  cases tail6
  rw [list0,list1,list2,list3,list4,list5,value0,value1,value2,value3,value4,sixth]

private theorem two_eleven_one_eight_fifteen_source
    (v : Nat) (hv : v<2) (s : List Nat) (no : NoOverflow [2,11,1,8,15,10+2*v] s 0 0) :
    s=[1,5,10,13,17,4+v] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=1 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 11 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=5 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 1 A2 0 1 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=10 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 8 A3 1 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=13 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 1=1 at lower3
  rw [lower3,upper3] at tail4
  obtain ⟨A4,z4,s5,list4,bound4,bit4,reverse4,image4,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  obtain ⟨value4,upper4,lower4⟩ :=
    nongrowing_inverse_unique 15 A4 1 1 z4
      (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 image4
  change A4=17 at value4
  change z4=0 at upper4
  change SevenColumn.carry A4 1=1 at lower4
  rw [lower4,upper4] at tail5
  obtain ⟨A5,z5,s6,list5,bound5,bit5,reverse5,image5,tail6⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail5
  have value5 :=
    (nongrowing_inverse_unique (10+2*v) A5 1 0 z5
      (by omega) (by omega) (by omega) bound5 (by decide) bit5 reverse5 image5).1
  have sixth : A5=4+v := by omega
  cases tail6
  rw [list0,list1,list2,list3,list4,list5,value0,value1,value2,value3,value4,sixth]


private theorem seventeen_saturation
    (D c u v : Nat) (hD : D<19) (hc : c<2) (hu : u<2) (hv : v<2)
    (reverse : SevenColumn.carry D v=u)
    (image : 17=SevenColumn.lowDigit D c+SevenColumn.lowDigit (7+9*c) u) :
    c=0 ∧ u=1 ∧ D=9 ∧ v=1 := by
  have digit : (D+c)%10<10 := Nat.mod_lt _ (by decide)
  have cCases : c=0 ∨ c=1 := by omega
  have uCases : u=0 ∨ u=1 := by omega
  rcases cCases with rfl | rfl
  · rcases uCases with rfl | rfl
    · simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.mul_zero,Nat.reduceAdd,
        Nat.reduceMod] at image digit
      omega
    · simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.mul_zero,Nat.reduceAdd,
        Nat.reduceMod] at image
      have dNine : D=9 := by omega
      rw [dNine] at reverse
      have vOne : v=1 := by
        simp only [SevenColumn.carry] at reverse
        omega
      exact ⟨rfl,rfl,dNine,vOne⟩
  · rcases uCases with rfl | rfl
    · simp only [SevenColumn.lowDigit,Nat.mul_one,Nat.add_zero,Nat.reduceAdd,
        Nat.reduceMod] at image digit
      omega
    · simp only [SevenColumn.lowDigit,Nat.mul_one,Nat.reduceAdd,
        Nat.reduceMod] at image digit
      omega

private theorem saturated_sixth
    (E v n : Nat) (hE : E<19) (hv : v<2) (hn : n<2)
    (reverse : SevenColumn.carry E n=1)
    (image : 4+v=SevenColumn.lowDigit E 0) :
    E=14+v ∧ SevenColumn.carry E 0=1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at *
  omega

private theorem growing_six_profile
    (q : Nat → Nat) (K v : Nat) (ad : Admissible K q) (room : 6≤K)
    (hv : v<2) (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[1,5,10,13,17,4+v]) :
    ∃ a b n, a<2 ∧ b<2 ∧ n<2 ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,7,9,14+v] ∧
      wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,0,0,1] ∧
      wordPrefix (fun i => DecimalDigits.carry q (K-i)) 6=[1,a,b,0,1,1] ∧
      n=DecimalDigits.carry q (K-6) := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (nextColumns q K) 4=[1,5,10,13] at four
  have head := (Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    1 5 10 13 (by decide) (by decide) q K ad (by omega) mode four).1
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head] <;> decide
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let u := DecimalDigits.carry q (K-4)
  let w := DecimalDigits.carry q (K-5)
  let n := DecimalDigits.carry q (K-6)
  have ha : a<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
    dsimp [a]
    omega
  have hb : b<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-2) (by omega)
    dsimp [b]
    omega
  have hc : c<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
    dsimp [c]
    omega
  have hu : u<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
    dsimp [u]
    omega
  have hw : w<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
    dsimp [w]
    omega
  have hn : n<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
    dsimp [n]
    omega
  have image1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  change nextColumns q K 1=5 at image1
  have balance1 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 1 1 4 1 ad (by decide) (by omega) mode
    (by decide) (by decide) (by decide) head low1
    ((congrArg (DecimalDigits.carry q) (show K-1+1=K by omega)).trans mode) image1
  have entry1 : q 1=4+9*a := balance1.1
  have low2 : DecimalDigits.carry q 2=a := balance1.2
  have image2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  change nextColumns q K 2=10 at image2
  have balance2 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 2 4 6 a ad (by decide) (by omega) mode
    (by decide) (by decide) ha entry1 low2
    (congrArg (DecimalDigits.carry q) (show K-2+1=K-1 by omega)) image2
  have entry2 : q 2=6+9*b := balance2.1
  have low3 : DecimalDigits.carry q 3=b := balance2.2
  have image3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change nextColumns q K 3=13 at image3
  have balance3 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 3 6 7 b ad (by decide) (by omega) mode
    (by decide) (by decide) hb entry2 low3
    (congrArg (DecimalDigits.carry q) (show K-3+1=K-2 by omega)) image3
  have entry3 : q 3=7+9*c := balance3.1
  have low4 : DecimalDigits.carry q 4=c := balance3.2
  have delayed4 := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  have emit4 := folded_emission_overflow q K 4 (by omega) mode
  have image4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change nextColumns q K 4=17 at image4
  rw [show K-1-3=K-4 by omega] at delayed4
  change extended q K (K-4)=(q 3+DecimalDigits.carry q (K-4))%10 at delayed4
  rw [image4,delayed4,entry3,low4] at emit4
  have reverse4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega] at reverse4
  change u=(q 4+w)/10 at reverse4
  have bound4 := ad.2.2.1 4 (by omega)
  have saturated := seventeen_saturation (q 4) c u w (by omega) hc hu hw
    reverse4.symm emit4
  have cZero := saturated.1
  have uOne := saturated.2.1
  have fifth := saturated.2.2.1
  have wOne := saturated.2.2.2
  have fourth : q 3=7 := by
    simpa only [cZero,Nat.mul_zero,Nat.add_zero] using entry3
  have low4Zero : DecimalDigits.carry q 4=0 := low4.trans cZero
  have low5 : DecimalDigits.carry q 5=0 := by
    change (q 4+DecimalDigits.carry q 4)/10=0
    rw [fifth,low4Zero] <;> decide
  have delayed5 := folded_delay_update q K 4 (by omega) ad.2.2.2.1
  have emit5 := folded_emission_overflow q K 5 (by omega) mode
  have image5 := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change nextColumns q K 5=4+v at image5
  rw [show K-1-4=K-5 by omega] at delayed5
  change extended q K (K-5)=(q 4+w)%10 at delayed5
  rw [image5,delayed5,fifth,wOne,low5] at emit5
  change 4+v=SevenColumn.lowDigit (q 5) 0 at emit5
  have reverse5 := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).2
  rw [show K-1-5=K-6 by omega] at reverse5
  change w=(q 5+n)/10 at reverse5
  rw [wOne] at reverse5
  have bound5 := ad.2.2.1 5 (by omega)
  have sixth := saturated_sixth (q 5) v n (by omega) hv hn reverse5.symm emit5
  have low6 : DecimalDigits.carry q 6=1 := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=1
    rw [low5]
    exact sixth.2
  refine ⟨a,b,n,ha,hb,hn,?_,?_,?_,rfl⟩
  · change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [head,entry1,entry2,fourth,fifth,sixth.1]
  · change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,
      DecimalDigits.carry q 5,DecimalDigits.carry q 6]=_
    rw [low1,low2,low3,low4Zero,low5,low6]
  · change [DecimalDigits.carry q K,a,b,c,u,w]=_
    rw [mode,cZero,uOne,wOne]


def NongrowingSixStep
    (t W : Nat) (d e : Nat → Nat) (K : Nat)
    (current source : List Nat) : Prop :=
  Canonical (orbit 196 (t-1)) e K ∧ K=W ∧
    nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum d W) 6=current ∧
    wordPrefix (columnSum e K) 6=source ∧
    NoOverflow current (wordPrefix (columnSum e K) 6) 0 0

def SaturatedEarlierHistory (t W v : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ 6≤W ∧ v<2 ∧
    wordPrefix (columnSum d W) 6=[1,5,10,13,17,4+v] ∧
    0<t ∧ ∃ h M n, 6≤M ∧ M+1=W ∧ n<2 ∧
      Canonical (orbit 196 (t-1)) h M ∧
      nextWidth (columnSum h M) M=W ∧
      (∀ i, i<W → nextColumns (columnSum h M) M i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum h M) M=1 ∧
      wordPrefix (columnSum h M) 6=[10,4,6,7,9,14+v] ∧
      wordPrefix (DecimalDigits.carry (columnSum h M)) 7=[0,1,0,0,0,0,1] ∧
      wordPrefix (fun i => DecimalDigits.carry (columnSum h M) (M-i)) 6=
        [1,0,0,0,1,1] ∧
      n=DecimalDigits.carry (columnSum h M) (M-6)

theorem actual_one_five_ten_thirteen_seventeen_earlier
    (t W v : Nat) (d : Nat → Nat) (room : 6≤W) (hv : v<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,13,17,4+v]) :
    SaturatedEarlierHistory t W v d := by
  have currentRoom : 7≤W := by
    by_cases six : W=6
    · have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
      have last := congrArg (fun xs : List Nat => xs.getD 5 0) word
      change columnSum d W 0=1 at first
      change columnSum d W 5=4+v at last
      have reflection := (canonical_admissible _ _ _ can).2.2.2.1 0 (by omega)
      rw [six] at reflection
      change columnSum d 6 0=columnSum d 6 5 at reflection
      rw [six] at first last
      omega
    · omega
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at first
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨h,M,ch,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sameWidth : M+1=W := by simpa [nextWidth,mode] using width
  have image := (image_six (columnSum h M) M W d room columns).trans word
  obtain ⟨a,b,n,ha,hb,hn,source,low,high,inner⟩ :=
    growing_six_profile (columnSum h M) M v
      (canonical_admissible _ _ _ ch) (by omega) hv mode image
  have aZero : a=0 := by
    by_cases zero : a=0
    · exact zero
    · have one : a=1 := by omega
      have four := congrArg (fun xs : List Nat => xs.take 4) source
      change wordPrefix (columnSum h M) 4=[10,4+9*a,6+9*b,7] at four
      rw [one] at four
      change wordPrefix (columnSum h M) 4=[10,13,6+9*b,7] at four
      exact False.elim (actual_ten_thirteen_six_plus_seven_impossible
        (t-1) M b h (by omega) hb ch four)
  have bZero : b=0 := by
    by_cases zero : b=0
    · exact zero
    · have one : b=1 := by omega
      have five := congrArg (fun xs : List Nat => xs.take 5) source
      change wordPrefix (columnSum h M) 5=[10,4+9*a,6+9*b,7,9] at five
      rw [aZero,one] at five
      change wordPrefix (columnSum h M) 5=[10,4,15,7,9] at five
      exact False.elim (actual_ten_four_fifteen_seven_nine_impossible
        (t-1) M h (by omega) ch five)
  refine ⟨can,room,hv,word,positive,h,M,n,by omega,sameWidth,hn,
    ch,width,columns,mode,?_,?_,?_,inner⟩
  · simpa only [aZero,bZero,Nat.mul_zero,Nat.add_zero] using source
  · simpa only [aZero,bZero] using low
  · simpa only [aZero,bZero] using high

def COneThreeEarlierHistory (t W v : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ 6≤W ∧ v<2 ∧
    wordPrefix (columnSum d W) 6=[10,4,7,15,3,3+9*v] ∧
    4≤t ∧ ∃ e K f J g N,
      NongrowingSixStep t W d e K
        [10,4,7,15,3,3+9*v] [5,2,3,17,11,1+4*v] ∧
      NongrowingSixStep (t-1) K e f J
        [5,2,3,17,11,1+4*v] [2,11,1,8,15,10+2*v] ∧
      NongrowingSixStep ((t-1)-1) J f g N
        [2,11,1,8,15,10+2*v] [1,5,10,13,17,4+v] ∧
      SaturatedEarlierHistory (((t-1)-1)-1) N v g

theorem actual_ten_four_seven_fifteen_three_earlier
    (t W v : Nat) (d : Nat → Nat) (room : 6≤W) (hv : v<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,7,15,3,3+9*v]) :
    COneThreeEarlierHistory t W v d := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[10,4,7,15] at four
  obtain ⟨e,K,ce,sameK,widthE,columnsE,modeE,_noFourE⟩ :=
    actual_nongrowing_four_relation t W 10 4 7 15 d (by omega) can four
      cOneSelectedCore[ten_four_seven_fifteen_mode]
  have imageE := (image_six (columnSum e K) K W d room columnsE).trans word
  have noE := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix (columnSum e K) K 6 [10,4,7,15,3,3+9*v]
    (canonical_admissible _ _ _ ce) (by omega) modeE imageE
  have sourceE := ten_four_seven_fifteen_three_source v hv _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,3,17] at fourE
  obtain ⟨f,J,cf,sameJ,widthF,columnsF,modeF,_noFourF⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 2 3 17 e (by omega) ce fourE
      (cOneTerminalCore[five_two_forward_nongrowing] 3 17)
  have imageF := (image_six (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix (columnSum f J) J 6 [5,2,3,17,11,1+4*v]
    (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  have sourceF := five_two_three_seventeen_eleven_source v hv _ noF
  have fourF := congrArg (fun xs : List Nat => xs.take 4) sourceF
  change wordPrefix (columnSum f J) 4=[2,11,1,8] at fourF
  obtain ⟨g,N,cg,sameN,widthG,columnsG,modeG,_noFourG⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      ((t-1)-1) J 1 8 f (by omega) cf fourF
  have imageG := (image_six (columnSum g N) N J f (by omega) columnsG).trans sourceF
  have noG := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix (columnSum g N) N 6 [2,11,1,8,15,10+2*v]
    (canonical_admissible _ _ _ cg) (by omega) modeG imageG
  have sourceG := two_eleven_one_eight_fifteen_source v hv _ noG
  have earlier := actual_one_five_ten_thirteen_seventeen_earlier
    (((t-1)-1)-1) N v g (by omega) hv cg sourceG
  have positive : 0<(((t-1)-1)-1) := earlier.2.2.2.2.1
  refine ⟨can,room,hv,word,by omega,e,K,f,J,g,N,?_,?_,?_,earlier⟩
  · exact ⟨ce,sameK,widthE,columnsE,modeE,word,sourceE,noE⟩
  · exact ⟨cf,sameJ,widthF,columnsF,modeF,sourceE,sourceF,noF⟩
  · exact ⟨cg,sameN,widthG,columnsG,modeG,sourceF,sourceG,noG⟩

/-- The entire original parent and SAME selected e/K, with a conditional four-step history. -/
def COneRefinedGrowingHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  RestrictedGrowingHistory t W d ∧
    ∃ e K c u v n,
      10≤K ∧ K+1=W ∧ c<2 ∧ u<2 ∧ v<2 ∧ n<2 ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 6=[10,4,7,6+9*c,3+9*u,3+9*v] ∧
      wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,1,0,0,c,u,v] ∧
      wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 6=
        [1,0,0,c,u,v] ∧
      n=DecimalDigits.carry (columnSum e K) (K-6) ∧
      (c=0 ∨ u=0) ∧
      (c=1 → COneThreeEarlierHistory (t-1) K v e)

theorem refine_supplied_c_one_growing_history
    (t W : Nat) (d : Nat → Nat) (history : RestrictedGrowingHistory t W d) :
    COneRefinedGrowingHistory t W d := by
  have originalHistory := history
  obtain ⟨_parent,e,K,c,u,v,n,roomK,sameWidth,hc,hu,hv,hn,
    ce,width,columns,mode,source,low,high,inner,selection⟩ := history
  have branch : c=1 → COneThreeEarlierHistory (t-1) K v e := by
    intro cOne
    have uZero : u=0 := by omega
    have fixed : wordPrefix (columnSum e K) 6=[10,4,7,15,3,3+9*v] := by
      simpa only [cOne,uZero,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd]
        using source
    exact actual_ten_four_seven_fifteen_three_earlier
      (t-1) K v e (by omega) hv ce fixed
  exact ⟨originalHistory,e,K,c,u,v,n,roomK,sameWidth,hc,hu,hv,hn,
    ce,width,columns,mode,source,low,high,inner,selection,branch⟩

theorem c_one_refined_growing_history_forget
    (t W : Nat) (d : Nat → Nat) (history : COneRefinedGrowingHistory t W d) :
    RestrictedGrowingHistory t W d := by
  exact history.1

#print axioms actual_ten_four_fifteen_seven_nine_impossible
#print axioms actual_one_five_ten_thirteen_seventeen_earlier
#print axioms actual_ten_four_seven_fifteen_three_earlier
#print axioms refine_supplied_c_one_growing_history
#print axioms c_one_refined_growing_history_forget
end P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory
