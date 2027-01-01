import P196.Actual196NongrowthAdjacency.TenFourSixteenSelectedTailExclusion
import P196.Actual196NongrowthAdjacency.TenFourSevenSixteenNeutralSourceExclusion
import P196.Actual196FourteenSourceNineReturnSlice03

/-! SOURCE_ONLY_UNCOMPILED.
The remaining actual [1,5,11,13,9,6] row retains its SAME original growing
predecessor. Its second-thirteen and third-sixteen alternatives are removed
using exact actual exclusions, while all remaining c/u/v/inner ports stay.
No inverse or forward evaluator is used. -/
namespace P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196TwoFourteenOuterOneZero
open P196.Actual196NongrowthAdjacency.TenFourSixteenSelectedTailExclusion
open P196.Actual196NongrowthAdjacency.TenFourSevenSixteenNeutralSourceExclusion
set_option autoImplicit false
set_option Elab.async false

private theorem high_second_six_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (no : NoOverflow [10,13,7+9*b,6] s 0 0) :
    s=[5,6,13+5*b,12-10*b] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ := nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 13 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=6 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨raw2,port2,lower2⟩ :=
    nongrowing_inverse_unique (7+9*b) A2 0 1 z2
      (by omega) (by omega) (by omega) bound2 (by decide) bit2 reverse2 image2
  have value2 : A2=13+5*b := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> omega
  have upper2 : z2=1-b := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> omega
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ := nongrowing_uncons tail3
  have raw3 := (nongrowing_inverse_unique 6 A3 1 (1-b) z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3).1
  have value3 : A3=12-10*b := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> omega
  cases tail4
  rw [list0,list1,list2,list3,value0,value1,value2,value3]

theorem actual_ten_thirteen_seven_or_sixteen_six_impossible
    (t W b : Nat) (d : Nat → Nat) (room : 5≤W) (hb : b<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[10,13,7+9*b,6]) : False := by
  obtain ⟨e,K,ce,sameWidth,_width,_columns,_mode,no⟩ :=
    actual_nongrowing_four_relation t W 10 13 (7+9*b) 6 d room can word
      (five_family_ten_large_second_nongrowing 13 (7+9*b) 6 (by decide))
  have source := high_second_six_source b hb _ no
  rcases (show b=0 ∨ b=1 by omega) with zero | one
  · rw [zero] at source
    change wordPrefix (columnSum e K) 4=[5,6,13,12] at source
    exact Actual196BandP1EscapeRestriction.actual_five_six_thirteen_small_impossible
      (t-1) K 12 e (by omega) (by decide) ce source
  · rw [one] at source
    change wordPrefix (columnSum e K) 4=[5,6,18,2] at source
    exact Actual196BandP1EscapeRestriction.actual_five_six_eighteen_small_impossible
      (t-1) K 2 e (by omega) (by decide) ce source

theorem actual_ten_thirteen_seven_or_sixteen_selected_fourth_impossible
    (t W b c : Nat) (d : Nat → Nat) (room : 5≤W) (hb : b<2) (hc : c<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[10,13,7+9*b,6+9*c]) : False := by
  rcases (show c=0 ∨ c=1 by omega) with zero | one
  · rw [zero] at word
    change wordPrefix (columnSum d W) 4=[10,13,7+9*b,6] at word
    exact actual_ten_thirteen_seven_or_sixteen_six_impossible t W b d room hb can word
  · rw [one] at word
    change wordPrefix (columnSum d W) 4=[10,13,7+9*b,15] at word
    exact actual_ten_thirteen_seven_or_sixteen_fifteen_impossible t W b d room hb can word

private theorem growing_six_prefix
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[1,5,11,13,9,6]) :
    ∃ a b c u v,
      a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧ v<2 ∧
      wordPrefix q 6=[10,4+9*a,7+9*b,6+9*c,3+9*u,3+9*v] ∧
      wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,u,v] ∧
      wordPrefix (fun i => DecimalDigits.carry q (K-i)) 6=[1,a,b,c,u,v] := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (nextColumns q K) 4=[1,5,11,13] at four
  have head := (Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    1 5 11 13 (by decide) (by decide) q K ad (by omega) mode four).1
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head] <;> decide
  let a := DecimalDigits.carry q (K-1)
  have ha : a<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
    dsimp [a]
    omega
  let b := DecimalDigits.carry q (K-2)
  have hb : b<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-2) (by omega)
    dsimp [b]
    omega
  let c := DecimalDigits.carry q (K-3)
  have hc : c<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
    dsimp [c]
    omega
  let u := DecimalDigits.carry q (K-4)
  have hu : u<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
    dsimp [u]
    omega
  let v := DecimalDigits.carry q (K-5)
  have hv : v<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
    dsimp [v]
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
  change nextColumns q K 2=11 at image2
  have balance2 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 2 4 7 a ad (by decide) (by omega) mode
    (by decide) (by decide) ha entry1 low2
    (congrArg (DecimalDigits.carry q) (show K-2+1=K-1 by omega)) image2
  have entry2 : q 2=7+9*b := balance2.1
  have low3 : DecimalDigits.carry q 3=b := balance2.2
  have image3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change nextColumns q K 3=13 at image3
  have balance3 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 3 7 6 b ad (by decide) (by omega) mode
    (by decide) (by decide) hb entry2 low3
    (congrArg (DecimalDigits.carry q) (show K-3+1=K-2 by omega)) image3
  have entry3 : q 3=6+9*c := balance3.1
  have low4 : DecimalDigits.carry q 4=c := balance3.2
  have image4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change nextColumns q K 4=9 at image4
  have balance4 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 4 6 3 c ad (by decide) (by omega) mode
    (by decide) (by decide) hc entry3 low4
    (congrArg (DecimalDigits.carry q) (show K-4+1=K-3 by omega)) image4
  have entry4 : q 4=3+9*u := balance4.1
  have low5 : DecimalDigits.carry q 5=u := balance4.2
  have image5 := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change nextColumns q K 5=6 at image5
  have balance5 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 5 3 3 u ad (by decide) (by omega) mode
    (by decide) (by decide) hu entry4 low5
    (congrArg (DecimalDigits.carry q) (show K-5+1=K-4 by omega)) image5
  have entry5 : q 5=3+9*v := balance5.1
  have low6 : DecimalDigits.carry q 6=v := balance5.2
  refine ⟨a,b,c,u,v,ha,hb,hc,hu,hv,?_,?_,?_⟩
  · change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [head,entry1,entry2,entry3,entry4,entry5]
  · change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5,
      DecimalDigits.carry q 6]=[0,1,a,b,c,u,v]
    rw [low1,low2,low3,low4,low5,low6]
  · change [DecimalDigits.carry q K,a,b,c,u,v]=[1,a,b,c,u,v]
    rw [mode]

private theorem selected_source_wide
    (q : Nat → Nat) (K c u v : Nat) (ad : Admissible K q)
    (room : 6≤K) (_hc : c<2) (_hv : v<2)
    (word : wordPrefix q 6=[10,4,7,6+9*c,3+9*u,3+9*v]) : 10≤K := by
  have head := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have sixth := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change q 0=10 at head
  change q 1=4 at second
  change q 2=7 at third
  change q 3=6+9*c at fourth
  change q 5=3+9*v at sixth
  have notSix : K≠6 := by
    intro six
    have reflection := ad.2.2.2.1 0 (by omega)
    rw [show K-1-0=5 by omega,head,sixth] at reflection
    omega
  have notSeven : K≠7 := by
    intro seven
    have reflection := ad.2.2.2.1 1 (by omega)
    rw [show K-1-1=5 by omega,second,sixth] at reflection
    omega
  have notEight : K≠8 := by
    intro eight
    have reflection := ad.2.2.2.1 2 (by omega)
    rw [show K-1-2=5 by omega,third,sixth] at reflection
    omega
  have notNine : K≠9 := by
    intro nine
    have reflection := ad.2.2.2.1 3 (by omega)
    rw [show K-1-3=5 by omega,fourth,sixth] at reflection
    omega
  omega

/-- The original growing witness, all six selected columns, and its physical ports. -/
def SelectedGrowingHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ 6≤W ∧ 11≤W ∧
    wordPrefix (columnSum d W) 6=[1,5,11,13,9,6] ∧ 0<t ∧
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
      n=DecimalDigits.carry (columnSum e K) (K-6)

theorem actual_one_five_eleven_thirteen_nine_six_growing_history
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,11,13,9,6]) :
    SelectedGrowingHistory t W d := by
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have sixth := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change columnSum d W 0=1 at first
  change columnSum d W 5=6 at sixth
  have currentRoom : 7≤W := by
    by_cases six : W=6
    · have reflection := (canonical_admissible _ _ _ can).2.2.2.1 0 (by omega)
      rw [show W-1-0=5 by omega,first,sixth] at reflection
      omega
    · omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sameWidth : K+1=W := by simpa [nextWidth,mode] using width
  have roomK : 6≤K := by omega
  have ad := canonical_admissible _ _ _ ce
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[1,5,11,13,9,6] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
    exact word
  obtain ⟨a,b,c,u,v,ha,hb,hc,hu,hv,source,low,high⟩ :=
    growing_six_prefix (columnSum e K) K ad roomK mode image
  have aZero : a=0 := by
    by_cases zero : a=0
    · exact zero
    · have one : a=1 := by omega
      have four := congrArg (fun xs : List Nat => xs.take 4) source
      change wordPrefix (columnSum e K) 4=[10,4+9*a,7+9*b,6+9*c] at four
      rw [one] at four
      change wordPrefix (columnSum e K) 4=[10,13,7+9*b,6+9*c] at four
      exact False.elim
        (actual_ten_thirteen_seven_or_sixteen_selected_fourth_impossible
          (t-1) K b c e (by omega) hb hc ce four)
  have bZero : b=0 := by
    by_cases zero : b=0
    · exact zero
    · have one : b=1 := by omega
      have chosen : wordPrefix (columnSum e K) 6=[10,4,16,6+9*c,3+9*u,3+9*v] := by
        simpa only [aZero,one,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using source
      exact False.elim (actual_ten_four_sixteen_selected_tail_impossible
        (t-1) K c u v e roomK hc hu hv ce chosen)
  rw [aZero,bZero] at source low high
  change wordPrefix (columnSum e K) 6=[10,4,7,6+9*c,3+9*u,3+9*v] at source
  change wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,1,0,0,c,u,v] at low
  change wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 6=
    [1,0,0,c,u,v] at high
  have wide := selected_source_wide (columnSum e K) K c u v ad roomK hc hv source
  have inner := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1 (K-6) (by omega)
  refine ⟨can,room,by omega,word,positive,e,K,c,u,v,
    DecimalDigits.carry (columnSum e K) (K-6),wide,sameWidth,hc,hu,hv,by omega,
    ce,width,columns,mode,source,low,high,rfl⟩

#print axioms actual_ten_thirteen_seven_or_sixteen_six_impossible
#print axioms actual_ten_thirteen_seven_or_sixteen_selected_fourth_impossible
#print axioms actual_one_five_eleven_thirteen_nine_six_growing_history
end P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory
