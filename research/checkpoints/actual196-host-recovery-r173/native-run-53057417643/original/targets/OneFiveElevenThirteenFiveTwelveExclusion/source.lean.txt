import P196.Actual196NongrowthAdjacency.TenFourSevenSixteenNeutralSourceExclusion

/-! SOURCE_ONLY_UNCOMPILED.
Saturated fifth and sixth outputs on the SAME original growing predecessor
of [1,5,11,13,5,12]. The complete actual map and physical ports are retained
before applying the separate older-source family exclusion. -/
namespace P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveTwelveExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.TenFourSevenSixteenNeutralSourceExclusion
set_option autoImplicit false
set_option Elab.async false

private theorem fifth_five_scalar
    (F c u v : Nat) (hF : F≤18) (hc : c<2) (hu : u<2) (hv : v<2)
    (reverse : u=(F+v)/10)
    (emission : 5=(F+c)%10+(6+9*c+u)%10) :
    c=1 ∧ u=0 ∧ F=9 ∧ v=0 := by
  rcases (show c=0 ∨ c=1 by omega) with cZero | cOne
  · omega
  · rcases (show u=0 ∨ u=1 by omega) with uZero | uOne
    · have fNine : F=9 := by omega
      exact ⟨cOne,uZero,fNine,by omega⟩
    · omega

private theorem sixth_twelve_scalar
    (G w : Nat) (_hG : G≤18) (_hw : w<2)
    (reverse : 0=(G+w)/10)
    (emission : 12=(G+1)%10+9) : G=2 := by
  omega

def SaturatedGrowingProfile (q : Nat → Nat) (K : Nat) : Prop :=
  ∃ a b w, a<2 ∧ b<2 ∧ w<2 ∧ wordPrefix q 6=[10,4+9*a,7+9*b,15,9,2] ∧
    DecimalDigits.carry q 1=1 ∧ DecimalDigits.carry q 2=a ∧
    DecimalDigits.carry q 3=b ∧ DecimalDigits.carry q 4=1 ∧
    DecimalDigits.carry q 5=1 ∧ DecimalDigits.carry q 6=0 ∧
    DecimalDigits.carry q (K-1)=a ∧ DecimalDigits.carry q (K-2)=b ∧
    DecimalDigits.carry q (K-3)=1 ∧ DecimalDigits.carry q (K-4)=0 ∧
    DecimalDigits.carry q (K-5)=0 ∧ DecimalDigits.carry q (K-6)=w

def SaturatedActualHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧
    wordPrefix (columnSum d W) 6=[1,5,11,13,5,12] ∧ 0<t ∧ 7≤W ∧
    ∃ e K, PreviousColumnRow t W d e K 1 ∧ K+1=W ∧ 6≤K ∧
      SaturatedGrowingProfile (columnSum e K) K

theorem supplied_one_five_eleven_thirteen_five_twelve_growing_profile
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[1,5,11,13,5,12]) :
    SaturatedGrowingProfile q K := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (nextColumns q K) 4=[1,5,11,13] at four
  have frame := Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    1 5 11 13 (by decide) (by decide) q K ad (by omega) mode four
  have head : q 0=10 := frame.1
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head] <;> decide
  have image1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have image2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have image3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have image4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have image5 := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change nextColumns q K 1=5 at image1
  change nextColumns q K 2=11 at image2
  change nextColumns q K 3=13 at image3
  change nextColumns q K 4=5 at image4
  change nextColumns q K 5=12 at image5
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let u := DecimalDigits.carry q (K-4)
  let v := DecimalDigits.carry q (K-5)
  let w := DecimalDigits.carry q (K-6)
  have bit : ∀ i, i≤K → DecimalDigits.carry q i<2 := by
    intro i hi
    have := DecimalDigits.carry_bounded q K ad.2.2.1 i hi
    omega
  have aBit : a<2 := bit _ (by omega)
  have bBit : b<2 := bit _ (by omega)
  have cBit : c<2 := bit _ (by omega)
  have uBit : u<2 := bit _ (by omega)
  have vBit : v<2 := bit _ (by omega)
  have wBit : w<2 := bit _ (by omega)
  have first := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 1 1 4 1 ad (by decide) (by omega) mode (by decide) (by decide) (by decide)
    head low1 (by simpa only [show K-1+1=K by omega] using mode) image1
  change q 1=4+9*a ∧ DecimalDigits.carry q 2=a at first
  have second := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 2 4 7 a ad (by decide) (by omega) mode (by decide) (by decide) aBit
    first.1 first.2 (by rw [show K-2+1=K-1 by omega]) image2
  change q 2=7+9*b ∧ DecimalDigits.carry q 3=b at second
  have third := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 3 7 6 b ad (by decide) (by omega) mode (by decide) (by decide) bBit
    second.1 second.2 (by rw [show K-3+1=K-2 by omega]) image3
  change q 3=6+9*c ∧ DecimalDigits.carry q 4=c at third
  have reverse4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega] at reverse4
  change u=(q 4+v)/10 at reverse4
  have delay3 := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  rw [show K-1-3=K-4 by omega,third.1] at delay3
  have emit4 := folded_emission_overflow q K 4 (by omega) mode
  rw [image4,third.2,delay3] at emit4
  change 5=(q 4+c)%10+(6+9*c+u)%10 at emit4
  obtain ⟨cOne,uZero,fifth,vZero⟩ :=
    fifth_five_scalar (q 4) c u v (ad.2.2.1 4 (by omega))
      cBit uBit vBit reverse4 emit4
  have fourth : q 3=15 := by
    calc
      q 3=6+9*c := third.1
      _=15 := by rw [cOne] <;> decide
  have low4 : DecimalDigits.carry q 4=1 := third.2.trans cOne
  have low5 : DecimalDigits.carry q 5=1 := by
    change (q 4+DecimalDigits.carry q 4)/10=1
    rw [fifth,low4] <;> decide
  have reverse5 := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).2
  rw [show K-1-5=K-6 by omega] at reverse5
  change v=(q 5+w)/10 at reverse5
  have reverseZero : 0=(q 5+w)/10 := vZero.symm.trans reverse5
  have delay4 := folded_delay_update q K 4 (by omega) ad.2.2.2.1
  rw [show K-1-4=K-5 by omega,fifth] at delay4
  have emit5 := folded_emission_overflow q K 5 (by omega) mode
  rw [image5,low5,delay4] at emit5
  change 12=(q 5+1)%10+(9+v)%10 at emit5
  rw [vZero] at emit5
  change 12=(q 5+1)%10+9 at emit5
  have sixth := sixth_twelve_scalar (q 5) w (ad.2.2.1 5 (by omega))
    wBit reverseZero emit5
  have low6 : DecimalDigits.carry q 6=0 := by
    change (q 5+DecimalDigits.carry q 5)/10=0
    rw [sixth,low5] <;> decide
  refine ⟨a,b,w,aBit,bBit,wBit,?_,low1,first.2,second.2,low4,low5,low6,
    rfl,rfl,cOne,uZero,vZero,rfl⟩
  change [q 0,q 1,q 2,q 3,q 4,q 5]=_
  rw [head,first.1,second.1,fourth,fifth,sixth]

theorem actual_one_five_eleven_thirteen_five_twelve_history
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,11,13,5,12]) :
    SaturatedActualHistory t W d := by
  have head := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have sixth := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change columnSum d W 0=1 at head
  change columnSum d W 5=12 at sixth
  have ad := canonical_admissible _ _ _ can
  have notSix : W≠6 := by
    intro six
    have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show W-1-0=5 by omega,head,sixth] at symmetric
    omega
  have wide : 7≤W := by omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can head
  have join : K+1=W := by simpa [nextWidth,mode] using width
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[1,5,11,13,5,12] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
    exact word
  have profile := supplied_one_five_eleven_thirteen_five_twelve_growing_profile
    (columnSum e K) K (canonical_admissible _ _ _ ce) (by omega) mode image
  exact ⟨can,word,positive,wide,e,K,⟨ce,width,columns,mode⟩,join,by omega,profile⟩

theorem actual_one_five_eleven_thirteen_five_twelve_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,11,13,5,12]) : False := by
  obtain ⟨_can,_word,_positive,_wide,e,K,step,_join,sourceRoom,profile⟩ :=
    actual_one_five_eleven_thirteen_five_twelve_history t W d room can word
  obtain ⟨a,b,_w,ha,hb,_hw,source,_ports⟩ := profile
  exact actual_ten_four_or_thirteen_seven_or_sixteen_neutral_source_impossible
    (t-1) K a b e sourceRoom ha hb step.1 source

#print axioms supplied_one_five_eleven_thirteen_five_twelve_growing_profile
#print axioms actual_one_five_eleven_thirteen_five_twelve_history
#print axioms actual_one_five_eleven_thirteen_five_twelve_impossible
end P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveTwelveExclusion
