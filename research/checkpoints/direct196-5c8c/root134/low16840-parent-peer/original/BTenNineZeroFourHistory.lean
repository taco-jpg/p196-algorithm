import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196BandP1EscapeRestriction
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyTenNineZeroMode

/-! SOURCE_ONLY_UNCOMPILED. Low16840 continuation through the SAME actual1090 row.
The accepted1090 growing-predecessor theorem is reused unchanged.
No occurrence or exclusion of the surviving99103/991012 rows is claimed. -/
namespace Direct196Overflow.BTenNineZeroFourHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
open _root_.Actual196FourteenSourceNineReturnSlice
  (prefix_four first_three_of_four image_four actual_width_five_three growing_four_frame)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction (growing_source_balance)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
macro "accepted10904Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩
macro "accepted10904Escape[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1EscapeRestriction
  let space := `Actual196BandP1EscapeRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem growing_ten_nine_zero_initial
    (q : Nat → Nat) (R v : Nat) (ad : Admissible R q) (room : 4≤R)
    (one : carry q R=1)
    (head : wordPrefix (nextColumns q R) 4=[10,9,0,v]) :
    OverflowTail [9,0,v] (segment q 1 3) 9 0 1 ∧
    q 0=9 ∧ q 1=9 ∧ q 2=10 ∧
    carry q 1=0 ∧ carry q (R-1)=1 ∧
    carry q 2=0 ∧ carry q (R-2)=1 ∧ carry q 3=1 := by
  obtain ⟨source0,tail⟩ :=
    accepted10904Escape[ten_head_growing_four_frame] 9 0 v q R ad room one head
  have low1 : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [source0]
  have reverse0 := (folded_carry_transition q R 0 (by omega) ad.2.2.2.1).2
  have back0 : 1=(9+carry q (R-1))/10 := by
    simpa only [Nat.sub_zero,source0,one] using reverse0
  have bit1 := carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1)
  have far1 : carry q (R-1)=1 := by omega
  have y1 : nextColumns q R 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have emission1 := accepted10904Ten[growing_emission]
    q R 1 ad (by decide) (by omega) one
  rw [y1,low1,show 1-1=0 by decide,source0,far1] at emission1
  have residue1 : 9=q 1%10 := by
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using emission1
  have source1 : q 1=9 := by
    have bound := ad.2.2.1 1 (by omega)
    omega
  have low2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [source1,low1]
  have reverse1 := (folded_carry_transition q R 1 (by omega) ad.2.2.2.1).2
  rw [far1,source1,show R-1-1=R-2 by omega] at reverse1
  have bit2 := carry_bounded q R ad.2.2.1 (R-2) (Nat.sub_le R 2)
  have far2 : carry q (R-2)=1 := by omega
  have y2 : nextColumns q R 2=0 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have emission2 := accepted10904Ten[growing_emission]
    q R 2 ad (by decide) (by omega) one
  rw [y2,low2,source1,far2] at emission2
  have residue2 : 0=q 2%10 := by
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using emission2
  have reverse2 := (folded_carry_transition q R 2 (by omega) ad.2.2.2.1).2
  rw [far2,show R-1-2=R-3 by omega] at reverse2
  have bit3 := carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3)
  have source2 : q 2=10 := by
    have bound := ad.2.2.1 2 (by omega)
    omega
  have low3 : carry q 3=1 := by
    change (q 2+carry q 2)/10=1
    rw [source2,low2]
  exact ⟨tail,source0,source1,source2,low1,far1,low2,far2,low3⟩

theorem actual_ten_nine_zero_fourth_bound
    (t n v : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,9,0,v]) : v≤10 := by
  have head3 := first_three_of_four (columnSum d n) 10 9 0 v head
  have room := accepted10904Ten[actual_room_five_of_three]
    t n 10 9 0 d can head3 (by decide) (by decide)
  obtain ⟨r,R,canR,next,maps,one,width⟩ :=
    _root_.Actual196TwoFourteenOuterOneZero.actual_five_family_ten_nine_zero_growing_predecessor
      t n d room can head3
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have image := (image_four q R n d (by omega) maps).trans head
  obtain ⟨_tail,_s0,_s1,source2,_l1,_f1,_l2,_f2,low3⟩ :=
    growing_ten_nine_zero_initial q R v ad (by omega) one image
  have y3 : nextColumns q R 3=v :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have emission3 := accepted10904Ten[growing_emission]
    q R 3 ad (by decide) (by omega) one
  rw [y3,low3,source2] at emission3
  have bit := carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3)
  omega

private theorem growing_ten_nine_zero_four_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (one : carry q R=1)
    (head : wordPrefix (nextColumns q R) 4=[10,9,0,4]) :
    OverflowTail [9,0,4] (segment q 1 3) 9 0 1 ∧
    ∃ b f : Nat, b<2 ∧ f<2 ∧
      wordPrefix q 4=[9,9,10,3+9*b] ∧
      carry q 1=0 ∧ carry q (R-1)=1 ∧
      carry q 2=0 ∧ carry q (R-2)=1 ∧
      carry q 3=1 ∧ carry q (R-3)=b ∧
      carry q 4=b ∧ carry q (R-4)=f := by
  obtain ⟨tail,source0,source1,source2,low1,far1,low2,far2,low3⟩ :=
    growing_ten_nine_zero_initial q R 4 ad room one head
  let b := carry q (R-3)
  let f := carry q (R-4)
  have bbit : b<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3)
    omega
  have fbit : f<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4)
    omega
  have y3 : nextColumns q R 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have emission3 := accepted10904Ten[growing_emission]
    q R 3 ad (by decide) (by omega) one
  rw [y3,low3,source2] at emission3
  change 1+3=lowDigit (q 3) 1+lowDigit (1+9*1) b at emission3
  have reverse3 : SevenColumn.carry (q 3) f=b := by
    have h := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
    rw [show R-1-3=R-4 by omega] at h
    exact h.symm
  have previous : SevenColumn.carry (1+9*1) b=1 := by
    change (10+b)/10=1
    omega
  obtain ⟨source3,carry3⟩ := growing_source_balance 1 3 1 (q 3) b f
    (by decide) (by decide) (by decide)
    (by have h := ad.2.2.1 3 (by omega); omega) bbit fbit
    previous emission3 reverse3
  have low4 : carry q 4=b := by
    change (q 3+carry q 3)/10=b
    rw [low3]
    exact carry3
  exact ⟨tail,b,f,bbit,fbit,by rw [prefix_four,source0,source1,source2,source3],
    low1,far1,low2,far2,low3,rfl,low4,rfl⟩

def TenNineZeroFourEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[10,9,0,4] ∧ 8≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R b f : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ b<2 ∧ f<2 ∧
    OverflowTail [9,0,4] (segment (columnSum r R) 1 3) 9 0 1 ∧
    wordPrefix (columnSum r R) 4=[9,9,10,3+9*b] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=b ∧
    carry (columnSum r R) 4=b ∧ carry (columnSum r R) (R-4)=f ∧
    actualState R (columnSum r R) 1=⟨1,0,1,0,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,0,1,0,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,1,b,Int.ofNat b,true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,b,f,Int.ofNat ((3+9*b+f)%10),true⟩ ∧
    (R=7 → b=1 ∧ f=1) ∧ (R=8 → f=b)

theorem previous_ten_nine_zero_four
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,9,0,4]) :
    TenNineZeroFourEarlierAt t n d := by
  have head3 := first_three_of_four (columnSum d n) 10 9 0 4 head
  have room := accepted10904Ten[actual_room_five_of_three]
    t n 10 9 0 d can head3 (by decide) (by decide)
  obtain ⟨r,R,canR,next,maps,one,width⟩ :=
    _root_.Actual196TwoFourteenOuterOneZero.actual_five_family_ten_nine_zero_growing_predecessor
      t n d room can head3
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have image := (image_four q R n d (by omega) maps).trans head
  obtain ⟨tail,b,f,bbit,fbit,source,low1,far1,low2,far2,low3,far3,low4,far4⟩ :=
    growing_ten_nine_zero_four_ports q R ad (by omega) one image
  have source0 : q 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have source1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have source2 : q 2=10 := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have source3 : q 3=3+9*b := congrArg (fun xs : List Nat => xs.getD 3 0) source
  have prior3 := first_three_of_four q 9 9 10 (3+9*b) source
  have roomR5 := accepted10904Ten[actual_room_five_of_three]
    (t-1) R 9 9 10 r canR prior3 (by decide) (by decide)
  have roomR7 : 7≤R := by
    by_cases wide : 7≤R
    · exact wide
    · have corners : R=5 ∨ R=6 := by omega
      rcases corners with five | six
      · have reflected := ad.2.2.2.1 1 (by omega)
        rw [show R-1-1=3 by omega,source1,source3] at reflected
        omega
      · have reflected := ad.2.2.2.1 2 (by omega)
        rw [show R-1-2=3 by omega,source2,source3] at reflected
        omega
  have clock := actual_width_five_three (t-1) R r roomR5 canR
  have cut1 := accepted10904Ten[growing_next_cut] q R 0 0 1 0 ad (by omega)
    one low1 far1 (by rw [source0])
  have cut2 := accepted10904Ten[growing_next_cut] q R 1 0 1 0 ad (by omega)
    one low2 far2 (by rw [source1])
  have cut3 := accepted10904Ten[growing_next_cut] q R 2 1 b b ad (by omega)
    one low3 far3 (by rw [source2]; omega)
  have cut4 := accepted10904Ten[growing_next_cut] q R 3 b f ((3+9*b+f)%10)
    ad (by omega) one low4 far4 (by rw [source3])
  have seven : R=7 → b=1 ∧ f=1 := by
    intro seven
    have center := ad.2.2.2.2 3 (by omega) (by omega)
    rw [source3] at center
    have b1 : b=1 := by omega
    rw [show R-4=3 by omega,low3] at far4
    exact ⟨b1,far4.symm⟩
  have eight : R=8 → f=b := by
    intro eight
    rw [show R-4=4 by omega,low4] at far4
    exact far4.symm
  exact ⟨can,head,by omega,by omega,r,R,b,f,canR,ad,roomR7,clock,width,next,maps,
    one,bbit,fbit,tail,source,low1,far1,low2,far2,low3,far3,low4,far4,
    cut1,cut2,cut3,cut4,seven,eight⟩

private theorem growing_one_zero_ten_four_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (one : carry q R=1)
    (head : wordPrefix (nextColumns q R) 4=[1,0,10,4]) :
    OverflowTail [0,10,4] (segment q 1 3) 10 1 1 ∧
    ∃ b f : Nat,b<2 ∧ f<2 ∧ wordPrefix q 4=[10,9,0,4+9*b] ∧
      carry q 1=1 ∧ carry q (R-1)=0 ∧
      carry q 2=1 ∧ carry q (R-2)=0 ∧
      carry q 3=0 ∧ carry q (R-3)=b ∧
      carry q 4=b ∧ carry q (R-4)=f := by
  obtain ⟨source0,tail⟩ := growing_four_frame 1 0 10 4 (by decide) (by decide)
    q R ad room one head
  change q 0=10 at source0
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [source0]
  have y1 : nextColumns q R 1=0 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have emission1 := accepted10904Ten[growing_emission]
    q R 1 ad (by decide) (by omega) one
  rw [y1,low1,show 1-1=0 by decide,source0] at emission1
  have bit1 := carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1)
  have bound1 := ad.2.2.1 1 (by omega)
  have far1 : carry q (R-1)=0 := by omega
  have source1 : q 1=9 := by omega
  have low2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [source1,low1]
  have reverse1 := (folded_carry_transition q R 1 (by omega) ad.2.2.2.1).2
  rw [far1,source1,show R-1-1=R-2 by omega] at reverse1
  have bit2 := carry_bounded q R ad.2.2.1 (R-2) (Nat.sub_le R 2)
  have far2 : carry q (R-2)=0 := by omega
  have y2 : nextColumns q R 2=10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have emission2 := accepted10904Ten[growing_emission]
    q R 2 ad (by decide) (by omega) one
  rw [y2,low2,source1,far2] at emission2
  have reverse2 := (folded_carry_transition q R 2 (by omega) ad.2.2.2.1).2
  rw [far2,show R-1-2=R-3 by omega] at reverse2
  have bit3 := carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3)
  have source2 : q 2=0 := by
    have bound := ad.2.2.1 2 (by omega)
    omega
  have low3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [source2,low2]
  let b := carry q (R-3)
  let f := carry q (R-4)
  have bbit : b<2 := by omega
  have fbit : f<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4)
    omega
  have y3 : nextColumns q R 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have emission3 := accepted10904Ten[growing_emission]
    q R 3 ad (by decide) (by omega) one
  rw [y3,low3,source2] at emission3
  change 0+4=lowDigit (q 3) 0+lowDigit (0+9*0) b at emission3
  have reverse3 : SevenColumn.carry (q 3) f=b := by
    have h := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
    rw [show R-1-3=R-4 by omega] at h
    exact h.symm
  have previous : SevenColumn.carry (0+9*0) b=0 := by
    change b/10=0
    omega
  obtain ⟨source3,carry3⟩ := growing_source_balance 0 4 0 (q 3) b f
    (by decide) (by decide) (by decide)
    (by have h := ad.2.2.1 3 (by omega); omega) bbit fbit
    previous emission3 reverse3
  have low4 : carry q 4=b := by
    change (q 3+carry q 3)/10=b
    rw [low3]
    exact carry3
  exact ⟨tail,b,f,bbit,fbit,by rw [prefix_four,source0,source1,source2,source3],
    low1,far1,low2,far2,low3,rfl,low4,rfl⟩

def OneZeroTenFourEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[1,0,10,4] ∧ 9≤n ∧ 5≤t ∧
  ∃ (r : Nat → Nat) (R f : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    8≤R ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ f<2 ∧
    OverflowTail [0,10,4] (segment (columnSum r R) 1 3) 10 1 1 ∧
    wordPrefix (columnSum r R) 4=[10,9,0,4] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=f ∧
    actualState R (columnSum r R) 1=⟨1,1,0,0,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,0,9,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,0,0,0,true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,0,f,Int.ofNat ((4+f)%10),true⟩ ∧
    TenNineZeroFourEarlierAt (t-1) R r

theorem previous_one_zero_ten_four
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,0,10,4]) :
    OneZeroTenFourEarlierAt t n d := by
  have head3 := first_three_of_four (columnSum d n) 1 0 10 4 head
  have room := accepted10904Ten[actual_room_five_of_three]
    t n 1 0 10 d can head3 (by decide) (by decide)
  have clock := actual_width_five_three t n d room can
  have first : columnSum d n 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  obtain ⟨r,R,canR,next,maps,one⟩ :=
    _root_.Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t n d (by omega) (by omega) can first
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have width : R+1=n := by
    simpa only [nextWidth,one,if_neg (by decide : (1:Nat)≠0)] using next
  have image := (image_four q R n d (by omega) maps).trans head
  obtain ⟨tail,b,f,bbit,fbit,source,low1,far1,low2,far2,low3,far3,low4,far4⟩ :=
    growing_one_zero_ten_four_ports q R ad (by omega) one image
  have upper := actual_ten_nine_zero_fourth_bound (t-1) R (4+9*b) r canR source
  have b0 : b=0 := by omega
  rw [b0] at source far3 low4
  simp only [Nat.mul_zero,Nat.add_zero] at source
  have history := previous_ten_nine_zero_four (t-1) R r canR source
  have roomR : 8≤R := history.2.2.1
  have clockR : 4≤t-1 := history.2.2.2.1
  have source0 : q 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have source1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have source2 : q 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have source3 : q 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) source
  have cut1 := accepted10904Ten[growing_next_cut] q R 0 1 0 0 ad (by omega)
    one low1 far1 (by rw [source0])
  have cut2 := accepted10904Ten[growing_next_cut] q R 1 1 0 9 ad (by omega)
    one low2 far2 (by rw [source1])
  have cut3 := accepted10904Ten[growing_next_cut] q R 2 0 0 0 ad (by omega)
    one low3 far3 (by rw [source2])
  have cut4 := accepted10904Ten[growing_next_cut] q R 3 0 f ((4+f)%10)
    ad (by omega) one low4 far4 (by rw [source3])
  exact ⟨can,head,by omega,by omega,r,R,f,canR,ad,roomR,width,next,maps,
    one,fbit,tail,source,low1,far1,low2,far2,low3,far3,low4,far4,
    cut1,cut2,cut3,cut4,history⟩

/-- A complete actual nongrowing edge, including its four actual state cuts. -/
def NongrowingLinkAt (t n : Nat) (d r : Nat → Nat)
    (target source lows fars : List Nat) : Prop :=
  Canonical (orbit 196 (t-1)) r n ∧ Admissible n (columnSum r n) ∧
  nextWidth (columnSum r n) n=n ∧
  (∀ i,i<n → nextColumns (columnSum r n) n i=columnSum d n i) ∧
  carry (columnSum r n) n=0 ∧
  NoOverflow target (wordPrefix (columnSum r n) 4) 0 0 ∧
  wordPrefix (columnSum r n) 4=source ∧
  wordPrefix (fun i => carry (columnSum r n) (i+1)) 4=lows ∧
  wordPrefix (fun i => carry (columnSum r n) (n-(i+1))) 4=fars ∧
  ∀ i,i<4 → actualState n (columnSum r n) (i+1)=
    ⟨0,lows.getD i 0,fars.getD i 0,-1,true⟩

private theorem make_nongrowing_link
    (t n a b c e : Nat) (d : Nat → Nat) (source lows fars : List Nat)
    (room : 5≤n) (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[a,b,c,e])
    (modeProof : ∀ q R,Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[a,b,c,e] → carry q R=0)
    (portProof : ∀ q R,Admissible R q → 4≤R → carry q R=0 →
      wordPrefix (nextColumns q R) 4=[a,b,c,e] →
      wordPrefix q 4=source ∧
      wordPrefix (fun i => carry q (i+1)) 4=lows ∧
      wordPrefix (fun i => carry q (R-(i+1))) 4=fars) :
    ∃ r,NongrowingLinkAt t n d r [a,b,c,e] source lows fars := by
  obtain ⟨r,R,canR,width,next,maps,zero,no⟩ :=
    _root_.Actual196FourteenSourceEighteenZeroReturn.actual_nongrowing_four_relation
      t n a b c e d room can head modeProof
  subst R
  let q := columnSum r n
  have ad : Admissible n q := canonical_admissible _ _ _ canR
  have image := (image_four q n n d (by omega) maps).trans head
  obtain ⟨sourceHead,lower,upper⟩ := portProof q n ad (by omega) zero image
  have cuts : ∀ i,i<4 → actualState n q (i+1)=
      ⟨0,lows.getD i 0,fars.getD i 0,-1,true⟩ := by
    intro i hi
    have possibilities : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases possibilities with rfl | rfl | rfl | rfl
    · exact accepted10904Ten[nongrowing_next_cut] q n 0 _ _ zero
        (congrArg (fun xs : List Nat => xs.getD 0 0) lower)
        (congrArg (fun xs : List Nat => xs.getD 0 0) upper)
    · exact accepted10904Ten[nongrowing_next_cut] q n 1 _ _ zero
        (congrArg (fun xs : List Nat => xs.getD 1 0) lower)
        (congrArg (fun xs : List Nat => xs.getD 1 0) upper)
    · exact accepted10904Ten[nongrowing_next_cut] q n 2 _ _ zero
        (congrArg (fun xs : List Nat => xs.getD 2 0) lower)
        (congrArg (fun xs : List Nat => xs.getD 2 0) upper)
    · exact accepted10904Ten[nongrowing_next_cut] q n 3 _ _ zero
        (congrArg (fun xs : List Nat => xs.getD 3 0) lower)
        (congrArg (fun xs : List Nat => xs.getD 3 0) upper)
  exact ⟨r,canR,ad,next,maps,zero,no,sourceHead,lower,upper,cuts⟩

private theorem low_first_pair_nongrowing
    (A B C D : Nat) (A1 : 1≤A) (A9 : A≤9) (gap : B+1<A)
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (head : wordPrefix (nextColumns q R) 4=[A,B,C,D]) :
    carry q R=0 := by
  apply _root_.Actual196FourteenSourceNineReturnSlice.short_forward_nongrowing
    A [B,C,D] A1 A9 ?_ q R ad (by simpa using room) head
  intro s tail
  obtain ⟨a,z,_r,_eq,_bound,zbit,reverse,emission,_rest⟩ :=
    _root_.Actual196FourteenSourceNineReturnSlice.overflow_uncons tail
  have bound := _root_.Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    A 1 B a z (by decide) zbit reverse emission
  omega

private theorem two_one_zero_ten_nongrowing
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (head : wordPrefix (nextColumns q R) 4=[2,1,0,10]) :
    carry q R=0 := by
  apply _root_.Actual196FourteenSourceNineReturnSlice.short_forward_nongrowing
    2 [1,0,10] (by decide) (by decide) ?_ q R ad (by simpa using room) head
  intro s tail
  obtain ⟨a,z,_r,_eq,abound,zbit,_reverse,emission,rest⟩ :=
    _root_.Actual196FourteenSourceNineReturnSlice.overflow_uncons tail
  change 1=(a+1)%10+(11+z)%10 at emission
  have z0 : z=0 := by omega
  have a9 : a=9 := by omega
  obtain ⟨b,f,_s,_eq2,_bbound,fbit,reverse2,emission2,_rest2⟩ :=
    _root_.Actual196FourteenSourceNineReturnSlice.overflow_uncons rest
  change (a+f)/10=z at reverse2
  have f0 : f=0 := by omega
  change 0=(b+(a+1)/10)%10+(a+f)%10 at emission2
  rw [a9,f0] at emission2
  omega

private theorem sixteen_eight_four_zero_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[16,8,4,0]) :
    wordPrefix q 4=[8,4,2,0] ∧
    wordPrefix (fun i => carry q (i+1)) 4=[0,0,0,0] ∧
    wordPrefix (fun i => carry q (R-(i+1))) 4=[0,0,0,0] := by
  have y0 : nextColumns q R 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := accepted10904Ten[ng_cell] q R 0 0 0 16 ad (by omega) zero
    rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=8 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=0 at far1
  have y1 : nextColumns q R 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := accepted10904Ten[ng_cell] q R 1 0 0 8 ad (by omega) zero
    low1 far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=4 at source1
  change carry q 2=0 at low2
  change carry q (R-2)=0 at far2
  have y2 : nextColumns q R 2=4 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := accepted10904Ten[ng_cell] q R 2 0 0 4 ad (by omega) zero
    low2 far2 y2
  obtain ⟨source2,far3,low3⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=2 at source2
  change carry q 3=0 at low3
  change carry q (R-3)=0 at far3
  have y3 : nextColumns q R 3=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell3 := accepted10904Ten[ng_cell] q R 3 0 0 0 ad (by omega) zero
    low3 far3 y3
  obtain ⟨source3,low4,far4⟩ := accepted10904Ten[ng_zero_zero_zero] _ _ _ cell3
  change q 3=0 at source3
  change carry q 4=0 at low4
  change carry q (R-4)=0 at far4
  refine ⟨by rw [prefix_four,source0,source1,source2,source3],?_,?_⟩
  · simp only [prefix_four,Nat.reduceAdd,low1,low2,low3,low4]
  · simp only [prefix_four,Nat.reduceAdd,far1,far2,far3,far4]

private theorem eight_four_two_zero_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[8,4,2,0]) :
    wordPrefix q 4=[4,2,1,0] ∧
    wordPrefix (fun i => carry q (i+1)) 4=[0,0,0,0] ∧
    wordPrefix (fun i => carry q (R-(i+1))) 4=[0,0,0,0] := by
  have y0 : nextColumns q R 0=8 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := accepted10904Ten[ng_cell] q R 0 0 0 8 ad (by omega) zero
    rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=4 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=0 at far1
  have y1 : nextColumns q R 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := accepted10904Ten[ng_cell] q R 1 0 0 4 ad (by omega) zero
    low1 far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=2 at source1
  change carry q 2=0 at low2
  change carry q (R-2)=0 at far2
  have y2 : nextColumns q R 2=2 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := accepted10904Ten[ng_cell] q R 2 0 0 2 ad (by omega) zero
    low2 far2 y2
  obtain ⟨source2,far3,low3⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=1 at source2
  change carry q 3=0 at low3
  change carry q (R-3)=0 at far3
  have y3 : nextColumns q R 3=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell3 := accepted10904Ten[ng_cell] q R 3 0 0 0 ad (by omega) zero
    low3 far3 y3
  obtain ⟨source3,low4,far4⟩ := accepted10904Ten[ng_zero_zero_zero] _ _ _ cell3
  change q 3=0 at source3
  change carry q 4=0 at low4
  change carry q (R-4)=0 at far4
  refine ⟨by rw [prefix_four,source0,source1,source2,source3],?_,?_⟩
  · simp only [prefix_four,Nat.reduceAdd,low1,low2,low3,low4]
  · simp only [prefix_four,Nat.reduceAdd,far1,far2,far3,far4]

private theorem four_two_one_zero_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[4,2,1,0]) :
    wordPrefix q 4=[2,1,0,10] ∧
    wordPrefix (fun i => carry q (i+1)) 4=[0,0,0,1] ∧
    wordPrefix (fun i => carry q (R-(i+1))) 4=[0,0,1,0] := by
  have y0 : nextColumns q R 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := accepted10904Ten[ng_cell] q R 0 0 0 4 ad (by omega) zero
    rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=0 at far1
  have y1 : nextColumns q R 1=2 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := accepted10904Ten[ng_cell] q R 1 0 0 2 ad (by omega) zero
    low1 far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=1 at source1
  change carry q 2=0 at low2
  change carry q (R-2)=0 at far2
  have y2 : nextColumns q R 2=1 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := accepted10904Ten[ng_cell] q R 2 0 0 1 ad (by omega) zero
    low2 far2 y2
  obtain ⟨source2,far3,low3⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=0 at source2
  change carry q 3=0 at low3
  change carry q (R-3)=1 at far3
  have y3 : nextColumns q R 3=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell3 := accepted10904Ten[ng_cell] q R 3 0 1 0 ad (by omega) zero
    low3 far3 y3
  obtain ⟨source3,low4,far4⟩ := accepted10904Ten[ng_zero_one_zero] _ _ _ cell3
  change q 3=10 at source3
  change carry q 4=1 at low4
  change carry q (R-4)=0 at far4
  refine ⟨by rw [prefix_four,source0,source1,source2,source3],?_,?_⟩
  · simp only [prefix_four,Nat.reduceAdd,low1,low2,low3,low4]
  · simp only [prefix_four,Nat.reduceAdd,far1,far2,far3,far4]

private theorem two_one_zero_ten_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[2,1,0,10]) :
    wordPrefix q 4=[1,0,10,4] ∧
    wordPrefix (fun i => carry q (i+1)) 4=[0,0,1,0] ∧
    wordPrefix (fun i => carry q (R-(i+1))) 4=[0,1,0,1] := by
  have y0 : nextColumns q R 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := accepted10904Ten[ng_cell] q R 0 0 0 2 ad (by omega) zero
    rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=1 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=0 at far1
  have y1 : nextColumns q R 1=1 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := accepted10904Ten[ng_cell] q R 1 0 0 1 ad (by omega) zero
    low1 far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=0 at source1
  change carry q 2=0 at low2
  change carry q (R-2)=1 at far2
  have y2 : nextColumns q R 2=0 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := accepted10904Ten[ng_cell] q R 2 0 1 0 ad (by omega) zero
    low2 far2 y2
  obtain ⟨source2,low3,far3⟩ := accepted10904Ten[ng_zero_one_zero] _ _ _ cell2
  change q 2=10 at source2
  change carry q 3=1 at low3
  change carry q (R-3)=0 at far3
  have y3 : nextColumns q R 3=10 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell3 := accepted10904Ten[ng_cell] q R 3 1 0 10 ad (by omega) zero
    low3 far3 y3
  obtain ⟨source3,far4,low4⟩ := accepted10904Ten[ng_old_inverse] _ _ _ _ _ _ cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=4 at source3
  change carry q 4=0 at low4
  change carry q (R-4)=1 at far4
  refine ⟨by rw [prefix_four,source0,source1,source2,source3],?_,?_⟩
  · simp only [prefix_four,Nat.reduceAdd,low1,low2,low3,low4]
  · simp only [prefix_four,Nat.reduceAdd,far1,far2,far3,far4]

def SixteenEightFourZeroEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[16,8,4,0] ∧ 9≤n ∧ 9≤t ∧
  ∃ r1 r2 r3 r4 : Nat → Nat,
    NongrowingLinkAt t n d r1
      [16,8,4,0] [8,4,2,0] [0,0,0,0] [0,0,0,0] ∧
    NongrowingLinkAt (t-1) n r1 r2
      [8,4,2,0] [4,2,1,0] [0,0,0,0] [0,0,0,0] ∧
    NongrowingLinkAt (t-2) n r2 r3
      [4,2,1,0] [2,1,0,10] [0,0,0,1] [0,0,1,0] ∧
    NongrowingLinkAt (t-3) n r3 r4
      [2,1,0,10] [1,0,10,4] [0,0,1,0] [0,1,0,1] ∧
    OneZeroTenFourEarlierAt (t-4) n r4

theorem previous_sixteen_eight_four_zero
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) :
    SixteenEightFourZeroEarlierAt t n d := by
  have head3 := first_three_of_four (columnSum d n) 16 8 4 0 head
  have room := accepted10904Ten[actual_room_five_of_three]
    t n 16 8 4 d can head3 (by decide) (by decide)
  have mode16 : ∀ q R,Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[16,8,4,0] → carry q R=0 := by
    intro q R ad _room image
    have first : nextColumns q R 0=16 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact _root_.Actual196FourteenSourceEighteenZeroReturn.forward_head_gt_ten_nongrowing
      q R ad (by omega)
  obtain ⟨r1,h1⟩ := make_nongrowing_link t n 16 8 4 0 d
    [8,4,2,0] [0,0,0,0] [0,0,0,0] room can head mode16 sixteen_eight_four_zero_ports
  have can1 : Canonical (orbit 196 (t-1)) r1 n := h1.1
  have head1 : wordPrefix (columnSum r1 n) 4=[8,4,2,0] := h1.2.2.2.2.2.2.1
  obtain ⟨r2,h2⟩ := make_nongrowing_link (t-1) n 8 4 2 0 r1
    [4,2,1,0] [0,0,0,0] [0,0,0,0] room can1 head1
    (low_first_pair_nongrowing 8 4 2 0 (by decide) (by decide) (by decide))
    eight_four_two_zero_ports
  have can2 : Canonical (orbit 196 (t-2)) r2 n := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using h2.1
  have head2 : wordPrefix (columnSum r2 n) 4=[4,2,1,0] := h2.2.2.2.2.2.2.1
  obtain ⟨r3,h3⟩ := make_nongrowing_link (t-2) n 4 2 1 0 r2
    [2,1,0,10] [0,0,0,1] [0,0,1,0] room can2 head2
    (low_first_pair_nongrowing 4 2 1 0 (by decide) (by decide) (by decide))
    four_two_one_zero_ports
  have can3 : Canonical (orbit 196 (t-3)) r3 n := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using h3.1
  have head3' : wordPrefix (columnSum r3 n) 4=[2,1,0,10] := h3.2.2.2.2.2.2.1
  obtain ⟨r4,h4⟩ := make_nongrowing_link (t-3) n 2 1 0 10 r3
    [1,0,10,4] [0,0,1,0] [0,1,0,1] room can3 head3'
    two_one_zero_ten_nongrowing two_one_zero_ten_ports
  have can4 : Canonical (orbit 196 (t-4)) r4 n := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using h4.1
  have head4 : wordPrefix (columnSum r4 n) 4=[1,0,10,4] := h4.2.2.2.2.2.2.1
  have history := previous_one_zero_ten_four (t-4) n r4 can4 head4
  have room9 : 9≤n := history.2.2.1
  have clock5 : 5≤t-4 := history.2.2.2.1
  exact ⟨can,head,room9,by omega,r1,r2,r3,r4,h1,h2,h3,h4,history⟩

end Direct196Overflow.BTenNineZeroFourHistory
#print axioms Direct196Overflow.BTenNineZeroFourHistory.actual_ten_nine_zero_fourth_bound
#print axioms Direct196Overflow.BTenNineZeroFourHistory.previous_ten_nine_zero_four
#print axioms Direct196Overflow.BTenNineZeroFourHistory.previous_one_zero_ten_four
#print axioms Direct196Overflow.BTenNineZeroFourHistory.TenNineZeroFourEarlierAt
#print axioms Direct196Overflow.BTenNineZeroFourHistory.OneZeroTenFourEarlierAt
#print axioms Direct196Overflow.BTenNineZeroFourHistory.previous_sixteen_eight_four_zero
#print axioms Direct196Overflow.BTenNineZeroFourHistory.NongrowingLinkAt
#print axioms Direct196Overflow.BTenNineZeroFourHistory.SixteenEightFourZeroEarlierAt
