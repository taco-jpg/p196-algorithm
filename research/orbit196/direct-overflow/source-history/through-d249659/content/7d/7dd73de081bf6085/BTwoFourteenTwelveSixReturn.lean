import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED. Actual214126 has SAME nongrowing predecessor1763.
Its SAME growing source is[10,6+9a,9b,3+9c], with b<=a,b<=c.
All physical ports and full maps remain. No whole-prefix exclusion is asserted.
The accepted generic176 fourth bound is not reproved. -/
namespace Direct196Overflow.BTwoFourteenTwelveSixReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_four actual_width_four_positive
   actual_width_five_three short_forward_nongrowing growing_four_frame
   growing_actual_interior_balance growing_actual_equal_balance)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction (growing_output_bounds)
open Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "twoFourteenTwelveSixRoom" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.actual_room_five_of_three))
open Lean in
macro "twoFourteenTwelveSixCell" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))
open Lean in
macro "twoFourteenTwelveSixInverse" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))
open Lean in
macro "twoFourteenTwelveSixNgCut" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.nongrowing_next_cut))
open Lean in
macro "twoFourteenTwelveSixGrowingCut" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.growing_next_cut))

def OneSevenSixThreeEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[1,7,6,3] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a b c f : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R+1=n ∧ 7≤R ∧ 3≤t-1 ∧ a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧ b≤a ∧ b≤c ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    wordPrefix (columnSum r R) 4=[10,6+9*a,9*b,3+9*c] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
    carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=c ∧
    carry (columnSum r R) 4=c ∧ carry (columnSum r R) (R-4)=f ∧
    actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat a,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((6+9*a+b)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,b,c,Int.ofNat ((9*b+c)%10),true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,c,f,Int.ofNat ((3+9*c+f)%10),true⟩ ∧
    OverflowTail [7,6,3] (segment (columnSum r R) 1 3) 10 1 1 ∧
    (R=7 → c=1 ∧ f=b) ∧ (R=8 → f=c)

theorem previous_one_seven_six_three
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,7,6,3]) :
    OneSevenSixThreeEarlierAt t n d := by
  have d0 : columnSum d n 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=7 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=6 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=3 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[1,7,6] := by rw [prefix_three,d0,d1,d2]
  have room5 := twoFourteenTwelveSixRoom t n 1 7 6 d can head3 (by decide) (by decide)
  have adD : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have wide : 8≤n := by
    by_cases enough : 8≤n
    · exact enough
    · rcases (show n=5 ∨ n=6 ∨ n=7 by omega) with n5 | n6 | n7
      · have reflected := adD.2.2.2.1 1 (by omega)
        rw [show n-1-1=3 by omega,d1,d3] at reflected
        omega
      · have reflected := adD.2.2.2.1 2 (by omega)
        rw [show n-1-2=3 by omega,d2,d3] at reflected
        omega
      · have center := adD.2.2.2.2 3 (by omega) (by omega)
        rw [d3] at center
        omega
  have positive := actual_width_four_positive t n d (by omega) can
  obtain ⟨r,R,canR,next,maps,one⟩ :=
    actual_head_one_growing_predecessor t n d positive (by omega) can d0
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  change carry q R=1 at one
  have width : R+1=n := by simpa [nextWidth,one] using next
  have room : 7≤R := by omega
  have clockR := actual_width_five_three (t-1) R r (by omega) canR
  have clock : 4≤t := by omega
  have image := (image_four q R n d (by omega) maps).trans head
  obtain ⟨q0,relation⟩ := growing_four_frame 1 7 6 3
    (by decide) (by decide) q R ad (by omega) one image
  change q 0=10 at q0
  have low1 : carry q 1=1 := by change (q 0+0)/10=1; rw [q0]
  let a := carry q (R-1)
  let b := carry q (R-2)
  let c := carry q (R-3)
  let f := carry q (R-4)
  have abit : a<2 := by have h:=carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1); omega
  have bbit : b<2 := by have h:=carry_bounded q R ad.2.2.1 (R-2) (Nat.sub_le R 2); omega
  have cbit : c<2 := by have h:=carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3); omega
  have fbit : f<2 := by have h:=carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4); omega
  have upper1 : carry q (R-1+1)=1 := by rw [show R-1+1=R by omega]; exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q R 1 1 6 1 ad
    (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 ((maps 1 (by omega)).trans d1)
  change q 1=6+9*a at q1
  change carry q 2=a at low2
  have upper2 : carry q (R-2+1)=a := by rw [show R-2+1=R-1 by omega]
  obtain ⟨q2,low3,ba⟩ := growing_actual_equal_balance q R 2 6 a ad
    (by decide) (by omega) one abit q1 low2 upper2 ((maps 2 (by omega)).trans d2)
  change q 2=9*b at q2
  change carry q 3=b at low3
  change b≤a at ba
  have upper3 : carry q (R-3+1)=b := by rw [show R-3+1=R-2 by omega]
  obtain ⟨q3,low4⟩ := growing_actual_interior_balance q R 3 0 3 b ad
    (by decide) (by omega) one (by decide) (by decide) bbit
    (by simpa only [Nat.zero_add] using q2) low3 upper3 ((maps 3 (by omega)).trans d3)
  change q 3=3+9*c at q3
  change carry q 4=c at low4
  have bc : b≤c := by
    have reverse := (folded_carry_transition q R 2 (by omega) ad.2.2.2.1).2
    change carry q (R-2)=SevenColumn.carry (q 2) (carry q (R-1-2)) at reverse
    rw [show R-1-2=R-3 by omega,q2] at reverse
    change b=(9*b+c)/10 at reverse
    omega
  have source : wordPrefix q 4=[10,6+9*a,9*b,3+9*c] := by rw [prefix_four,q0,q1,q2,q3]
  have seven : R=7 → c=1 ∧ f=b := by
    intro R7
    have center := ad.2.2.2.2 3 (by omega) (by omega)
    rw [q3] at center
    have c1 : c=1 := by omega
    have far4 : carry q (R-4)=f := rfl
    rw [show R-4=3 by omega,low3] at far4
    exact ⟨c1,far4.symm⟩
  have eight : R=8 → f=c := by
    intro R8
    have far4 : carry q (R-4)=f := rfl
    rw [show R-4=4 by omega,low4] at far4
    exact far4.symm
  have cut1 := twoFourteenTwelveSixGrowingCut q R 0 1 a a ad (by omega)
    one low1 rfl (by rw [q0]; omega)
  have cut2 := twoFourteenTwelveSixGrowingCut q R 1 a b ((6+9*a+b)%10) ad (by omega)
    one low2 rfl (by rw [q1])
  have cut3 := twoFourteenTwelveSixGrowingCut q R 2 b c ((9*b+c)%10) ad (by omega)
    one low3 rfl (by rw [q2])
  have cut4 := twoFourteenTwelveSixGrowingCut q R 3 c f ((3+9*c+f)%10) ad (by omega)
    one low4 rfl (by rw [q3])
  exact ⟨can,head,wide,clock,r,R,a,b,c,f,canR,ad,width,room,clockR,
    abit,bbit,cbit,fbit,ba,bc,next,maps,one,source,
    low1,rfl,low2,rfl,low3,rfl,low4,rfl,cut1,cut2,cut3,cut4,relation,seven,eight⟩

private theorem mode_two_fourteen_twelve_six
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (head : wordPrefix (nextColumns q K) 4=[2,14,12,6]) : carry q K=0 := by
  have dead : ∀ s, OverflowTail [14,12,6] s 11 1 1 → False := by
    intro s tail0
    obtain ⟨A,z,_tail,_shape,_Abound,zbit,reverse,emission,_rest⟩ := overflow_uncons tail0
    have upper := (growing_output_bounds 2 1 14 A z (by decide) zbit reverse emission).2
    omega
  exact short_forward_nongrowing 2 [14,12,6] (by decide) (by decide)
    dead q K ad (by change 4≤K; exact room) head

def TwoFourteenTwelveSixEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[2,14,12,6] ∧
  8≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ 4≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 4=[1,7,6,3] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=0 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,0,-1,true⟩ ∧
    NoOverflow [2,14,12,6] (wordPrefix (columnSum r R) 4) 0 0 ∧
    OneSevenSixThreeEarlierAt (t-1) R r

theorem previous_two_fourteen_twelve_six
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[2,14,12,6]) :
    TwoFourteenTwelveSixEarlierAt t n d := by
  have d0 : columnSum d n 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=14 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=12 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=6 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[2,14,12] := by rw [prefix_three,d0,d1,d2]
  have room := twoFourteenTwelveSixRoom t n 2 14 12 d can head3 (by decide) (by decide)
  obtain ⟨r,R,canR,width,next,maps,zero,relation⟩ :=
    actual_nongrowing_four_relation t n 2 14 12 6 d room can head mode_two_fourteen_twelve_six
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have cell0 := twoFourteenTwelveSixCell q R 0 0 0 2 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := twoFourteenTwelveSixInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := twoFourteenTwelveSixCell q R 1 0 0 14 ad (by omega) zero low1
    far1 ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := twoFourteenTwelveSixInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := twoFourteenTwelveSixCell q R 2 0 0 12 ad (by omega) zero low2
    far2 ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,far3,low3⟩ := twoFourteenTwelveSixInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have cell3 := twoFourteenTwelveSixCell q R 3 0 0 6 ad (by omega) zero low3
    far3 ((maps 3 (by omega)).trans d3)
  obtain ⟨q3,far4,low4⟩ := twoFourteenTwelveSixInverse _ _ _ _ _ _ cell3
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 4=[1,7,6,3] := by rw [prefix_four,q0,q1,q2,q3]
  have deeper := previous_one_seven_six_three (t-1) R r canR source
  have wideR : 8≤R := deeper.2.2.1
  have clockR : 4≤t-1 := deeper.2.2.2.1
  have wide : 8≤n := by omega
  have clock : 5≤t := by omega
  have cut1 := twoFourteenTwelveSixNgCut q R 0 0 0 zero low1 far1
  have cut2 := twoFourteenTwelveSixNgCut q R 1 0 0 zero low2 far2
  have cut3 := twoFourteenTwelveSixNgCut q R 2 0 0 zero low3 far3
  have cut4 := twoFourteenTwelveSixNgCut q R 3 0 0 zero low4 far4
  exact ⟨can,head,wide,clock,r,R,canR,ad,width,wideR,clockR,next,maps,zero,source,
    low1,far1,low2,far2,low3,far3,low4,far4,cut1,cut2,cut3,cut4,relation,deeper⟩

#print axioms Direct196Overflow.BTwoFourteenTwelveSixReturn.previous_one_seven_six_three
#print axioms Direct196Overflow.BTwoFourteenTwelveSixReturn.previous_two_fourteen_twelve_six
#print axioms Direct196Overflow.BTwoFourteenTwelveSixReturn.OneSevenSixThreeEarlierAt
#print axioms Direct196Overflow.BTwoFourteenTwelveSixReturn.TwoFourteenTwelveSixEarlierAt
end Direct196Overflow.BTwoFourteenTwelveSixReturn
