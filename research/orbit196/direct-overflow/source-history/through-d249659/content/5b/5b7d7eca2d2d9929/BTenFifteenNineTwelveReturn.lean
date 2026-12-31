import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-!
SOURCE_ONLY_UNCOMPILED. SAME actual1015912 and57916 continuation.
The old21314 and5714 exclusions and the accepted generic inverse/forward
interfaces are reused. The fourth16 growing scalar and142718 obstruction
are new. The remaining growing alternatives are retained, not asserted to
occur. No entry width, clock or additional fourth premise is introduced.
-/
namespace Direct196Overflow.BTenFifteenNineTwelveReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four growing_four_frame growing_actual_interior_balance
   actual_width_four_positive)
open Actual196FourteenSourceEighteenZeroReturn
  (forward_head_gt_ten_nongrowing actual_nongrowing_four_relation nongrowing_prefix)
open Actual196TwoFourteenOuterAncestry
  (five_seven_nine_nongrowing_source actual_two_thirteen_even_large_impossible
   actual_five_seven_fourteen_impossible ten_fifteen_growing_impossible)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted1015912Ten[" n:ident "]" : term => do
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Overflow.BTenEighteenZeroNineReturn
    (`Direct196Overflow.BTenEighteenZeroNineReturn ++ n.getId))).raw⟩

macro "accepted1015912Middle[" n:ident "]" : term => do
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenOuterMiddleRows
    (`Actual196TwoFourteenOuterAncestry ++ n.getId))).raw⟩

private theorem growing_last_sixteen
    (b C c f : Nat) (_bbit : b<2) (_Cbound : C<19)
    (_cbit : c<2) (_fbit : f<2)
    (_reverse : SevenColumn.carry (7+9*b) c=b)
    (_emit : 16=SevenColumn.lowDigit C b+SevenColumn.lowDigit (7+9*b) c)
    (_terminal : SevenColumn.carry C f=c) :
    C=9+9*c ∧ SevenColumn.carry C b=c ∧ b≤c ∧ (c=0 → f=0) := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  have source : C=9+9*c := by omega
  have low : (C+b)/10=c := by omega
  have order : b≤c := by omega
  have terminalZero : c=0 → f=0 := by
    intro zero
    omega
  exact ⟨source,low,order,terminalZero⟩

private theorem clock_from_previous_width
    (t R : Nat) (room : 7≤R) (upper : R≤(t-1)+3) : 5≤t := by
  omega

private theorem clock_seven_from_previous_width
    (t R : Nat) (room : 9≤R) (upper : R≤(t-1)+3) : 7≤t := by
  omega

/-- This fourth18 branch has no nongrowing incoming four-cell row. -/
theorem actual_fourteen_two_seven_eighteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[14,2,7,18]) : False := by
  have d0 : columnSum d n 0=14 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=7 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=18 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[14,2,7] := by
    rw [prefix_three,d0,d1,d2]
  have room := accepted1015912Ten[actual_room_five_of_three]
    t n 14 2 7 d can head3 (by decide) (by decide)
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[14,2,7,18] → carry q K=0 := by
    intro q K ad _fit image
    have first : nextColumns q K 0=14 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 14 2 7 18 d room can head mode
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have cell0 := accepted1015912Ten[ng_cell] q R 0 0 0 14 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨_q0,far1,low1⟩ := accepted1015912Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := accepted1015912Ten[ng_cell] q R 1 0 0 2 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨_q1,far2,low2⟩ := accepted1015912Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := accepted1015912Ten[ng_cell] q R 2 0 0 7 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨_q2,far3,low3⟩ := accepted1015912Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have cell3 := accepted1015912Ten[ng_cell] q R 3 0 1 18 ad (by omega) zero low3 far3
    ((maps 3 (by omega)).trans d3)
  obtain ⟨_bound,_aBit,_bBit,_low,_high,_emitted⟩ := cell3
  omega

def FiveSevenNineSixteenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d n) 4=[5,7,9,16] ∧ 8≤n ∧ 5≤t ∧
    ∃ r R a b c f,
      Canonical (orbit 196 (t-1)) r R ∧ R+1=n ∧ 7≤R ∧
      a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧ b≤c ∧ (c=0 → f=0) ∧ c≤a+b ∧
      nextWidth (columnSum r R) R=n ∧
      (∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
      carry (columnSum r R) R=1 ∧
      wordPrefix (columnSum r R) 4=[14,2+9*a,7+9*b,9+9*c] ∧
      carry (columnSum r R) 1=1 ∧ carry (columnSum r R) 2=a ∧
      carry (columnSum r R) 3=b ∧ carry (columnSum r R) 4=c ∧
      carry (columnSum r R) (R-1)=a ∧ carry (columnSum r R) (R-2)=b ∧
      carry (columnSum r R) (R-3)=c ∧ carry (columnSum r R) (R-4)=f ∧
      SevenColumn.carry (columnSum r R 2) c=b ∧
      SevenColumn.carry (columnSum r R 3) f=c ∧
      actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (4+a),true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat (2+b-a),true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,b,c,Int.ofNat (7+c-b),true⟩ ∧
      actualState R (columnSum r R) 4=⟨1,c,f,Int.ofNat (9+f-c),true⟩ ∧
      OverflowTail [7,9,16] (segment (columnSum r R) 1 3) 14 1 1 ∧
      (R=7 → c=1 ∧ f=b) ∧ (R=8 → f=c)

def TenFifteenNineTwelveEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d n) 4=[10,15,9,12] ∧ 9≤n ∧ 7≤t ∧
    ∃ r R,
      Canonical (orbit 196 (t-1)) r R ∧ R=n ∧ 9≤R ∧
      nextWidth (columnSum r R) R=n ∧
      (∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
      carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 4=[5,7,9,16] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) 2=0 ∧
      carry (columnSum r R) 3=0 ∧ carry (columnSum r R) 4=1 ∧
      carry (columnSum r R) (R-1)=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) (R-3)=1 ∧ carry (columnSum r R) (R-4)=0 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 4=⟨0,1,0,-1,true⟩ ∧
      NoOverflow [10,15,9,12] (wordPrefix (columnSum r R) 4) 0 0 ∧
      FiveSevenNineSixteenEarlierAt (t-1) R r

theorem previous_five_seven_nine_sixteen
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,7,9,16]) :
    FiveSevenNineSixteenEarlierAt t n d := by
  have d0 : columnSum d n 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=7 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[5,7,9] := by
    rw [prefix_three,d0,d1,d2]
  have room5 := accepted1015912Ten[actual_room_five_of_three]
    t n 5 7 9 d can head3 (by decide) (by decide)
  have room6 : 6≤n := by
    by_cases wide : 6≤n
    · exact wide
    · have adD := canonical_admissible _ _ _ can
      have mirror := adD.2.2.2.1 1 (by omega)
      rw [show n-1-1=3 by omega,d1,d3] at mirror
      omega
  have positive := actual_width_four_positive t n d (by omega) can
  obtain ⟨r,R,canR,next,maps⟩ := ZeroGapASecondActual.previous_columns t n d positive can
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by unfold nextWidth; split <;> omega
  have roomR : 5≤R := by omega
  have image0 := (maps 0 (by omega)).trans d0
  have image1 := (maps 1 (by omega)).trans d1
  have image2 := (maps 2 (by omega)).trans d2
  have image3 := (maps 3 (by omega)).trans d3
  have image4 : wordPrefix (nextColumns q R) 4=[5,7,9,16] := by
    rw [prefix_four,image0,image1,image2,image3]
  have imageThree : wordPrefix (nextColumns q R) 3=[5,7,9] := by
    rw [prefix_three,image0,image1,image2]
  have one : carry q R=1 := by
    by_cases zero : carry q R=0
    · have no := nongrowing_prefix q R 3 [5,7,9] ad (by omega) zero imageThree
      have source := five_seven_nine_nongrowing_source _ no
      exact False.elim (actual_two_thirteen_even_large_impossible
        (t-1) R 0 r (by omega) (by decide) canR source)
    · have bit := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
      omega
  have width : R+1=n := by simpa [nextWidth,one] using next
  obtain ⟨q0,tail⟩ := growing_four_frame 5 7 9 16
    (by decide) (by decide) q R ad (by omega) one image4
  change q 0=14 at q0
  have low1 : carry q 1=1 := by change (q 0+0)/10=1; rw [q0]
  let a := carry q (R-1)
  let b := carry q (R-2)
  let c := carry q (R-3)
  let f := carry q (R-4)
  have abit : a<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1)
    change carry q (R-1)<2
    omega
  have bbit : b<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-2) (Nat.sub_le R 2)
    change carry q (R-2)<2
    omega
  have cbit : c<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3)
    change carry q (R-3)<2
    omega
  have fbit : f<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4)
    change carry q (R-4)<2
    omega
  have upper1 : carry q (R-1+1)=1 := by rw [show R-1+1=R by omega]; exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q R 1 5 2 1 ad
    (by decide) (by omega) one (by decide) (by decide) (by decide)
    q0 low1 upper1 image1
  change q 1=2+9*a at q1
  change carry q 2=a at low2
  have upper2 : carry q (R-2+1)=a := by rw [show R-2+1=R-1 by omega]
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q R 2 2 7 a ad
    (by decide) (by omega) one (by decide) (by decide) abit q1 low2 upper2 image2
  change q 2=7+9*b at q2
  change carry q 3=b at low3
  have reverse2 : SevenColumn.carry (q 2) c=b := by
    have h := (folded_carry_transition q R 2 (by omega) ad.2.2.2.1).2
    rw [show R-1-2=R-3 by omega] at h
    exact h.symm
  have terminal : SevenColumn.carry (q 3) f=c := by
    have h := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
    rw [show R-1-3=R-4 by omega] at h
    exact h.symm
  have emission := accepted1015912Ten[growing_emission] q R 3 ad
    (by decide) (by omega) one
  rw [image3,low3,q2] at emission
  have reverse : SevenColumn.carry (7+9*b) c=b := by simpa only [q2] using reverse2
  have emit : 16=SevenColumn.lowDigit (q 3) b+SevenColumn.lowDigit (7+9*b) c := emission
  have coefficientBound : q 3<19 := by
    have h := ad.2.2.1 3 (by omega)
    omega
  obtain ⟨q3,scalarLow,order,terminalZero⟩ :=
    growing_last_sixteen b (q 3) c f bbit coefficientBound cbit fbit reverse emit terminal
  have low4 : carry q 4=c := by
    change SevenColumn.carry (q 3) (carry q 3)=c
    rw [low3]
    exact scalarLow
  have source : wordPrefix q 4=[14,2+9*a,7+9*b,9+9*c] := by
    rw [prefix_four,q0,q1,q2,q3]
  have selection : c≤a+b := by
    by_cases enough : c≤a+b
    · exact enough
    · have a0 : a=0 := by omega
      have b0 : b=0 := by omega
      have c1 : c=1 := by omega
      have forbidden : wordPrefix q 4=[14,2,7,18] := by
        simpa only [a0,b0,c1,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using source
      exact False.elim (actual_fourteen_two_seven_eighteen_impossible (t-1) R r canR forbidden)
  have wideR : 7≤R := by
    by_cases wide : 7≤R
    · exact wide
    · have casesR : R=5 ∨ R=6 := by omega
      rcases casesR with five | six
      · have mirror := ad.2.2.2.1 1 (by omega)
        rw [show R-1-1=3 by omega,q1,q3] at mirror
        omega
      · have mirror := ad.2.2.2.1 2 (by omega)
        rw [show R-1-2=3 by omega,q2,q3] at mirror
        omega
  have upperR : R≤(t-1)+3 := by
    obtain ⟨e,K,canK,_lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-1)
    have same := (SevenColumnKernel.PalindromeBridge.canonical_unique canR canK).1
    omega
  have age := clock_from_previous_width t R wideR upperR
  have delay1 : (q 0+a)%10=4+a := by rw [q0]; omega
  have delay2 : (q 1+b)%10=2+b-a := by rw [q1]; omega
  have delay3 : (q 2+c)%10=7+c-b := by rw [q2]; omega
  have delay4 : (q 3+f)%10=9+f-c := by rw [q3]; omega
  have cut1 := accepted1015912Ten[growing_next_cut] q R 0 1 a (4+a) ad
    (by omega) one low1 rfl delay1
  have cut2 := accepted1015912Ten[growing_next_cut] q R 1 a b (2+b-a) ad
    (by omega) one low2 rfl delay2
  have cut3 := accepted1015912Ten[growing_next_cut] q R 2 b c (7+c-b) ad
    (by omega) one low3 rfl delay3
  have cut4 := accepted1015912Ten[growing_next_cut] q R 3 c f (9+f-c) ad
    (by omega) one low4 rfl delay4
  have corner7 : R=7 → c=1 ∧ f=b := by
    intro seven
    have center : q 3=2*r 3 := by
      simpa only [q,seven] using (FoldedDecimal.odd_center_input r 3)
    have c1 : c=1 := by omega
    have last : f=b := by
      change carry q (R-4)=b
      rw [show R-4=3 by omega,low3]
    exact ⟨c1,last⟩
  have corner8 : R=8 → f=c := by
    intro eight
    change carry q (R-4)=c
    rw [show R-4=4 by omega,low4]
  exact ⟨head,by omega,age,r,R,a,b,c,f,canR,width,wideR,
    abit,bbit,cbit,fbit,order,terminalZero,selection,next,maps,one,source,
    low1,low2,low3,low4,rfl,rfl,rfl,rfl,reverse2,terminal,
    cut1,cut2,cut3,cut4,tail,corner7,corner8⟩

theorem previous_ten_fifteen_nine_twelve
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,15,9,12]) :
    TenFifteenNineTwelveEarlierAt t n d := by
  have d0 : columnSum d n 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=15 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=12 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[10,15,9] := by
    rw [prefix_three,d0,d1,d2]
  have room5 := accepted1015912Ten[actual_room_five_of_three]
    t n 10 15 9 d can head3 (by decide) (by decide)
  have room6 : 6≤n := by
    by_cases wide : 6≤n
    · exact wide
    · have adD := canonical_admissible _ _ _ can
      have mirror := adD.2.2.2.1 1 (by omega)
      rw [show n-1-1=3 by omega,d1,d3] at mirror
      omega
  have positive := actual_width_four_positive t n d (by omega) can
  obtain ⟨r,R,canR,next,maps⟩ := ZeroGapASecondActual.previous_columns t n d positive can
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by unfold nextWidth; split <;> omega
  have roomR : 5≤R := by omega
  have image0 := (maps 0 (by omega)).trans d0
  have image1 := (maps 1 (by omega)).trans d1
  have image2 := (maps 2 (by omega)).trans d2
  have image3 := (maps 3 (by omega)).trans d3
  have image4 : wordPrefix (nextColumns q R) 4=[10,15,9,12] := by
    rw [prefix_four,image0,image1,image2,image3]
  have image5 : wordPrefix (nextColumns q R) 5=[10,15,9,12,nextColumns q R 4] := by
    rw [accepted1015912Middle[prefix_five],image0,image1,image2,image3]
  have zero := accepted1015912Middle[five_forward_nongrowing]
    10 15 9 12 (nextColumns q R 4) 9 0 (by decide) (by decide)
    (ten_fifteen_growing_impossible 9 12 (nextColumns q R 4)) q R ad roomR image5
  have width : R=n := by simpa [nextWidth,zero] using next
  have cell0 := accepted1015912Ten[ng_cell] q R 0 0 0 10 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) image0
  obtain ⟨q0,far1,low1⟩ := accepted1015912Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := accepted1015912Ten[ng_cell] q R 1 0 0 15 ad (by omega) zero low1 far1 image1
  obtain ⟨q1,far2,low2⟩ := accepted1015912Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := accepted1015912Ten[ng_cell] q R 2 0 1 9 ad (by omega) zero low2 far2 image2
  rcases accepted1015912Ten[ng_0_1_9] _ _ _ cell2 with ⟨q2,low3,far3⟩ | ⟨q2,low3,far3⟩
  · have cell3 := accepted1015912Ten[ng_cell] q R 3 0 1 12 ad (by omega) zero low3 far3 image3
    obtain ⟨q3,far4,low4⟩ := accepted1015912Ten[ng_old_inverse] _ _ _ _ _ _ cell3
      (by decide) (by decide) (by decide) (by decide)
    have source : wordPrefix q 4=[5,7,9,16] := by rw [prefix_four,q0,q1,q2,q3]
    have history := previous_five_seven_nine_sixteen (t-1) R r canR source
    have wider := history.2.1
    have wide9 : 9≤R := by
      by_cases wide : 9≤R
      · exact wide
      · have eight : R=8 := by omega
        have low : carry q 4=1 := low4
        have high : carry q 4=0 := by simpa only [eight] using far4
        omega
    have upperR : R≤(t-1)+3 := by
      obtain ⟨e,K,canK,_lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-1)
      have same := (SevenColumnKernel.PalindromeBridge.canonical_unique canR canK).1
      omega
    have age := clock_seven_from_previous_width t R wide9 upperR
    have cut1 := accepted1015912Ten[nongrowing_next_cut] q R 0 0 0 zero low1 far1
    have cut2 := accepted1015912Ten[nongrowing_next_cut] q R 1 0 1 zero low2 far2
    have cut3 := accepted1015912Ten[nongrowing_next_cut] q R 2 0 1 zero low3 far3
    have cut4 := accepted1015912Ten[nongrowing_next_cut] q R 3 1 0 zero low4 far4
    have relation := nongrowing_prefix q R 4 [10,15,9,12] ad (by omega) zero image4
    exact ⟨head,by omega,age,r,R,canR,width,wide9,next,maps,zero,source,
      low1,low2,low3,low4,far1,far2,far3,far4,cut1,cut2,cut3,cut4,relation,history⟩
  · have source : wordPrefix q 3=[5,7,14] := by rw [prefix_three,q0,q1,q2]
    exact False.elim (actual_five_seven_fourteen_impossible (t-1) R r (by omega) canR source)

#print axioms Direct196Overflow.BTenFifteenNineTwelveReturn.actual_fourteen_two_seven_eighteen_impossible
#print axioms Direct196Overflow.BTenFifteenNineTwelveReturn.previous_five_seven_nine_sixteen
#print axioms Direct196Overflow.BTenFifteenNineTwelveReturn.previous_ten_fifteen_nine_twelve
#print axioms Direct196Overflow.BTenFifteenNineTwelveReturn.FiveSevenNineSixteenEarlierAt
#print axioms Direct196Overflow.BTenFifteenNineTwelveReturn.TenFifteenNineTwelveEarlierAt

end Direct196Overflow.BTenFifteenNineTwelveReturn
