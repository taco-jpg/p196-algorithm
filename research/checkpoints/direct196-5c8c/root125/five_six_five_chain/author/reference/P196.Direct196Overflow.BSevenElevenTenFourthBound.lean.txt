import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196FourteenSourceEighteenOneGrowing

/-! SOURCE_ONLY_UNCOMPILED.
A fourth-column bound for actual71110 removes the fourth16 alternative
of actual1532. The accepted seven-high growing predecessor is consumed
directly; no accepted nongrowing-mode proof or balance table is copied.
-/
namespace Direct196Overflow.BSevenElevenTenFourthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (OverflowTail lowDigit)
open _root_.Actual196FourteenSourceNineReturnSlice
  (overflow_uncons prefix_three prefix_four first_three_of_four image_four
   growing_four_frame forward_head_gt_ten_nongrowing)
open _root_.Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted1532Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem growing_seven_eleven_ten_fourth_le_sixteen
    (x : Nat) (s : List Nat) (tail : OverflowTail [11,10,x] s 16 1 1) :
    x≤16 := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,hyA,hvA,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,_s2,_hs1,hB,hb,hyB,hvB,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hyC,hvC,_tail3⟩ := overflow_uncons tail2
  obtain ⟨Aform,Alow⟩ := growing_source_balance 7 4 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hyA hvA hyB
  rw [Alow,Aform] at hvB
  rw [Aform] at hyB
  obtain ⟨Bform,Blow⟩ := growing_source_balance 4 6 a B b c
    (by decide) (by decide) ha hB hb hc hyB hvB hyC
  rw [Alow,Blow,Bform] at hvC
  rw [Bform] at hyC
  exact (growing_output_bounds 6 b x C c hb hc hyC hvC).2

theorem actual_seven_eleven_ten_fourth_le_sixteen
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[7,11,10]) :
    columnSum d n 3≤16 := by
  have room := accepted1532Ten[actual_room_five_of_three]
    t n 7 11 10 d can head (by decide) (by decide)
  have h0 : columnSum d n 0=7 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=11 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head4 : wordPrefix (columnSum d n) 4=[7,11,10,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  obtain ⟨r,R,canR,_next,maps,one,width⟩ :=
    _root_.Actual196FourteenSourceEighteenOneGrowing.actual_seven_high_growing_predecessor
      t n 11 d room can h0 h1 (Or.inl rfl)
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change carry q R=1 at one
  have roomR : 4≤R := by omega
  have image := (image_four q R n d (by omega) maps).trans head4
  obtain ⟨_outer,tail⟩ := growing_four_frame 7 11 10 (columnSum d n 3)
    (by decide) (by decide) q R ad roomR one image
  exact growing_seven_eleven_ten_fourth_le_sixteen _ _ tail

theorem actual_fifteen_three_two_fourth_le_fourteen
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[15,3,2]) :
    columnSum d n 3≤14 := by
  have room := accepted1532Ten[actual_room_five_of_three]
    t n 15 3 2 d can head (by decide) (by decide)
  have h0 : columnSum d n 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=2 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head4 : wordPrefix (columnSum d n) 4=[15,3,2,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  have mode : ∀ q R, Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[15,3,2,columnSum d n 3] → carry q R=0 := by
    intro q R ad _roomR image
    have first : nextColumns q R 0=15 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q R ad (by omega)
  obtain ⟨r,R,canR,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t n 15 3 2 (columnSum d n 3)
      d room can head4 mode
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change carry q R=0 at zero
  have image := (image_four q R n d (by omega) maps).trans head4
  have y0 : nextColumns q R 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have cell0 := accepted1532Ten[ng_cell] q R 0 0 0 15 ad (by omega)
    zero rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0raw,far1raw,low1⟩ := accepted1532Ten[ng_old_inverse]
    (q 0) 0 0 15 _ _ cell0 (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=7 := by simpa using q0raw
  have far1 : carry q (R-1)=1 := by simpa using far1raw
  have y1 : nextColumns q R 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have cell1 := accepted1532Ten[ng_cell] q R 1 0 1 3 ad (by omega)
    zero low1 far1 y1
  obtain ⟨q1raw,far2raw,low2⟩ := accepted1532Ten[ng_old_inverse]
    (q 1) 0 1 3 _ _ cell1 (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=11 := by simpa using q1raw
  have far2 : carry q (R-2)=1 := by simpa using far2raw
  have y2 : nextColumns q R 2=2 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell2 := accepted1532Ten[ng_cell] q R 2 1 1 2 ad (by omega)
    zero low2 far2 y2
  obtain ⟨q2raw,far3raw,low3⟩ := accepted1532Ten[ng_old_inverse]
    (q 2) 1 1 2 _ _ cell2 (by decide) (by decide) (by decide) (by decide)
  have q2 : q 2=10 := by simpa using q2raw
  have far3 : carry q (R-3)=1 := by simpa using far3raw
  have source : wordPrefix q 3=[7,11,10] := by rw [prefix_three,q0,q1,q2]
  have bound := actual_seven_eleven_ten_fourth_le_sixteen (t-1) R r canR source
  change q 3≤16 at bound
  have y3 : nextColumns q R 3=columnSum d n 3 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have cell3 := accepted1532Ten[ng_cell] q R 3 1 1 (columnSum d n 3)
    ad (by omega) zero low3 far3 y3
  rcases cell3 with ⟨_rawBound,alo,bhi,forward,reverse,equation⟩
  change carry q 4≤1 at alo
  change carry q (R-4)≤1 at bhi
  change carry q 4=(q 3+1)/10 at forward
  change 1=(q 3+carry q (R-4))/10 at reverse
  change columnSum d n 3+10*(carry q 4+1)=
    2*q 3+1+carry q (R-4) at equation
  have sourceLower : 9≤q 3 := by omega
  have low4 : carry q 4=1 := by omega
  rw [low4] at equation
  omega

theorem actual_fifteen_three_two_sixteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[15,3,2,16]) :
    False := by
  have head3 := first_three_of_four (columnSum d n) 15 3 2 16 head
  have bound := actual_fifteen_three_two_fourth_le_fourteen t n d can head3
  have last : columnSum d n 3=16 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  omega

#print axioms Direct196Overflow.BSevenElevenTenFourthBound.actual_seven_eleven_ten_fourth_le_sixteen
#print axioms Direct196Overflow.BSevenElevenTenFourthBound.actual_fifteen_three_two_fourth_le_fourteen
#print axioms Direct196Overflow.BSevenElevenTenFourthBound.actual_fifteen_three_two_sixteen_impossible

end Direct196Overflow.BSevenElevenTenFourthBound
