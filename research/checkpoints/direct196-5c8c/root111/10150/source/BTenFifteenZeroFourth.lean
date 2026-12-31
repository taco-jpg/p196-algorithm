import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED. The actual10150 fourth profile eliminates both
structured fourth3/12 branches reached by the SAME1763 return. Existing
21314 exclusion, growing balances and old ten-fifteen mode are reused.
All public entrances use only the actual Canonical row and stated prefix.
-/
namespace Direct196Overflow.BTenFifteenZeroFourth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four short_forward_nongrowing actual_width_four_positive overflow_uncons)
open Actual196FourteenSourceEighteenZeroReturn (actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open Actual196TwoFourteenOuterAncestry
  (actual_two_thirteen_even_large_impossible ten_fifteen_growing_impossible)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted10150Ten[" n:ident "]" : term => do
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Overflow.BTenEighteenZeroNineReturn
    (`Direct196Overflow.BTenEighteenZeroNineReturn ++ n.getId))).raw⟩

macro "accepted10150Middle[" n:ident "]" : term => do
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenOuterMiddleRows
    (`Actual196TwoFourteenOuterAncestry ++ n.getId))).raw⟩

private theorem five_seven_ten_small_growing_impossible
    (v : Nat) (small : v≤6) (s : List Nat)
    (tail0 : OverflowTail [7,10,v] s 14 1 1) : False := by
  obtain ⟨A,a,_s1,_shape1,Abound,abit,reverse1,emit1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,r1bit,back1⟩ := tail1.outer_carry
  obtain ⟨Aeq,Alow⟩ := growing_source_balance 5 2 1 A a r1
    (by decide) (by decide) (by decide) Abound abit r1bit reverse1 emit1 back1
  rw [Alow,Aeq] at tail1
  obtain ⟨B,b,_s2,_shape2,Bbound,bbit,reverse2,emit2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,r2bit,back2⟩ := tail2.outer_carry
  obtain ⟨Beq,Blow⟩ := growing_source_balance 2 8 a B b r2
    (by decide) (by decide) abit Bbound bbit r2bit reverse2 emit2 back2
  rw [Blow,Beq] at tail2
  obtain ⟨C,c,_s3,_shape3,_Cbound,cbit,reverse3,emit3,_tail3⟩ := overflow_uncons tail2
  have lower := (growing_output_bounds 8 b v C c bbit cbit reverse3 emit3).1
  omega

theorem actual_five_seven_ten_fourth_lower
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[5,7,10]) :
    7≤columnSum d n 3 := by
  apply Classical.byContradiction
  intro below
  have small : columnSum d n 3≤6 := by omega
  have room := accepted10150Ten[actual_room_five_of_three]
    t n 5 7 10 d can head (by decide) (by decide)
  have head4 := accepted10150Ten[prefix_three_four] (columnSum d n) 5 7 10 head
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[5,7,10,columnSum d n 3] → carry q K=0 := by
    intro q K ad fit image
    exact short_forward_nongrowing 5 [7,10,columnSum d n 3]
      (by decide) (by decide)
      (five_seven_ten_small_growing_impossible (columnSum d n 3) small)
      q K ad (by change 4≤K; exact fit) image
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 5 7 10 (columnSum d n 3) d room can head4 mode
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=7 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=10 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := accepted10150Ten[ng_cell] q R 0 0 0 5 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := accepted10150Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := accepted10150Ten[ng_cell] q R 1 0 1 7 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := accepted10150Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := accepted10150Ten[ng_cell] q R 2 1 1 10 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := accepted10150Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 3=[2,13,14] := by rw [prefix_three,q0,q1,q2]
  exact actual_two_thirteen_even_large_impossible (t-1) R 0 r
    (by omega) (by decide) canR source

theorem actual_ten_fifteen_zero_fourth_profile
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[10,15,0]) :
    columnSum d n 3=9 ∨ 15≤columnSum d n 3 := by
  apply Classical.byContradiction
  intro absent
  have small : columnSum d n 3<15 := by omega
  have room := accepted10150Ten[actual_room_five_of_three]
    t n 10 15 0 d can head (by decide) (by decide)
  have d0 : columnSum d n 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=15 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have wide : 6≤n := by
    apply Classical.byContradiction
    intro narrow
    have n5 : n=5 := by omega
    have adD : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
    have mirror := adD.2.2.2.1 1 (by omega)
    rw [show n-1-1=3 by omega,d1] at mirror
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
  have image3 := maps 3 (by omega)
  have image5 : wordPrefix (nextColumns q R) 5=
      [10,15,0,columnSum d n 3,nextColumns q R 4] := by
    rw [accepted10150Middle[prefix_five],image0,image1,image2,image3]
  have zero := accepted10150Middle[five_forward_nongrowing]
    10 15 0 (columnSum d n 3) (nextColumns q R 4) 9 0
    (by decide) (by decide)
    (ten_fifteen_growing_impossible 0 (columnSum d n 3) (nextColumns q R 4))
    q R ad roomR image5
  have cell0 := accepted10150Ten[ng_cell] q R 0 0 0 10 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) image0
  obtain ⟨q0,far1,low1⟩ := accepted10150Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := accepted10150Ten[ng_cell] q R 1 0 0 15 ad (by omega) zero low1 far1 image1
  obtain ⟨q1,far2,low2⟩ := accepted10150Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := accepted10150Ten[ng_cell] q R 2 0 1 0 ad (by omega) zero low2 far2 image2
  obtain ⟨q2,low3,far3⟩ := accepted10150Ten[ng_zero_one_zero] _ _ _ cell2
  have source : wordPrefix q 3=[5,7,10] := by rw [prefix_three,q0,q1,q2]
  have lower := actual_five_seven_ten_fourth_lower (t-1) R r canR source
  change 7≤q 3 at lower
  have cell3 := accepted10150Ten[ng_cell] q R 3 1 0 (columnSum d n 3) ad
    (by omega) zero low3 far3 image3
  obtain ⟨_bound,_aBit,_bBit,_low,_high,_emit⟩ := cell3
  omega

theorem actual_ten_fifteen_zero_three_family_impossible
    (t n c : Nat) (d : Nat → Nat) (cbit : c<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,15,0,3+9*c]) : False := by
  have d0 : columnSum d n 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=15 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=3+9*c := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[10,15,0] := by rw [prefix_three,d0,d1,d2]
  have profile := actual_ten_fifteen_zero_fourth_profile t n d can head3
  omega

#print axioms Direct196Overflow.BTenFifteenZeroFourth.actual_five_seven_ten_fourth_lower
#print axioms Direct196Overflow.BTenFifteenZeroFourth.actual_ten_fifteen_zero_fourth_profile
#print axioms Direct196Overflow.BTenFifteenZeroFourth.actual_ten_fifteen_zero_three_family_impossible
end Direct196Overflow.BTenFifteenZeroFourth
