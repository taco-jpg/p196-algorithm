import Lean
import P196.Direct196Overflow.BFiveNineFiveFourteenReturn

/-! SOURCE_ONLY_UNCOMPILED_PENDING_59514.
The291216 neutral-nine arm is impossible. Its growing source begins
[11,7+9a,5+9b], so its fourth output cannot exceed15. Its nongrowing
source is[1,4,16], excluded by an EXISTING accepted theorem. This new
exclusion selects a=1 in the SAME complete59514 source history.
-/
namespace Direct196Overflow.BFiveNineFiveFourteenSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_three actual_width_four_positive short_forward_nongrowing
   two_nine_twelve_nongrowing_source actual_one_four_sixteen_impossible)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "twoNineTwelveRoomFive" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.actual_room_five_of_three))

private theorem growing_two_nine_twelve_sixteen_impossible
    (s : List Nat) (tail0 : OverflowTail [9,12,16] s 11 1 1) : False := by
  obtain ⟨A,a,_s1,_shape1,Abound,abit,reverse0,emission1,tail1⟩ := overflow_uncons tail0
  obtain ⟨B,b,_s2,_shape2,Bbound,bbit,reverse1,emission2,tail2⟩ := overflow_uncons tail1
  obtain ⟨Avalue,Alow⟩ := growing_source_balance 2 7 1 A a b
    (by decide) (by decide) (by decide) Abound abit bbit reverse0 emission1 reverse1
  rw [Alow,Avalue] at emission2
  rw [Avalue] at reverse1
  obtain ⟨C,f,_s3,_shape3,_Cbound,fbit,reverse2,emission3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨Bvalue,Blow⟩ := growing_source_balance 7 5 a B b f
    (by decide) (by decide) abit Bbound bbit fbit reverse1 emission2 reverse2
  rw [Alow,Blow,Bvalue] at emission3
  rw [Bvalue] at reverse2
  have upper := (growing_output_bounds 5 b 16 C f bbit fbit reverse2 emission3).2
  omega

private theorem mode_two_nine_twelve_sixteen
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (head : wordPrefix (nextColumns q K) 4=[2,9,12,16]) : carry q K=0 := by
  exact short_forward_nongrowing 2 [9,12,16] (by decide) (by decide)
    growing_two_nine_twelve_sixteen_impossible q K ad (by change 4≤K; exact room) head

theorem actual_two_nine_twelve_sixteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[2,9,12,16]) : False := by
  have d0 : columnSum d n 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=12 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have current3 : wordPrefix (columnSum d n) 3=[2,9,12] := by rw [prefix_three,d0,d1,d2]
  have room := twoNineTwelveRoomFive t n 2 9 12 d can current3 (by decide) (by decide)
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 2 9 12 16 d room can head
      mode_two_nine_twelve_sixteen
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have roomR : 5≤R := by omega
  have image3 := (Actual196FourteenSourceNineReturnSlice.image_three
    q R n d (by omega) maps).trans current3
  have trace := Actual196FourteenSourceNineReturnSlice.nongrowing_prefix
    q R 3 [2,9,12] ad (by omega) zero image3
  have source : wordPrefix q 3=[1,4,16] := two_nine_twelve_nongrowing_source _ trace
  exact actual_one_four_sixteen_impossible (t-1) R r
    (actual_width_four_positive (t-1) R r (by omega) canR) (by omega) canR source

def FiveNineFiveFourteenSelectedAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[5,9,5,14] ∧
  7≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a : Nat),
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ a<2 ∧
    wordPrefix (columnSum r R) 4=[2,9+5*a,12,16-10*a] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1-a ∧
    carry (columnSum r R) 4=1-a ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,a,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,1-a,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,1-a,1,-1,true⟩ ∧
    NoOverflow [5,9,5,14] (wordPrefix (columnSum r R) 4) 0 0) ∧ a=1

theorem refine_five_nine_five_fourteen_history
    (t n : Nat) (d : Nat → Nat)
    (history : _root_.Direct196Overflow.BFiveNineFiveFourteenReturn.FiveNineFiveFourteenEarlierAt t n d) :
    FiveNineFiveFourteenSelectedAt t n d := by
  obtain ⟨can,head,room,clock,r,R,a,body⟩ := history
  have kept := body
  rcases body with ⟨canR,_adR,_roomR,_clockR,_width,_next,_maps,_zero,abit,source,_rest⟩
  have selected : a=1 := by
    by_cases zero : a=0
    · have bad : wordPrefix (columnSum r R) 4=[2,9,12,16] := by
        simpa only [zero,Nat.reduceMul,Nat.reduceAdd,Nat.sub_zero] using source
      exact False.elim (actual_two_nine_twelve_sixteen_impossible (t-1) R r canR bad)
    · omega
  exact ⟨can,head,room,clock,r,R,a,kept,selected⟩

theorem previous_five_nine_five_fourteen_selected
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,9,5,14]) :
    FiveNineFiveFourteenSelectedAt t n d := by
  exact refine_five_nine_five_fourteen_history t n d
    (_root_.Direct196Overflow.BFiveNineFiveFourteenReturn.previous_five_nine_five_fourteen t n d can head)

#print axioms Direct196Overflow.BFiveNineFiveFourteenSelectedReturn.actual_two_nine_twelve_sixteen_impossible
#print axioms Direct196Overflow.BFiveNineFiveFourteenSelectedReturn.refine_five_nine_five_fourteen_history
#print axioms Direct196Overflow.BFiveNineFiveFourteenSelectedReturn.previous_five_nine_five_fourteen_selected
#print axioms Direct196Overflow.BFiveNineFiveFourteenSelectedReturn.FiveNineFiveFourteenSelectedAt
end Direct196Overflow.BFiveNineFiveFourteenSelectedReturn
