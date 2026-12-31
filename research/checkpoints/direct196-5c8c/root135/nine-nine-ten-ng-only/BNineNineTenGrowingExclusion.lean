import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED.
Exclude the actual growing predecessor arm of [9,9,10,3+9b].
Retain the SAME canonical nongrowing predecessor and all remaining bit cases.
-/
namespace Direct196Overflow.BNineNineTenGrowingExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
open _root_.Actual196FourteenSourceNineReturnSlice
  (prefix_four first_three_of_four image_four overflow_uncons short_forward_nongrowing
   growing_four_frame nongrowing_eighteen_upper_one_impossible)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open _root_.Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation forward_head_gt_ten_nongrowing nongrowing_prefix)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
macro "accepted9910Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩
macro "accepted9910Eighteen[" n:ident "]" : term => do
  let supplier := `P196.Actual196FourteenSourceEighteenBranch
  let space := `Actual196FourteenSourceEighteenBranch
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem four_ten_one_growing_impossible (s : List Nat)
    (raw : OverflowTail [10,1,18] s 13 1 1) : False := by
  obtain ⟨a,z,s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons raw
  obtain ⟨r,hr,back⟩ := tail.outer_carry
  obtain ⟨source,low⟩ := growing_source_balance 4 6 1 a z r
    (by decide) (by decide) (by decide) ha hz hr hy hv back
  rw [low] at tail
  obtain ⟨c,w,s2,_hs2,_hc,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  rw [source] at hy2 hv2
  have bound := growing_output_bounds 6 z 1 c w hz hw hy2 hv2
  omega

private theorem four_ten_one_eighteen_nongrowing_impossible
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[4,10,1,18]) : False := by
  have y0 : nextColumns q R 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=10 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=1 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=18 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted9910Ten[ng_cell] q R 0 0 0 4 ad (by omega) zero
    (by rfl) (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨_source0,far1,low1⟩ := accepted9910Ten[ng_old_inverse]
    (q 0) 0 0 4 (carry q 1) (carry q (R-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  change carry q (R-1)=0 at far1
  have cell1 := accepted9910Ten[ng_cell] q R 1 0 0 10 ad (by omega) zero low1 far1 y1
  obtain ⟨_source1,far2,low2⟩ := accepted9910Ten[ng_old_inverse]
    (q 1) 0 0 10 (carry q 2) (carry q (R-2)) cell1
    (by decide) (by decide) (by decide) (by decide)
  change carry q (R-2)=0 at far2
  have cell2 := accepted9910Ten[ng_cell] q R 2 0 0 1 ad (by omega) zero low2 far2 y2
  obtain ⟨_source2,far3,low3⟩ := accepted9910Ten[ng_old_inverse]
    (q 2) 0 0 1 (carry q 3) (carry q (R-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  change carry q (R-3)=1 at far3
  have reverse := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
  rw [far3,show R-1-3=R-4 by omega] at reverse
  have emission := folded_emission_no_overflow q R 3 (by omega) ad.2.2.2.1 zero
  rw [y3,low3,show R-1-3=R-4 by omega] at emission
  exact nongrowing_eighteen_upper_one_impossible (q 3) (carry q (R-4))
    (by have hh := ad.2.2.1 3 (by omega); omega)
    (by have hh := carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4); omega)
    reverse.symm emission

theorem actual_four_ten_one_eighteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[4,10,1,18]) : False := by
  have room := accepted9910Ten[actual_room_five_of_three] t n 4 10 1 d can
    (first_three_of_four (columnSum d n) 4 10 1 18 head) (by decide) (by decide)
  have mode : ∀ q R,Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[4,10,1,18] → carry q R=0 := by
    intro q R ad size image
    exact short_forward_nongrowing 4 [10,1,18] (by decide) (by decide)
      four_ten_one_growing_impossible q R ad size image
  obtain ⟨r,R,canR,_width,_next,maps,zero,_raw⟩ :=
    actual_nongrowing_four_relation t n 4 10 1 18 d room can head mode
  have ad := canonical_admissible _ _ _ canR
  exact four_ten_one_eighteen_nongrowing_impossible (columnSum r R) R ad
    (by omega) zero ((image_four (columnSum r R) R n d (by omega) maps).trans head)

private theorem nine_zero_growing_impossible (s : List Nat)
    (raw : OverflowTail [0,4,16] s 18 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons raw
  have bound := growing_output_bounds 9 1 0 a z (by decide) hz hy hv
  omega

private theorem nongrowing_nine_zero_four_sixteen_source
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[9,0,4,16]) :
    wordPrefix q 4=[4,10,1,18] := by
  have y0 : nextColumns q R 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=4 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted9910Ten[ng_cell] q R 0 0 0 9 ad (by omega) zero
    (by rfl) (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,low1,far1⟩ := accepted9910Ten[ng_zero_zero_nine_bit]
    (q 0) (carry q 1) (carry q (R-1)) 1 (by decide) cell0
  change q 0=4 at source0
  have cell1 := accepted9910Ten[ng_cell] q R 1 0 1 0 ad (by omega) zero low1 far1 y1
  obtain ⟨source1,low2,far2⟩ := accepted9910Ten[ng_zero_one_zero]
    (q 1) (carry q 2) (carry q (R-2)) cell1
  have cell2 := accepted9910Ten[ng_cell] q R 2 1 0 4 ad (by omega) zero low2 far2 y2
  obtain ⟨source2,far3,low3⟩ := accepted9910Ten[ng_old_inverse]
    (q 2) 1 0 4 (carry q 3) (carry q (R-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=1 at source2
  change carry q (R-3)=1 at far3
  have cell3 := accepted9910Ten[ng_cell] q R 3 0 1 16 ad (by omega) zero low3 far3 y3
  obtain ⟨source3,_far4,_low4⟩ := accepted9910Ten[ng_old_inverse]
    (q 3) 0 1 16 (carry q 4) (carry q (R-4)) cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=18 at source3
  rw [prefix_four,source0,source1,source2,source3]

theorem actual_nine_zero_four_sixteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[9,0,4,16]) : False := by
  have room := accepted9910Ten[actual_room_five_of_three] t n 9 0 4 d can
    (first_three_of_four (columnSum d n) 9 0 4 16 head) (by decide) (by decide)
  have mode : ∀ q R,Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[9,0,4,16] → carry q R=0 := by
    intro q R ad size image
    exact short_forward_nongrowing 9 [0,4,16] (by decide) (by decide)
      nine_zero_growing_impossible q R ad size image
  obtain ⟨r,R,canR,_width,_next,maps,zero,_raw⟩ :=
    actual_nongrowing_four_relation t n 9 0 4 16 d room can head mode
  have ad := canonical_admissible _ _ _ canR
  have source := nongrowing_nine_zero_four_sixteen_source (columnSum r R) R ad
    (by omega) zero ((image_four (columnSum r R) R n d (by omega) maps).trans head)
  exact actual_four_ten_one_eighteen_impossible (t-1) R r canR source

private theorem nongrowing_eighteen_zero_nine_thirteen_source
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[18,0,9,13]) :
    wordPrefix q 4=[9,0,4,16] := by
  have y0 : nextColumns q R 0=18 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=13 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have reverse0 := (folded_carry_transition q R 0 (by omega) ad.2.2.2.1).2
  simp only [Nat.sub_zero,zero] at reverse0
  have emission0 := folded_emission_no_overflow q R 0 (by omega) ad.2.2.2.1 zero
  rw [y0] at emission0
  change 18=lowDigit (q 0) 0+lowDigit (q 0) (carry q (R-1)) at emission0
  obtain ⟨source0,far1,low1raw⟩ := accepted9910Eighteen[nongrowing_eighteen_source]
    (q 0) 0 0 (carry q (R-1))
    (by have hh := ad.2.2.1 0 (by omega); omega) (by decide)
    (by have hh := carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1); omega)
    reverse0.symm emission0
  change q 0=9 at source0
  change carry q (R-1)=0 at far1
  have low1 : carry q 1=0 := low1raw
  have cell1 := accepted9910Ten[ng_cell] q R 1 0 0 0 ad (by omega) zero low1 far1 y1
  obtain ⟨source1,low2,far2⟩ := accepted9910Ten[ng_zero_zero_zero]
    (q 1) (carry q 2) (carry q (R-2)) cell1
  have cell2 := accepted9910Ten[ng_cell] q R 2 0 0 9 ad (by omega) zero low2 far2 y2
  obtain ⟨source2,low3,far3⟩ := accepted9910Ten[ng_zero_zero_nine_bit]
    (q 2) (carry q 3) (carry q (R-3)) 1 (by decide) cell2
  change q 2=4 at source2
  have cell3 := accepted9910Ten[ng_cell] q R 3 0 1 13 ad (by omega) zero low3 far3 y3
  obtain ⟨source3,_far4,_low4⟩ := accepted9910Ten[ng_old_inverse]
    (q 3) 0 1 13 (carry q 4) (carry q (R-4)) cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=16 at source3
  rw [prefix_four,source0,source1,source2,source3]

theorem actual_eighteen_zero_nine_thirteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[18,0,9,13]) : False := by
  have room := accepted9910Ten[actual_room_five_of_three] t n 18 0 9 d can
    (first_three_of_four (columnSum d n) 18 0 9 13 head) (by decide) (by decide)
  have mode : ∀ q R,Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[18,0,9,13] → carry q R=0 := by
    intro q R ad _size image
    have first : nextColumns q R 0=18 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q R ad (by omega)
  obtain ⟨r,R,canR,_width,_next,maps,zero,_raw⟩ :=
    actual_nongrowing_four_relation t n 18 0 9 13 d room can head mode
  have ad := canonical_admissible _ _ _ canR
  have source := nongrowing_eighteen_zero_nine_thirteen_source (columnSum r R) R ad
    (by omega) zero ((image_four (columnSum r R) R n d (by omega) maps).trans head)
  exact actual_nine_zero_four_sixteen_impossible (t-1) R r canR source

private theorem nine_nine_ten_growing_source
    (b : Nat) (bbit : b<2) (q : Nat → Nat) (R : Nat)
    (ad : Admissible R q) (room : 4≤R) (one : carry q R=1)
    (head : wordPrefix (nextColumns q R) 4=[9,9,10,3+9*b]) :
    b=0 ∧ wordPrefix q 4=[18,0,9,13] := by
  obtain ⟨first,_raw⟩ := growing_four_frame 9 9 10 (3+9*b)
    (by decide) (by decide) q R ad room one head
  change q 0=18 at first
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [first]
  have y1 : nextColumns q R 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=10 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=3+9*b := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have e1 := accepted9910Ten[growing_emission] q R 1 ad (by decide) (by omega) one
  have e2 := accepted9910Ten[growing_emission] q R 2 ad (by decide) (by omega) one
  have e3 := accepted9910Ten[growing_emission] q R 3 ad (by decide) (by omega) one
  rw [y1] at e1
  rw [y2] at e2
  rw [y3] at e3
  obtain ⟨step1,back1⟩ := folded_carry_transition q R 1 (by omega) ad.2.2.2.1
  obtain ⟨step2,back2⟩ := folded_carry_transition q R 2 (by omega) ad.2.2.2.1
  obtain ⟨step3,back3⟩ := folded_carry_transition q R 3 (by omega) ad.2.2.2.1
  have x1 := ad.2.2.1 1 (by omega)
  have x2 := ad.2.2.1 2 (by omega)
  have x3 := ad.2.2.1 3 (by omega)
  have h1 := carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1)
  have h2 := carry_bounded q R ad.2.2.1 (R-2) (Nat.sub_le R 2)
  have h3 := carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3)
  have h4 := carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4)
  simp only [Nat.sub_sub,Nat.reduceAdd,low1] at step1 back1 step2 back2 step3 back3
  simp only [Nat.reduceAdd,Nat.reduceSub,first,low1] at e1 e2 e3
  have front : q 1=0 ∧ carry q 2=0 ∧ carry q (R-1)=0 ∧
      q 2=9 ∧ carry q 3=0 ∧ carry q (R-2)=1 ∧ carry q (R-3)=1 := by
    omega
  obtain ⟨source1,low2,far1,source2,low3,far2,far3⟩ := front
  rw [source2,low3,far3] at e3
  rw [far3] at back3
  have finish : b=0 ∧ q 3=13 := by omega
  obtain ⟨bzero,source3⟩ := finish
  refine ⟨bzero,?_⟩
  rw [prefix_four,first,source1,source2,source3]

private theorem nine_nine_ten_nongrowing_ports
    (b : Nat) (bbit : b<2) (q : Nat → Nat) (R : Nat)
    (ad : Admissible R q) (room : 4≤R) (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[9,9,10,3+9*b]) :
    ∃ e,e<2 ∧ wordPrefix q 4=[4,9+5*e,15-e,1+4*b+10*e] ∧
      wordPrefix (fun i => carry q (i+1)) 4=[0,e,1,e] ∧
      wordPrefix (fun i => carry q (R-(i+1))) 4=[1,1,e,b] := by
  have y0 : nextColumns q R 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=10 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=3+9*b := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted9910Ten[ng_cell] q R 0 0 0 9 ad (by omega) zero
    (by rfl) (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,low1,far1⟩ := accepted9910Ten[ng_zero_zero_nine_bit]
    (q 0) (carry q 1) (carry q (R-1)) 1 (by decide) cell0
  change q 0=4 at source0
  have cell1 := accepted9910Ten[ng_cell] q R 1 0 1 9 ad (by omega) zero low1 far1 y1
  obtain ⟨far2,sourceCases⟩ := accepted9910Ten[ng_zero_one_nine]
    (q 1) (carry q 2) (carry q (R-2)) cell1
  let e := carry q 2
  have ebit : e<2 := by
    change carry q 2<2
    have hh := carry_bounded q R ad.2.2.1 2 (by omega)
    omega
  have source1 : q 1=9+5*e := by
    change q 1=9+5*carry q 2
    rcases sourceCases with hh | hh <;> omega
  have low2 : carry q 2=e := rfl
  have cell2 := accepted9910Ten[ng_cell] q R 2 e 1 10 ad (by omega) zero low2 far2 y2
  obtain ⟨source2raw,far3raw,low3⟩ := accepted9910Ten[ng_old_inverse]
    (q 2) e 1 10 (carry q 3) (carry q (R-3)) cell2
    (by decide) (by decide) (by decide) ebit
  have source2 : q 2=15-e := by omega
  have far3 : carry q (R-3)=e := by omega
  have cell3 := accepted9910Ten[ng_cell] q R 3 1 e (3+9*b) ad (by omega) zero low3 far3 y3
  obtain ⟨source3raw,far4raw,low4⟩ := accepted9910Ten[ng_old_inverse]
    (q 3) 1 e (3+9*b) (carry q 4) (carry q (R-4)) cell3
    (by omega) (by omega) (by omega) (by decide)
  have source3 : q 3=1+4*b+10*e := by omega
  have far4 : carry q (R-4)=b := by omega
  refine ⟨e,ebit,?_,?_,?_⟩
  · rw [prefix_four,source0,source1,source2,source3]
  · change [carry q 1,carry q 2,carry q 3,carry q 4]=[0,e,1,e]
    rw [low1,low2,low3,low4]
  · change [carry q (R-1),carry q (R-2),carry q (R-3),carry q (R-4)]=[1,1,e,b]
    rw [far1,far2,far3,far4]
 
def NineNineTenEarlierAt (t n b : Nat) (d : Nat → Nat) : Prop :=
  b<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[9,9,10,3+9*b] ∧ 5≤n ∧ 3≤t ∧
  ∃ (r : Nat → Nat) (e : Nat),
    Canonical (orbit 196 (t-1)) r n ∧ Admissible n (columnSum r n) ∧
    nextWidth (columnSum r n) n=n ∧
    (∀ i,i<n → nextColumns (columnSum r n) n i=columnSum d n i) ∧
    carry (columnSum r n) n=0 ∧
    NoOverflow [9,9,10,3+9*b] (wordPrefix (columnSum r n) 4) 0 0 ∧
    e<2 ∧ wordPrefix (columnSum r n) 4=[4,9+5*e,15-e,1+4*b+10*e] ∧
    wordPrefix (fun i => carry (columnSum r n) (i+1)) 4=[0,e,1,e] ∧
    wordPrefix (fun i => carry (columnSum r n) (n-(i+1))) 4=[1,1,e,b]

theorem actual_nine_nine_ten_three_twelve_nongrowing_history
    (t n b : Nat) (d : Nat → Nat) (bbit : b<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[9,9,10,3+9*b]) :
    NineNineTenEarlierAt t n b d := by
  have room := accepted9910Ten[actual_room_five_of_three] t n 9 9 10 d can
    (first_three_of_four (columnSum d n) 9 9 10 (3+9*b) head) (by decide) (by decide)
  have clock := _root_.Actual196FourteenSourceNineReturnSlice.actual_width_five_three
    t n d room can
  obtain ⟨r,R,canR,next,maps⟩ :=
    _root_.Direct196Overflow.ZeroGapASecondActual.previous_columns t n d (by omega) can
  have ad : Admissible R (columnSum r R) := canonical_admissible _ _ _ canR
  have image : wordPrefix (nextColumns (columnSum r R) R) 4=[9,9,10,3+9*b] :=
    (image_four (columnSum r R) R n d (by omega) maps).trans head
  have zero : carry (columnSum r R) R=0 := by
    by_cases hz : carry (columnSum r R) R=0
    · exact hz
    · have bound := carry_bounded (columnSum r R) R ad.2.2.1 R (Nat.le_refl R)
      have one : carry (columnSum r R) R=1 := by omega
      have width : R+1=n := by simpa [nextWidth,one] using next
      obtain ⟨_bzero,source⟩ := nine_nine_ten_growing_source b bbit
        (columnSum r R) R ad (by omega) one image
      exact False.elim (actual_eighteen_zero_nine_thirteen_impossible (t-1) R r canR source)
  have width : R=n := by simpa [nextWidth,zero] using next
  subst R
  obtain ⟨e,ebit,source,lows,fars⟩ := nine_nine_ten_nongrowing_ports b bbit
    (columnSum r n) n ad (by omega) zero image
  have raw := nongrowing_prefix (columnSum r n) n 4 [9,9,10,3+9*b] ad
    (by omega) zero image
  exact ⟨bbit,can,head,room,clock,r,e,canR,ad,next,maps,zero,raw,ebit,source,lows,fars⟩

end Direct196Overflow.BNineNineTenGrowingExclusion
#print axioms Direct196Overflow.BNineNineTenGrowingExclusion.actual_four_ten_one_eighteen_impossible
#print axioms Direct196Overflow.BNineNineTenGrowingExclusion.actual_nine_zero_four_sixteen_impossible
#print axioms Direct196Overflow.BNineNineTenGrowingExclusion.actual_eighteen_zero_nine_thirteen_impossible
#print axioms Direct196Overflow.BNineNineTenGrowingExclusion.actual_nine_nine_ten_three_twelve_nongrowing_history
#print axioms Direct196Overflow.BNineNineTenGrowingExclusion.NineNineTenEarlierAt
