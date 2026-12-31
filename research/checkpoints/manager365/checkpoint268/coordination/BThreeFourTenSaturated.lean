import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196TwoFourteenPZeroAOneObstruction
import P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming

/-! SOURCE_ONLY_UNCOMPILED.
New fourth-column saturation and terminal exclusions in the retained565
ancestry. M202's actual32 exclusion and M203's complete width-six actual34
profile are consumed directly. The width-five actual3410 boundary is
discharged separately; no accepted profile proof is copied or replayed.
-/
namespace Direct196Overflow.BThreeFourTenSaturated
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open _root_.Actual196FourteenSourceNineReturnSlice
  (overflow_uncons prefix_three first_three_of_four image_four
   growing_four_frame growing_actual_interior_balance actual_width_four_positive
   forward_head_gt_ten_nongrowing)
open _root_.Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted3410Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted3410M203[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming
  let space := `P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem growing_six_five_nine_fourth_lower
    (v : Nat) (s : List Nat) (tail : OverflowTail [5,9,v] s 15 1 1) :
    9≤v := by
  obtain ⟨A,a,_s1,_hs1,hA,ha,_hyA,hvA,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,_s2,_hs2,hB,hb,hyB,hvB,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,c,_s3,_hs3,_hC,hc,hyC,hvC,_tail3⟩ := overflow_uncons tail2
  have reverse : a=(A+b)/10 := hyB.symm
  have second : 5=(A+1)%10+(15+a)%10 := hvA
  obtain ⟨A9,_a0,b0⟩ := accepted3410M203[growing_six_five_second]
    A a b (by omega) (by omega) (by omega) reverse second
  have Alow : SevenColumn.carry A 1=1 := by
    rw [A9]
    rfl
  rw [Alow,A9,b0] at hvB
  change 9=(B+1)%10+9 at hvB
  have remainder : (B+1)%10=0 := by omega
  have B9 : B=9 := by omega
  rw [B9,b0] at hyC
  change (9+c)/10=0 at hyC
  have c0 : c=0 := by omega
  rw [Alow,B9,c0] at hvC
  change v=(C+1)%10+9 at hvC
  omega

private theorem actual_three_four_ten_room_six
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,4,10]) : 6≤n := by
  have room := accepted3410Ten[actual_room_five_of_three]
    t n 3 4 10 d can head (by decide) (by decide)
  by_cases wide : 6≤n
  · exact wide
  · have five : n=5 := by omega
    obtain ⟨r,R,canR,_next,maps,one,width⟩ :=
      _root_.Actual196TwoFourteenPZeroAOne.actual_three_even_growing_predecessor
        t n 4 10 d (by omega) (Or.inr rfl) can head
    let q := columnSum r R
    have ad : Admissible R q := canonical_admissible _ _ _ canR
    change carry q R=1 at one
    have four : R=4 := by omega
    have head4 := accepted3410Ten[prefix_three_four] (columnSum d n) 3 4 10 head
    have image := (image_four q R n d (by omega) maps).trans head4
    obtain ⟨q0,_tail⟩ := growing_four_frame 3 4 10 (columnSum d n 3)
      (by decide) (by decide) q R ad (by omega) one image
    change q 0=12 at q0
    have y1 : nextColumns q R 1=4 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) image
    have y2 : nextColumns q R 2=10 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) image
    have low1 : carry q 1=1 := by change (q 0+0)/10=1; rw [q0]
    have upper1 : carry q (R-1+1)=1 := by
      rw [show R-1+1=R by omega]
      exact one
    obtain ⟨q1,low2⟩ := growing_actual_interior_balance q R 1 3 1 1
      ad (by decide) (by omega) one (by decide) (by decide) (by decide)
      (by simpa using q0) low1 upper1 (by simpa using y1)
    change q 1=1+9*carry q (R-1) at q1
    change carry q 2=carry q (R-1) at low2
    have reflected := ad.2.2.2.1 1 (by omega)
    have q2 : q 2=q 1 := by
      simpa only [four,Nat.reduceSub] using reflected.symm
    have far2 : carry q (R-2)=carry q (R-1) := by
      simpa only [four,Nat.reduceSub] using low2
    have bit := carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1)
    have emission := accepted3410Ten[growing_emission]
      q R 2 ad (by decide) (by omega) one
    rw [y2,show (2 : Nat)-1=1 by decide,q2,q1,low2,far2] at emission
    rcases (show carry q (R-1)=0 ∨ carry q (R-1)=1 by omega) with h | h
    · rw [h] at emission
      simp at emission
    · rw [h] at emission
      simp at emission

private theorem growing_six_nine_zero_impossible
    (v : Nat) (s : List Nat) (tail : OverflowTail [9,0,v] s 15 1 1) :
    False := by
  obtain ⟨A,a,_s1,_hs1,hA,ha,hyA,hvA,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,_s2,_hs2,_hB,hb,hyB,hvB,_tail2⟩ := overflow_uncons tail1
  obtain ⟨Aform,Alow⟩ := growing_source_balance 6 3 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hyA hvA hyB
  rw [Alow,Aform] at hvB
  rw [Aform] at hyB
  have lower := (growing_output_bounds 3 a 0 B b ha hb hyB hvB).1
  omega

theorem actual_six_five_nine_fourth_ge_nine
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,5,9]) :
    9≤columnSum d n 3 := by
  have room5 := accepted3410Ten[actual_room_five_of_three]
    t n 6 5 9 d can head (by decide) (by decide)
  have adN : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have third : columnSum d n 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have room : 6≤n := by
    by_cases wide : 6≤n
    · exact wide
    · have center := adN.2.2.2.2 2 (by omega) (by omega)
      rw [third] at center
      simp at center
  have clock := actual_width_four_positive t n d (by omega) can
  obtain ⟨r,R,canR,next,maps⟩ :=
    ZeroGapASecondActual.previous_columns t n d clock can
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by unfold nextWidth; split <;> omega
  have roomR : 5≤R := by omega
  have head4 := accepted3410Ten[prefix_three_four] (columnSum d n) 6 5 9 head
  have image := (image_four q R n d (by omega) maps).trans head4
  have modes : carry q R=0 ∨ carry q R=1 := by
    have h := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
    omega
  rcases modes with zero | one
  · have y0 : nextColumns q R 0=6 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    have y1 : nextColumns q R 1=5 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) image
    have cell0 := accepted3410Ten[ng_cell] q R 0 0 0 6 ad (by omega)
      zero rfl (by simpa only [Nat.sub_zero] using zero) y0
    obtain ⟨q0raw,far1raw,low1⟩ := accepted3410Ten[ng_old_inverse]
      (q 0) 0 0 6 _ _ cell0 (by decide) (by decide) (by decide) (by decide)
    have q0 : q 0=3 := by simpa using q0raw
    have far1 : carry q (R-1)=0 := by simpa using far1raw
    have cell1 := accepted3410Ten[ng_cell] q R 1 0 0 5 ad (by omega)
      zero low1 far1 y1
    obtain ⟨q1raw,_far2,_low2⟩ := accepted3410Ten[ng_old_inverse]
      (q 1) 0 0 5 _ _ cell1 (by decide) (by decide) (by decide) (by decide)
    have q1 : q 1=2 := by simpa using q1raw
    exact False.elim
      (_root_.P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn.actual196_three_two_impossible
        (t-1) R r canR roomR q0 q1)
  · obtain ⟨_q0,tail⟩ := growing_four_frame 6 5 9 (columnSum d n 3)
      (by decide) (by decide) q R ad (by omega) one image
    exact growing_six_five_nine_fourth_lower _ _ tail

theorem actual_twelve_ten_eighteen_fourth_eq_eighteen
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,10,18]) :
    columnSum d n 3=18 := by
  have room := accepted3410Ten[actual_room_five_of_three]
    t n 12 10 18 d can head (by decide) (by decide)
  have head4 := accepted3410Ten[prefix_three_four] (columnSum d n) 12 10 18 head
  have mode : ∀ q R, Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[12,10,18,columnSum d n 3] → carry q R=0 := by
    intro q R ad _room image
    have first : nextColumns q R 0=12 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q R ad (by omega)
  obtain ⟨r,R,canR,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t n 12 10 18 (columnSum d n 3)
      d room can head4 mode
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change carry q R=0 at zero
  have image := (image_four q R n d (by omega) maps).trans head4
  have y0 : nextColumns q R 0=12 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have y1 : nextColumns q R 1=10 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have y2 : nextColumns q R 2=18 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have y3 : nextColumns q R 3=columnSum d n 3 := maps 3 (by omega)
  have cell0 := accepted3410Ten[ng_cell] q R 0 0 0 12 ad (by omega)
    zero rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0raw,far1raw,low1⟩ := accepted3410Ten[ng_old_inverse]
    (q 0) 0 0 12 _ _ cell0 (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=6 := by simpa using q0raw
  have far1 : carry q (R-1)=0 := by simpa using far1raw
  have cell1 := accepted3410Ten[ng_cell] q R 1 0 0 10 ad (by omega)
    zero low1 far1 y1
  obtain ⟨q1raw,far2raw,low2⟩ := accepted3410Ten[ng_old_inverse]
    (q 1) 0 0 10 _ _ cell1 (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=5 := by simpa using q1raw
  have far2 : carry q (R-2)=0 := by simpa using far2raw
  have cell2 := accepted3410Ten[ng_cell] q R 2 0 0 18 ad (by omega)
    zero low2 far2 y2
  obtain ⟨q2,low3,far3⟩ :=
    accepted3410Ten[ng_zero_zero_eighteen] (q 2) _ _ cell2
  have source : wordPrefix q 3=[6,5,9] := by rw [prefix_three,q0,q1,q2]
  have lower := actual_six_five_nine_fourth_ge_nine (t-1) R r canR source
  change 9≤q 3 at lower
  have cell3 := accepted3410Ten[ng_cell] q R 3 0 0 (columnSum d n 3)
    ad (by omega) zero low3 far3 y3
  obtain ⟨_q3Bound,_low4Bound,_far4Bound,low4,reverse,balance⟩ := cell3
  have q3 : q 3=9 := by omega
  rw [q3] at low4 reverse balance
  have f0 : carry q (R-(3+1))=0 := by omega
  have l0 : carry q (3+1)=0 := by simpa using low4
  rw [l0,f0] at balance
  simpa using balance

theorem actual_three_four_ten_fourth_eq_eighteen
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,4,10]) :
    columnSum d n 3=18 := by
  have room := actual_three_four_ten_room_six t n d can head
  have first : columnSum d n 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have second : columnSum d n 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have third : columnSum d n 2=10 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨_earlier,r,R,canR,_adR,_roomR,_oneR,_widthR,_shapeR,_smallerR,
    _nextR,_maps,a,c,e,_ha,_hc,he,_aPos,_cPos,_ePos,source2,_lows,_fars,
    _emit2,emit3,reverse,profiles⟩ :=
    _root_.P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming.actual196_three_four_growing_profile
      t n d can room first second
  have selected : a=1 ∧ columnSum r R 2=18 := by
    rcases profiles with h | h | h
    · have value := h.1
      omega
    · have value := h.1
      omega
    · exact ⟨h.2.1,h.2.2⟩
  have q0 : columnSum r R 0=12 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) source2
  have q1raw : columnSum r R 1=1+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) source2
  have q1 : columnSum r R 1=10 := by
    simpa only [selected.1,Nat.reduceMul,Nat.reduceAdd] using q1raw
  have source : wordPrefix (columnSum r R) 3=[12,10,18] := by
    rw [prefix_three,q0,q1,selected.2]
  have fourth := actual_twelve_ten_eighteen_fourth_eq_eighteen
    (t-1) R r canR source
  rw [fourth] at reverse
  have c1 : c=1 := by omega
  rw [fourth,selected.2,c1] at emit3
  simpa only [Nat.reduceAdd,Nat.reduceMod] using emit3

theorem actual_six_nine_zero_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,9,0]) :
    False := by
  have room := accepted3410Ten[actual_room_five_of_three]
    t n 6 9 0 d can head (by decide) (by decide)
  have head4 := accepted3410Ten[prefix_three_four] (columnSum d n) 6 9 0 head
  have mode : ∀ q R, Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[6,9,0,columnSum d n 3] → carry q R=0 := by
    intro q R ad roomR image
    by_cases zero : carry q R=0
    · exact zero
    · have bit := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
      have one : carry q R=1 := by omega
      obtain ⟨_q0,tail⟩ := growing_four_frame 6 9 0 (columnSum d n 3)
        (by decide) (by decide) q R ad roomR one image
      exact False.elim (growing_six_nine_zero_impossible _ _ tail)
  obtain ⟨r,R,canR,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t n 6 9 0 (columnSum d n 3)
      d room can head4 mode
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change carry q R=0 at zero
  have image := (image_four q R n d (by omega) maps).trans head4
  have y0 : nextColumns q R 0=6 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have y1 : nextColumns q R 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have y2 : nextColumns q R 2=0 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell0 := accepted3410Ten[ng_cell] q R 0 0 0 6 ad (by omega)
    zero rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0raw,far1raw,low1⟩ := accepted3410Ten[ng_old_inverse]
    (q 0) 0 0 6 _ _ cell0 (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=3 := by simpa using q0raw
  have far1 : carry q (R-1)=0 := by simpa using far1raw
  have cell1 := accepted3410Ten[ng_cell] q R 1 0 0 9 ad (by omega)
    zero low1 far1 y1
  obtain ⟨q1raw,low2,far2⟩ :=
    accepted3410Ten[ng_zero_zero_nine_bit] (q 1) _ _ 1 (by decide) cell1
  have q1 : q 1=4 := by simpa using q1raw
  have cell2 := accepted3410Ten[ng_cell] q R 2 0 1 0 ad (by omega)
    zero low2 far2 y2
  obtain ⟨q2,low3,far3⟩ := accepted3410Ten[ng_zero_one_zero] (q 2) _ _ cell2
  have source : wordPrefix q 3=[3,4,10] := by rw [prefix_three,q0,q1,q2]
  have fourth := actual_three_four_ten_fourth_eq_eighteen (t-1) R r canR source
  change q 3=18 at fourth
  have cell3 := accepted3410Ten[ng_cell] q R 3 1 0 (columnSum d n 3)
    ad (by omega) zero low3 far3 (maps 3 (by omega))
  obtain ⟨_q3Bound,_low4Bound,_far4Bound,_low4,reverse,_balance⟩ := cell3
  rw [fourth] at reverse
  omega

theorem actual_twelve_eighteen_small_impossible
    (t n v : Nat) (d : Nat → Nat) (bit : v<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,18,v]) :
    False := by
  have room := accepted3410Ten[actual_room_five_of_three]
    t n 12 18 v d can head (by omega) (by omega)
  have head4 := accepted3410Ten[prefix_three_four] (columnSum d n) 12 18 v head
  have mode : ∀ q R, Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[12,18,v,columnSum d n 3] → carry q R=0 := by
    intro q R ad _room image
    have first : nextColumns q R 0=12 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q R ad (by omega)
  obtain ⟨r,R,canR,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t n 12 18 v (columnSum d n 3)
      d room can head4 mode
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change carry q R=0 at zero
  have image := (image_four q R n d (by omega) maps).trans head4
  have y0 : nextColumns q R 0=12 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have y1 : nextColumns q R 1=18 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have y2 : nextColumns q R 2=v :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell0 := accepted3410Ten[ng_cell] q R 0 0 0 12 ad (by omega)
    zero rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0raw,far1raw,low1⟩ := accepted3410Ten[ng_old_inverse]
    (q 0) 0 0 12 _ _ cell0 (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=6 := by simpa using q0raw
  have far1 : carry q (R-1)=0 := by simpa using far1raw
  have cell1 := accepted3410Ten[ng_cell] q R 1 0 0 18 ad (by omega)
    zero low1 far1 y1
  obtain ⟨q1,low2,far2⟩ :=
    accepted3410Ten[ng_zero_zero_eighteen] (q 1) _ _ cell1
  have cell2 := accepted3410Ten[ng_cell] q R 2 0 0 v ad (by omega)
    zero low2 far2 y2
  have q2 : q 2=0 := by
    rcases (show v=0 ∨ v=1 by omega) with v0 | v1
    · rw [v0] at cell2
      exact (accepted3410Ten[ng_zero_zero_zero] (q 2) _ _ cell2).1
    · rw [v1] at cell2
      obtain ⟨source,_far,_low⟩ := accepted3410Ten[ng_old_inverse]
        (q 2) 0 0 1 _ _ cell2 (by decide) (by decide) (by decide) (by decide)
      simpa using source
  have source : wordPrefix q 3=[6,9,0] := by rw [prefix_three,q0,q1,q2]
  exact actual_six_nine_zero_impossible (t-1) R r canR source

#print axioms Direct196Overflow.BThreeFourTenSaturated.actual_six_five_nine_fourth_ge_nine
#print axioms Direct196Overflow.BThreeFourTenSaturated.actual_twelve_ten_eighteen_fourth_eq_eighteen
#print axioms Direct196Overflow.BThreeFourTenSaturated.actual_three_four_ten_fourth_eq_eighteen
#print axioms Direct196Overflow.BThreeFourTenSaturated.actual_six_nine_zero_impossible
#print axioms Direct196Overflow.BThreeFourTenSaturated.actual_twelve_eighteen_small_impossible

end Direct196Overflow.BThreeFourTenSaturated
