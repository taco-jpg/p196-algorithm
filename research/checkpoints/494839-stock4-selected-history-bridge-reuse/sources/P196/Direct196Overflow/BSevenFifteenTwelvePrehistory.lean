import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196TwoFourteenPZeroAOneFiveFiveThree

/-! SOURCE_ONLY_UNCOMPILED.
The exact nongrowing prehistory of the saturated687 predecessor [15,11,5,9].
Both neutral-nine source alternatives remain. Existing inverse, neutral-cell,
actual-predecessor and physical-cut utilities are called directly.
-/
namespace Direct196Overflow.BSevenFifteenTwelvePrehistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow lowDigit)
open _root_.Actual196FourteenSourceNineReturnSlice
  (prefix_four first_three_of_four image_four forward_head_gt_ten_nongrowing
   actual_width_five_three)
open _root_.Actual196FourteenSourceEighteenZeroReturn (actual_nongrowing_four_relation)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted71512Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩
macro "accepted71512Five[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneFiveFiveThree
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def FifteenElevenFiveNineHistory (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[15,11,5,9] ∧ 8≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R b : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ 3≤t-1 ∧ b<2 ∧
    (R=8 → b=0) ∧ (b=1 → 9≤R) ∧
    (R=9 → columnSum r R 4≤8 ∧ columnSum r R 4%2=0) ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 4=[7,15,12,4+5*b] ∧
    NoOverflow [15,11,5,9] (wordPrefix (columnSum r R) 4) 0 0 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=b ∧ carry (columnSum r R) (R-4)=0 ∧
    SevenColumn.carry (4+5*b) 0=0 ∧
    9=lowDigit (4+5*b) 1+lowDigit (4+5*b) 0 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,b,0,-1,true⟩

private theorem actual_fifteen_eleven_five_nine_room
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[15,11,5,9]) : 8≤n := by
  have head3 := first_three_of_four (columnSum d n) 15 11 5 9 head
  have room := accepted71512Ten[actual_room_five_of_three]
    t n 15 11 5 d can head3 (by decide) (by decide)
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have second : columnSum d n 1=11 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have third : columnSum d n 2=5 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have fourth : columnSum d n 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  by_cases wide : 8≤n
  · exact wide
  · rcases (show n=5 ∨ n=6 ∨ n=7 by omega) with five | six | seven
    · have h := ad.2.2.2.1 3 (by omega)
      rw [show n-1-3=1 by omega,fourth,second] at h
      omega
    · have h := ad.2.2.2.1 3 (by omega)
      rw [show n-1-3=2 by omega,fourth,third] at h
      omega
    · have h := ad.2.2.2.2 3 (by omega) (by omega)
      rw [fourth] at h
      have bad : (1 : Nat)=0 := by simpa only [Nat.reduceMod] using h
      omega

theorem actual_fifteen_eleven_five_nine_history
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[15,11,5,9]) :
    FifteenElevenFiveNineHistory t n d := by
  have room := actual_fifteen_eleven_five_nine_room t n d can head
  have mode : ∀ q R, Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[15,11,5,9] → carry q R=0 := by
    intro q R ad _room image
    have first : nextColumns q R 0=15 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q R ad (by omega)
  obtain ⟨r,R,canR,width,next,maps,zero,no⟩ :=
    actual_nongrowing_four_relation t n 15 11 5 9 d (by omega) can head mode
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have roomR : 8≤R := by omega
  have image := (image_four q R n d (by omega) maps).trans head
  have y0 : nextColumns q R 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have y1 : nextColumns q R 1=11 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have y2 : nextColumns q R 2=5 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have y3 : nextColumns q R 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have cell0 := accepted71512Ten[ng_cell] q R 0 0 0 15 ad
    (by omega) zero rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,reverse0,forward0⟩ :=
    accepted71512Ten[ng_old_inverse] (q 0) 0 0 15
      (carry q 1) (carry q (R-1)) cell0
      (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=7 := by simpa using source0
  have far1 : carry q (R-1)=1 := by simpa using reverse0
  have low1 : carry q 1=0 := forward0
  have cell1 := accepted71512Ten[ng_cell] q R 1 0 1 11 ad
    (by omega) zero low1 far1 y1
  obtain ⟨source1,reverse1,forward1⟩ :=
    accepted71512Ten[ng_old_inverse] (q 1) 0 1 11
      (carry q 2) (carry q (R-2)) cell1
      (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=15 := by simpa using source1
  have far2 : carry q (R-2)=1 := by simpa using reverse1
  have low2 : carry q 2=1 := forward1
  have cell2 := accepted71512Ten[ng_cell] q R 2 1 1 5 ad
    (by omega) zero low2 far2 y2
  obtain ⟨source2,reverse2,forward2⟩ :=
    accepted71512Ten[ng_old_inverse] (q 2) 1 1 5
      (carry q 3) (carry q (R-3)) cell2
      (by decide) (by decide) (by decide) (by decide)
  have q2 : q 2=12 := by simpa using source2
  have far3 : carry q (R-3)=0 := by simpa using reverse2
  have low3 : carry q 3=1 := forward2

  have cell3 := accepted71512Ten[ng_cell] q R 3 1 0 9 ad
    (by omega) zero low3 far3 y3
  obtain ⟨hD,hb,hz,low4Raw,high4Raw,balance⟩ := cell3
  have reverse : SevenColumn.carry (q 3) (carry q (R-4))=0 := high4Raw.symm
  have emission : 9=lowDigit (q 3) 1+lowDigit (q 3) (carry q (R-4)) := by
    simp only [SevenColumn.lowDigit]
    omega
  obtain ⟨far4,choices⟩ := accepted71512Five[nine_lower_zero_choices]
    (q 3) (carry q (R-4)) (by omega) (by omega) reverse emission
  let b := carry q 4
  have bbit : b<2 := by
    change carry q 4<2
    omega
  have q3 : q 3=4+5*b := by
    rcases choices with four | nine
    · have b0 : b=0 := by
        change (q 3+carry q 3)/10=0
        rw [four,low3]
      simpa only [b0,Nat.mul_zero,Nat.add_zero] using four
    · have b1 : b=1 := by
        change (q 3+carry q 3)/10=1
        rw [nine,low3]
      simpa only [b1,Nat.mul_one,Nat.reduceAdd] using nine
  have source : wordPrefix q 4=[7,15,12,4+5*b] := by
    rw [prefix_four,q0,q1,q2,q3]
  have low4 : carry q 4=b := rfl
  have back : SevenColumn.carry (4+5*b) 0=0 := by
    rw [q3,far4] at reverse
    exact reverse
  have out : 9=lowDigit (4+5*b) 1+lowDigit (4+5*b) 0 := by
    rw [q3,far4] at emission
    exact emission

  have corner : R=8 → b=0 := by
    intro eight
    change carry q 4=0
    simpa only [show R-4=4 by omega] using far4
  have larger : b=1 → 9≤R := by
    intro b1
    by_cases wide : 9≤R
    · exact wide
    · have eight : R=8 := by omega
      have b0 := corner eight
      omega
  have middle : R=9 → q 4≤8 ∧ q 4%2=0 := by
    intro nine
    have terminal : carry q 5=0 := by
      simpa only [show R-4=5 by omega] using far4
    change (q 4+carry q 4)/10=0 at terminal
    have even := ad.2.2.2.2 4 (by omega) (by omega)
    exact ⟨by omega,even⟩
  have priorClock := actual_width_five_three (t-1) R r (by omega) canR
  have cut1 := accepted71512Ten[nongrowing_next_cut] q R 0 0 1 zero low1 far1
  have cut2 := accepted71512Ten[nongrowing_next_cut] q R 1 1 1 zero low2 far2
  have cut3 := accepted71512Ten[nongrowing_next_cut] q R 2 1 0 zero low3 far3
  have cut4 := accepted71512Ten[nongrowing_next_cut] q R 3 b 0 zero low4 far4
  exact ⟨can,head,room,by omega,r,R,b,canR,ad,width,roomR,priorClock,bbit,
    corner,larger,middle,next,maps,zero,source,no,
    low1,far1,low2,far2,low3,far3,low4,far4,back,out,cut1,cut2,cut3,cut4⟩

#print axioms actual_fifteen_eleven_five_nine_history
#print axioms FifteenElevenFiveNineHistory
end Direct196Overflow.BSevenFifteenTwelvePrehistory
