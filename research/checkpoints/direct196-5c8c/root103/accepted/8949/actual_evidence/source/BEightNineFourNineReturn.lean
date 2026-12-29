import Lean
import P196.Direct196Overflow.BTwoTwoSixTwoObstruction
import P196.Direct196Overflow.BThirteenNineNineReturn
import P196.Direct196Overflow.BSixFourteenFourteenReturn
import P196.Direct196Overflow.BThreeFourNineReturn
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-!
SOURCE_ONLY. The remaining actual8949 incoming return preserves both modes
of one SAME canonical predecessor. Its flat alternatives44124/44129 are
retained until the actual44124 obstruction is applied to that selected row.
The growing family17,(1+9a),(3+9b),(6+9c) remains live. Width corners use the
actual reflected coefficients, not a scalar realizability assumption.
Accepted generic inverse, neutral-nine, cell and cut utilities are direct
private-name aliases. No accepted helper proof is copied or reproved.
-/
namespace Direct196Overflow.BEightNineFourNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_four image_four growing_four_frame nongrowing_prefix
   growing_actual_interior_balance actual_width_five_three)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "accepted894NgInverse" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThirteenNineNineReturn
    `Direct196Overflow.BThirteenNineNineReturn.nongrowing_inverse_at))

open Lean in
macro "accepted894NgCell" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThreeFourNineReturn
    `Direct196Overflow.BThreeFourNineReturn.ng_cell))

open Lean in
macro "accepted894ZeroNine" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BTenEighteenZeroNineReturn
    `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_zero_nine_bit))

open Lean in
macro "accepted894OneZeroNine" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThreeFourNineReturn
    `Direct196Overflow.BThreeFourNineReturn.ng_one_zero_nine))

open Lean in
macro "accepted894NgCut" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThirteenNineNineReturn
    `Direct196Overflow.BThirteenNineNineReturn.nongrowing_next_cut))

open Lean in
macro "accepted894GrowingCut" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.growing_next_cut))

private theorem nongrowing_eight_nine_four_nine_ports
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 4=[8,9,4,9]) :
    carry q 1=0 ∧ carry q (K-1)=0 ∧
    carry q 2=0 ∧ carry q (K-2)=1 ∧
    carry q 3=1 ∧ carry q (K-3)=0 ∧ carry q (K-4)=0 ∧
    ((wordPrefix q 4=[4,4,12,4] ∧ carry q 4=0) ∨
     (wordPrefix q 4=[4,4,12,9] ∧ carry q 4=1)) := by
  have y0 : nextColumns q K 0=8 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=4 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q K 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  obtain ⟨q0raw,far1raw,low1raw⟩ := accepted894NgInverse q K 0 8 0 0 ad
    (by omega) zero rfl (by simpa only [Nat.sub_zero] using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=4 := by simpa using q0raw
  have low1 : carry q 1=0 := by simpa using low1raw
  have far1 : carry q (K-1)=0 := by simpa using far1raw
  have cell1 := accepted894NgCell q K 1 0 0 9 ad (by omega) zero low1 far1 y1
  obtain ⟨q1raw,low2,far2⟩ := accepted894ZeroNine
    (q 1) (carry q 2) (carry q (K-2)) 1 (by decide) cell1
  have q1 : q 1=4 := by simpa using q1raw
  obtain ⟨q2raw,far3raw,low3raw⟩ := accepted894NgInverse q K 2 4 0 1 ad
    (by omega) zero low2 far2 y2
    (by decide) (by decide) (by decide) (by decide)
  have q2 : q 2=12 := by simpa using q2raw
  have low3 : carry q 3=1 := by simpa using low3raw
  have far3 : carry q (K-3)=0 := by simpa using far3raw
  have cell3 := accepted894NgCell q K 3 1 0 9 ad (by omega) zero low3 far3 y3
  rcases accepted894OneZeroNine (q 3) (carry q 4) (carry q (K-4)) cell3 with
    ⟨q3,low4,far4⟩ | ⟨q3,low4,far4⟩
  · have source : wordPrefix q 4=[4,4,12,4] := by
      rw [prefix_four,q0,q1,q2,q3]
    exact ⟨low1,far1,low2,far2,low3,far3,far4,Or.inl ⟨source,low4⟩⟩
  · have source : wordPrefix q 4=[4,4,12,9] := by
      rw [prefix_four,q0,q1,q2,q3]
    exact ⟨low1,far1,low2,far2,low3,far3,far4,Or.inr ⟨source,low4⟩⟩

private theorem growing_eight_nine_four_nine_ports
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 4=[8,9,4,9]) :
    ∃ a b c f : Nat,a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧
      wordPrefix q 4=[17,1+9*a,3+9*b,6+9*c] ∧
      carry q 1=1 ∧ carry q (K-1)=a ∧
      carry q 2=a ∧ carry q (K-2)=b ∧
      carry q 3=b ∧ carry q (K-3)=c ∧
      carry q 4=c ∧ carry q (K-4)=f ∧
      SevenColumn.carry (1+9*a) b=a ∧
      SevenColumn.carry (3+9*b) c=b ∧
      SevenColumn.carry (6+9*c) f=c ∧
      OverflowTail [9,4,9] (segment q 1 3) 17 1 1 := by
  have y1 : nextColumns q K 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=4 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q K 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  obtain ⟨q0,tail⟩ := growing_four_frame 8 9 4 9
    (by decide) (by decide) q K ad room one head
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  let a := carry q (K-1)
  let b := carry q (K-2)
  let c := carry q (K-3)
  let f := carry q (K-4)
  have abit : a<2 := by
    have h := carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le K 1)
    change carry q (K-1)<2
    omega
  have bbit : b<2 := by
    have h := carry_bounded q K ad.2.2.1 (K-2) (Nat.sub_le K 2)
    change carry q (K-2)<2
    omega
  have cbit : c<2 := by
    have h := carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le K 3)
    change carry q (K-3)<2
    omega
  have fbit : f<2 := by
    have h := carry_bounded q K ad.2.2.1 (K-4) (Nat.sub_le K 4)
    change carry q (K-4)<2
    omega
  have upper1 : carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]
    exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 8 1 1 ad
    (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 y1
  change q 1=1+9*a at q1
  change carry q 2=a at low2
  have upper2 : carry q (K-2+1)=a := by
    rw [show K-2+1=K-1 by omega]
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 1 3 a ad
    (by decide) (by omega) one (by decide) (by decide) abit
    q1 low2 upper2 y2
  change q 2=3+9*b at q2
  change carry q 3=b at low3
  have upper3 : carry q (K-3+1)=b := by
    rw [show K-3+1=K-2 by omega]
  obtain ⟨q3,low4⟩ := growing_actual_interior_balance q K 3 3 6 b ad
    (by decide) (by omega) one (by decide) (by decide) bbit
    q2 low3 upper3 y3
  change q 3=6+9*c at q3
  change carry q 4=c at low4
  have back1 : SevenColumn.carry (1+9*a) b=a := by
    have h := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
    rw [show K-1-1=K-2 by omega,q1] at h
    exact h.symm
  have back2 : SevenColumn.carry (3+9*b) c=b := by
    have h := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,q2] at h
    exact h.symm
  have back3 : SevenColumn.carry (6+9*c) f=c := by
    have h := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
    rw [show K-1-3=K-4 by omega,q3] at h
    exact h.symm
  have source : wordPrefix q 4=[17,1+9*a,3+9*b,6+9*c] := by
    rw [prefix_four,q0,q1,q2,q3]
  exact ⟨a,b,c,f,abit,bbit,cbit,fbit,source,low1,rfl,low2,rfl,
    low3,rfl,low4,rfl,back1,back2,back3,tail⟩

/-- Complete incoming history of the SAME current8949 row, preserving both
modes, all four physical cuts, actual widths and original four-column traces. -/
def EightNineFourNineEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[8,9,4,9] ∧ 8≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧ 8≤R ∧
      wordPrefix (columnSum r R) 4=[4,4,12,9] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
      carry (columnSum r R) 4=1 ∧ carry (columnSum r R) (R-4)=0 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
      actualState R (columnSum r R) 4=⟨0,1,0,-1,true⟩ ∧
      NoOverflow [8,9,4,9] (wordPrefix (columnSum r R) 4) 0 0) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      ∃ a b c f : Nat,a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧
        wordPrefix (columnSum r R) 4=[17,1+9*a,3+9*b,6+9*c] ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
        carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
        carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=c ∧
        carry (columnSum r R) 4=c ∧ carry (columnSum r R) (R-4)=f ∧
        SevenColumn.carry (1+9*a) b=a ∧
        SevenColumn.carry (3+9*b) c=b ∧
        SevenColumn.carry (6+9*c) f=c ∧
        actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (7+a),true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((1+9*a+b)%10),true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,b,c,Int.ofNat ((3+9*b+c)%10),true⟩ ∧
        actualState R (columnSum r R) 4=⟨1,c,f,Int.ofNat ((6+9*c+f)%10),true⟩ ∧
        OverflowTail [9,4,9] (segment (columnSum r R) 1 3) 17 1 1))

theorem previous_eight_nine_four_nine
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[8,9,4,9]) :
    EightNineFourNineEarlierAt t n d := by
  have currentClock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have roomR : 4≤R := by omega
  have image := (image_four q R n d (by omega) mapR).trans head
  by_cases zero : carry q R=0
  · have width : R=n := by simpa [nextWidth,zero] using next
    obtain ⟨low1,far1,low2,far2,low3,far3,far4,choices⟩ :=
      nongrowing_eight_nine_four_nine_ports q R adR roomR zero image
    have selected : wordPrefix q 4=[4,4,12,9] ∧ carry q 4=1 := by
      rcases choices with ⟨bad,_low4⟩ | good
      · exact False.elim
          (BTwoTwoSixTwoObstruction.actual_four_four_twelve_four_impossible
            (t-1) R r (by omega) canR bad)
      · exact good
    obtain ⟨source,low4⟩ := selected
    have q1 : q 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=12 := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have q3 : q 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) source
    have wide : 8≤R := by
      by_cases h : 8≤R
      · exact h
      · have sizes : R=5 ∨ R=6 ∨ R=7 := by omega
        rcases sizes with h5 | h6 | h7
        · have reflected := adR.2.2.2.1 1 (by omega)
          rw [show R-1-1=3 by omega,q1,q3] at reflected
          omega
        · have reflected := adR.2.2.2.1 2 (by omega)
          rw [show R-1-2=3 by omega,q2,q3] at reflected
          omega
        · have center := adR.2.2.2.2 3 (by omega) (by omega)
          rw [q3] at center
          omega
    have priorClock := actual_width_five_three (t-1) R r (by omega) canR
    have clock : 4≤t := by omega
    have cut1 := accepted894NgCut q R 0 0 0 zero low1 far1
    have cut2 := accepted894NgCut q R 1 0 1 zero low2 far2
    have cut3 := accepted894NgCut q R 2 1 0 zero low3 far3
    have cut4 := accepted894NgCut q R 3 1 0 zero low4 far4
    have trace := nongrowing_prefix q R 4 [8,9,4,9] adR roomR zero image
    exact ⟨can,head,by omega,clock,r,R,canR,adR,by omega,priorClock,next,mapR,
      Or.inl ⟨zero,width,wide,source,low1,far1,low2,far2,low3,far3,low4,far4,
        cut1,cut2,cut3,cut4,trace⟩⟩
  · have one : carry q R=1 := by
      have h := carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
      omega
    have width : R+1=n := by simpa [nextWidth,one] using next
    obtain ⟨a,b,c,f,abit,bbit,cbit,fbit,source,low1,far1,low2,far2,
      low3,far3,low4,far4,back1,back2,back3,tail⟩ :=
      growing_eight_nine_four_nine_ports q R adR roomR one image
    have q0 : q 0=17 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=1+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=3+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have q3 : q 3=6+9*c := congrArg (fun xs : List Nat => xs.getD 3 0) source
    have wide : 7≤R := by
      by_cases h : 7≤R
      · exact h
      · have sizes : R=4 ∨ R=5 ∨ R=6 := by omega
        rcases sizes with h4 | h5 | h6
        · have reflected := adR.2.2.2.1 0 (by omega)
          rw [show R-1-0=3 by omega,q0,q3] at reflected
          omega
        · have reflected := adR.2.2.2.1 1 (by omega)
          rw [show R-1-1=3 by omega,q1,q3] at reflected
          omega
        · have reflected := adR.2.2.2.1 2 (by omega)
          rw [show R-1-2=3 by omega,q2,q3] at reflected
          omega
    have priorClock := actual_width_five_three (t-1) R r (by omega) canR
    have clock : 4≤t := by omega
    have cut1 := accepted894GrowingCut q R 0 1 a (7+a) adR (by omega)
      one low1 far1 (by rw [q0]; omega)
    have cut2 := accepted894GrowingCut q R 1 a b ((1+9*a+b)%10) adR (by omega)
      one low2 far2 (by rw [q1])
    have cut3 := accepted894GrowingCut q R 2 b c ((3+9*b+c)%10) adR (by omega)
      one low3 far3 (by rw [q2])
    have cut4 := accepted894GrowingCut q R 3 c f ((6+9*c+f)%10) adR (by omega)
      one low4 far4 (by rw [q3])
    exact ⟨can,head,by omega,clock,r,R,canR,adR,wide,priorClock,next,mapR,
      Or.inr ⟨one,width,a,b,c,f,abit,bbit,cbit,fbit,source,low1,far1,low2,far2,
        low3,far3,low4,far4,back1,back2,back3,cut1,cut2,cut3,cut4,tail⟩⟩

#print axioms previous_eight_nine_four_nine
#print axioms EightNineFourNineEarlierAt
end Direct196Overflow.BEightNineFourNineReturn
