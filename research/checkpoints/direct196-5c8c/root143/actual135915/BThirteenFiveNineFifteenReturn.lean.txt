import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED. Three SAME actual predecessors of
[13,5,9,15,5+9*u]. Both a/u branches and the actual terminal k remain.
Accepted generic mathematics is referenced directly, never replayed.
-/
namespace Direct196Overflow.BThirteenFiveNineFifteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
open _root_.Actual196FourteenSourceNineReturnSlice
  (forward_head_gt_ten_nongrowing short_forward_nongrowing overflow_uncons
   nongrowing_prefix growing_prefix_frame growing_actual_interior_balance
   actual_one_large_impossible actual_width_four_positive actual_width_five_three)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuse100NextTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem nongrowing_one_one_nine
    (x a b : Nat) (cell : reuse100NextTen[NgCell] x 1 1 9 a b) :
    x=14 ∧ a=1 ∧ b=0 := by
  obtain ⟨_bound,_abit,_bbit,low,far,balance⟩ := cell
  have large : 9≤x := by omega
  have one : a=1 := by omega
  exact ⟨by omega,one,by omega⟩

private theorem growing_seven_after_eight
    (C b c r : Nat) (bound : C<19) (bbit : b<2) (cbit : c<2) (rbit : r<2)
    (emit : 7=lowDigit C b+lowDigit (8+9*b) c)
    (reverse : SevenColumn.carry C r=c) :
    C=9 ∧ r=0 := by
  have bb : b=0 ∨ b=1 := by omega
  have cb : c=0 ∨ c=1 := by omega
  have rb : r=0 ∨ r=1 := by omega
  constructor <;>
    rcases bb with rfl | rfl <;>
    rcases cb with rfl | rfl <;>
    rcases rb with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.mul_one,Nat.reduceAdd] at * <;> omega

private theorem growing_six_twelve_fourteen_impossible
    (u : Nat) (ubit : u<2) (s : List Nat)
    (raw : OverflowTail [12,14,7,2+5*u] s 15 1 1) : False := by
  obtain ⟨A,a,_as,_hsA,hA,ha,back0,emitA,tailA⟩ := overflow_uncons raw
  obtain ⟨B,b,_bs,_hsB,hB,hb,backA,emitB,tailB⟩ := overflow_uncons tailA
  obtain ⟨formA,lowA⟩ := growing_source_balance 6 6 1 A a b
    (by decide) (by decide) (by decide) hA ha hb back0 emitA backA
  rw [lowA,formA] at emitB
  rw [lowA] at tailB
  obtain ⟨C,c,_cs,_hsC,hC,hc,backB,emitC,tailC⟩ := overflow_uncons tailB
  have backA' : SevenColumn.carry (6+9*a) b=a := by
    simpa only [formA] using backA
  obtain ⟨formB,lowB⟩ := growing_source_balance 6 8 a B b c
    (by decide) (by decide) ha hB hb hc backA' emitB backB
  rw [lowB,formB] at emitC
  rw [lowB] at tailC
  obtain ⟨D,r,_ds,_hsD,_hD,hr,backC,emitD,_tailD⟩ := overflow_uncons tailC
  obtain ⟨formC,rzero⟩ := growing_seven_after_eight C b c r hC hb hc hr emitC backC
  rw [formC,rzero] at emitD
  change 2+5*u=lowDigit D (SevenColumn.carry 9 b)+9 at emitD
  omega

private theorem growing_three_after_four
    (C b c r : Nat) (bound : C<19) (bbit : b<2) (cbit : c<2) (rbit : r<2)
    (emit : 3=lowDigit C b+lowDigit (4+9*b) c)
    (reverse : SevenColumn.carry C r=c) :
    b=1 ∧ c=0 ∧ C=9 ∧ r=0 := by
  have bb : b=0 ∨ b=1 := by omega
  have cb : c=0 ∨ c=1 := by omega
  have rb : r=0 ∨ r=1 := by omega
  refine ⟨?_,?_,?_,?_⟩ <;>
    rcases bb with rfl | rfl <;>
    rcases cb with rfl | rfl <;>
    rcases rb with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.mul_one,Nat.reduceAdd] at * <;> omega

private theorem growing_last_small
    (u D k : Nat) (_ubit : u<2) (_bound : D<19) (_kbit : k<2)
    (reverse : SevenColumn.carry D k=0)
    (emit : 11+2*u=lowDigit D 1+9) :
    D=1+2*u ∧ SevenColumn.carry D 1=0 := by
  have small : D≤9 := by
    change (D+k)/10=0 at reverse
    omega
  have notNine : D≠9 := by
    intro nine
    rw [nine] at emit
    change 11+2*u=0+9 at emit
    omega
  have digitBound : D+1<10 := by omega
  have simple : 11+2*u=D+1+9 := by
    simpa only [SevenColumn.lowDigit,Nat.mod_eq_of_lt digitBound] using emit
  refine ⟨by omega,?_⟩
  change (D+1)/10=0
  exact Nat.div_eq_of_lt digitBound

private theorem nongrowing_thirteen_five_ports
    (q : Nat → Nat) (K u : Nat) (ad : Admissible K q)
    (room : 5≤K) (ubit : u<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 5=[13,5,9,15,5+9*u]) :
    wordPrefix q 5=[6,12,14,7,2+5*u] ∧
    carry q 1=0 ∧ carry q (K-1)=1 ∧
    carry q 2=1 ∧ carry q (K-2)=1 ∧
    carry q 3=1 ∧ carry q (K-3)=0 ∧
    carry q 4=0 ∧ carry q (K-4)=0 ∧
    carry q 5=0 ∧ carry q (K-5)=1-u ∧
    NoOverflow [13,5,9,15,5+9*u] (wordPrefix q 5) 0 0 := by
  have out0 : nextColumns q K 0=13 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := reuse100NextTen[ng_cell] q K 0 0 0 (13) ad
    (by omega) zero rfl zero out0
  have inv0 := reuse100NextTen[ng_old_inverse] (q 0) 0 0 (13)
    (carry q 1) (carry q (K-1)) cell0
    (by omega) (by omega) (by omega) (by decide)
  have q0 : q 0=6 := by have value:=inv0.1; omega
  have far1 : carry q (K-1)=1 := by have value:=inv0.2.1; omega
  have low1 : carry q 1=0 := inv0.2.2
  have out1 : nextColumns q K 1=5 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := reuse100NextTen[ng_cell] q K 1 0 1 (5) ad
    (by omega) zero low1 far1 out1
  have inv1 := reuse100NextTen[ng_old_inverse] (q 1) 0 1 (5)
    (carry q 2) (carry q (K-2)) cell1
    (by omega) (by omega) (by omega) (by decide)
  have q1 : q 1=12 := by have value:=inv1.1; omega
  have far2 : carry q (K-2)=1 := by have value:=inv1.2.1; omega
  have low2 : carry q 2=1 := inv1.2.2
  have out2 : nextColumns q K 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := reuse100NextTen[ng_cell] q K 2 1 1 (9) ad
    (by omega) zero low2 far2 out2
  obtain ⟨q2,low3,far3⟩ := nongrowing_one_one_nine
    (q 2) (carry q 3) (carry q (K-3)) cell2
  have out3 : nextColumns q K 3=15 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell3 := reuse100NextTen[ng_cell] q K 3 1 0 (15) ad
    (by omega) zero low3 far3 out3
  have inv3 := reuse100NextTen[ng_old_inverse] (q 3) 1 0 (15)
    (carry q 4) (carry q (K-4)) cell3
    (by omega) (by omega) (by omega) (by decide)
  have q3 : q 3=7 := by have value:=inv3.1; omega
  have far4 : carry q (K-4)=0 := by have value:=inv3.2.1; omega
  have low4 : carry q 4=0 := inv3.2.2
  have out4 : nextColumns q K 4=5+9*u :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have cell4 := reuse100NextTen[ng_cell] q K 4 0 0 (5+9*u) ad
    (by omega) zero low4 far4 out4
  have inv4 := reuse100NextTen[ng_old_inverse] (q 4) 0 0 (5+9*u)
    (carry q 5) (carry q (K-5)) cell4
    (by omega) (by omega) (by omega) (by decide)
  have q4 : q 4=2+5*u := by have value:=inv4.1; omega
  have far5 : carry q (K-5)=1-u := by have value:=inv4.2.1; omega
  have low5 : carry q 5=0 := inv4.2.2
  have sourceHead : wordPrefix q 5=[6,12,14,7,2+5*u] := by
    change [q 0,q 1,q 2,q 3,q 4]=[6,12,14,7,2+5*u]
    rw [q0,q1,q2,q3,q4]
  exact ⟨sourceHead,low1,far1,low2,far2,low3,far3,low4,far4,low5,far5,
    nongrowing_prefix q K 5 [13,5,9,15,5+9*u] ad room zero head⟩

private theorem nongrowing_six_twelve_ports
    (q : Nat → Nat) (K u : Nat) (ad : Admissible K q)
    (room : 5≤K) (ubit : u<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 5=[6,12,14,7,2+5*u]) :
    wordPrefix q 5=[3,6,7,3,11+2*u] ∧
    carry q 1=0 ∧ carry q (K-1)=0 ∧
    carry q 2=0 ∧ carry q (K-2)=0 ∧
    carry q 3=0 ∧ carry q (K-3)=0 ∧
    carry q 4=0 ∧ carry q (K-4)=1 ∧
    carry q 5=1 ∧ carry q (K-5)=u ∧
    NoOverflow [6,12,14,7,2+5*u] (wordPrefix q 5) 0 0 := by
  have out0 : nextColumns q K 0=6 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := reuse100NextTen[ng_cell] q K 0 0 0 (6) ad
    (by omega) zero rfl zero out0
  have inv0 := reuse100NextTen[ng_old_inverse] (q 0) 0 0 (6)
    (carry q 1) (carry q (K-1)) cell0
    (by omega) (by omega) (by omega) (by decide)
  have q0 : q 0=3 := by have value:=inv0.1; omega
  have far1 : carry q (K-1)=0 := by have value:=inv0.2.1; omega
  have low1 : carry q 1=0 := inv0.2.2
  have out1 : nextColumns q K 1=12 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := reuse100NextTen[ng_cell] q K 1 0 0 (12) ad
    (by omega) zero low1 far1 out1
  have inv1 := reuse100NextTen[ng_old_inverse] (q 1) 0 0 (12)
    (carry q 2) (carry q (K-2)) cell1
    (by omega) (by omega) (by omega) (by decide)
  have q1 : q 1=6 := by have value:=inv1.1; omega
  have far2 : carry q (K-2)=0 := by have value:=inv1.2.1; omega
  have low2 : carry q 2=0 := inv1.2.2
  have out2 : nextColumns q K 2=14 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := reuse100NextTen[ng_cell] q K 2 0 0 (14) ad
    (by omega) zero low2 far2 out2
  have inv2 := reuse100NextTen[ng_old_inverse] (q 2) 0 0 (14)
    (carry q 3) (carry q (K-3)) cell2
    (by omega) (by omega) (by omega) (by decide)
  have q2 : q 2=7 := by have value:=inv2.1; omega
  have far3 : carry q (K-3)=0 := by have value:=inv2.2.1; omega
  have low3 : carry q 3=0 := inv2.2.2
  have out3 : nextColumns q K 3=7 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell3 := reuse100NextTen[ng_cell] q K 3 0 0 (7) ad
    (by omega) zero low3 far3 out3
  have inv3 := reuse100NextTen[ng_old_inverse] (q 3) 0 0 (7)
    (carry q 4) (carry q (K-4)) cell3
    (by omega) (by omega) (by omega) (by decide)
  have q3 : q 3=3 := by have value:=inv3.1; omega
  have far4 : carry q (K-4)=1 := by have value:=inv3.2.1; omega
  have low4 : carry q 4=0 := inv3.2.2
  have out4 : nextColumns q K 4=2+5*u :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have cell4 := reuse100NextTen[ng_cell] q K 4 0 1 (2+5*u) ad
    (by omega) zero low4 far4 out4
  have inv4 := reuse100NextTen[ng_old_inverse] (q 4) 0 1 (2+5*u)
    (carry q 5) (carry q (K-5)) cell4
    (by omega) (by omega) (by omega) (by decide)
  have q4 : q 4=11+2*u := by have value:=inv4.1; omega
  have far5 : carry q (K-5)=u := by have value:=inv4.2.1; omega
  have low5 : carry q 5=1 := inv4.2.2
  have sourceHead : wordPrefix q 5=[3,6,7,3,11+2*u] := by
    change [q 0,q 1,q 2,q 3,q 4]=[3,6,7,3,11+2*u]
    rw [q0,q1,q2,q3,q4]
  exact ⟨sourceHead,low1,far1,low2,far2,low3,far3,low4,far4,low5,far5,
    nongrowing_prefix q K 5 [6,12,14,7,2+5*u] ad room zero head⟩

private theorem nongrowing_three_six_seven_ports
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q)
    (room : 3≤K) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[3,6,7]) :
    wordPrefix q 3=[1,13,3] ∧
    carry q 1=0 ∧ carry q (K-1)=1 ∧
    carry q 2=1 ∧ carry q (K-2)=0 ∧
    carry q 3=0 ∧ carry q (K-3)=0 ∧
    NoOverflow [3,6,7] (wordPrefix q 3) 0 0 := by
  have out0 : nextColumns q K 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := reuse100NextTen[ng_cell] q K 0 0 0 (3) ad
    (by omega) zero rfl zero out0
  have inv0 := reuse100NextTen[ng_old_inverse] (q 0) 0 0 (3)
    (carry q 1) (carry q (K-1)) cell0
    (by omega) (by omega) (by omega) (by decide)
  have q0 : q 0=1 := by have value:=inv0.1; omega
  have far1 : carry q (K-1)=1 := by have value:=inv0.2.1; omega
  have low1 : carry q 1=0 := inv0.2.2
  have out1 : nextColumns q K 1=6 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := reuse100NextTen[ng_cell] q K 1 0 1 (6) ad
    (by omega) zero low1 far1 out1
  have inv1 := reuse100NextTen[ng_old_inverse] (q 1) 0 1 (6)
    (carry q 2) (carry q (K-2)) cell1
    (by omega) (by omega) (by omega) (by decide)
  have q1 : q 1=13 := by have value:=inv1.1; omega
  have far2 : carry q (K-2)=0 := by have value:=inv1.2.1; omega
  have low2 : carry q 2=1 := inv1.2.2
  have out2 : nextColumns q K 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := reuse100NextTen[ng_cell] q K 2 1 0 (7) ad
    (by omega) zero low2 far2 out2
  have inv2 := reuse100NextTen[ng_old_inverse] (q 2) 1 0 (7)
    (carry q 3) (carry q (K-3)) cell2
    (by omega) (by omega) (by omega) (by decide)
  have q2 : q 2=3 := by have value:=inv2.1; omega
  have far3 : carry q (K-3)=0 := by have value:=inv2.2.1; omega
  have low3 : carry q 3=0 := inv2.2.2
  have sourceHead : wordPrefix q 3=[1,13,3] := by
    change [q 0,q 1,q 2]=[1,13,3]
    rw [q0,q1,q2]
  exact ⟨sourceHead,low1,far1,low2,far2,low3,far3,
    nongrowing_prefix q K 3 [3,6,7] ad room zero head⟩

private theorem growing_three_six_seven_ports
    (q : Nat → Nat) (W u : Nat) (ad : Admissible W q)
    (room : 5≤W) (ubit : u<2) (one : carry q W=1)
    (head : wordPrefix (nextColumns q W) 5=[3,6,7,3,11+2*u]) :
    ∃ a k : Nat,a<2 ∧ k<2 ∧
      wordPrefix q 5=[12,3+9*a,13,9,1+2*u] ∧
      carry q 1=1 ∧ carry q (W-1)=a ∧
      carry q 2=a ∧ carry q (W-2)=1 ∧
      carry q 3=1 ∧ carry q (W-3)=0 ∧
      carry q 4=1 ∧ carry q (W-4)=0 ∧
      carry q 5=0 ∧ carry q (W-5)=k ∧
      SevenColumn.carry (1+2*u) k=0 ∧
      OverflowTail [6,7,3,11+2*u] (segment q 1 4) 12 1 1 := by
  have frame := growing_prefix_frame 3 [6,7,3,11+2*u] q W ad room one head
  have q0 : q 0=12 := by simpa only [SevenColumn.overflowFirst] using frame.1
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  let a := carry q (W-1)
  let b := carry q (W-2)
  let c := carry q (W-3)
  let r := carry q (W-4)
  let k := carry q (W-5)
  have bit (i : Nat) (hi : i≤W) : carry q i<2 := by
    have bounded:=carry_bounded q W ad.2.2.1 i hi
    omega
  have abit : a<2 := bit (W-1) (Nat.sub_le W 1)
  have bbit : b<2 := bit (W-2) (Nat.sub_le W 2)
  have cbit : c<2 := bit (W-3) (Nat.sub_le W 3)
  have rbit : r<2 := bit (W-4) (Nat.sub_le W 4)
  have kbit : k<2 := bit (W-5) (Nat.sub_le W 5)
  have out1 : nextColumns q W 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have out2 : nextColumns q W 2=7 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have out3 : nextColumns q W 3=3 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have out4 : nextColumns q W 4=11+2*u := congrArg (fun xs : List Nat => xs.getD 4 0) head
  have upper1 : carry q (W-1+1)=1 := by
    rw [show W-1+1=W by omega]
    exact one
  obtain ⟨formA,low2⟩ := growing_actual_interior_balance q W 1 3 3 1 ad
    (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 out1
  change q 1=3+9*a at formA
  change carry q 2=a at low2
  have upper2 : carry q (W-2+1)=a := by
    rw [show W-2+1=W-1 by omega]
    rfl
  obtain ⟨formB,low3⟩ := growing_actual_interior_balance q W 2 3 4 a ad
    (by decide) (by omega) one (by decide) (by decide) abit
    (by simpa using formA) low2 upper2 out2
  change q 2=4+9*b at formB
  change carry q 3=b at low3
  have emit3 := reuse100NextTen[growing_emission] q W 3 ad
    (by decide) (by omega) one
  change nextColumns q W 3=lowDigit (q 3) (carry q 3)+lowDigit (q 2) c at emit3
  rw [out3,low3,formB] at emit3
  have reverse3 : SevenColumn.carry (q 3) r=c := by
    have back := (folded_carry_transition q W 3 (by omega) ad.2.2.2.1).2
    have index : W-1-3=W-4 := by omega
    simpa only [SevenColumn.carry,index] using back.symm
  obtain ⟨bOne,cZero,q3,rZero⟩ := growing_three_after_four
    (q 3) b c r (by have bound:=ad.2.2.1 3 (by omega); omega)
    bbit cbit rbit emit3 reverse3
  have q2 : q 2=13 := by simpa only [bOne] using formB
  have low3One : carry q 3=1 := low3.trans bOne
  have low4 : carry q 4=1 := by
    change SevenColumn.carry (q 3) (carry q 3)=1
    rw [q3,low3One]
  have emit4 := reuse100NextTen[growing_emission] q W 4 ad
    (by decide) (by omega) one
  change nextColumns q W 4=lowDigit (q 4) (carry q 4)+lowDigit (q 3) r at emit4
  rw [out4,low4,q3,rZero] at emit4
  change 11+2*u=lowDigit (q 4) 1+9 at emit4
  have reverse4 : SevenColumn.carry (q 4) k=0 := by
    have back := (folded_carry_transition q W 4 (by omega) ad.2.2.2.1).2
    have index : W-1-4=W-5 := by omega
    have step : SevenColumn.carry (q 4) k=r := by
      simpa only [SevenColumn.carry,index] using back.symm
    exact step.trans rZero
  obtain ⟨q4,lastLow⟩ := growing_last_small u (q 4) k ubit
    (by have bound:=ad.2.2.1 4 (by omega); omega) kbit reverse4 emit4
  have low5 : carry q 5=0 := by
    change SevenColumn.carry (q 4) (carry q 4)=0
    rw [low4]
    exact lastLow
  have terminal : SevenColumn.carry (1+2*u) k=0 := by
    simpa only [q4] using reverse4
  have sourceHead : wordPrefix q 5=[12,3+9*a,13,9,1+2*u] := by
    change [q 0,q 1,q 2,q 3,q 4]=[12,3+9*a,13,9,1+2*u]
    rw [q0,formA,q2,q3,q4]
  have raw : OverflowTail [6,7,3,11+2*u] (segment q 1 4) 12 1 1 := by
    simpa only [SevenColumn.overflowFirst,SevenColumn.carry] using frame.2
  exact ⟨a,k,abit,kbit,sourceHead,low1,rfl,low2,bOne,
    low3One,cZero,low4,rZero,low5,rfl,terminal,raw⟩

private theorem oldest_width_corners
    (q : Nat → Nat) (W u a k : Nat) (ad : Admissible W q)
    (room : 5≤W) (ubit : u<2)
    (head : wordPrefix q 5=[12,3+9*a,13,9,1+2*u])
    (low5 : carry q 5=0) (far5 : carry q (W-5)=k) :
    10≤W ∧ (W=10 → k=0) := by
  have q0 : q 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have q2 : q 2=13 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have q3 : q 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have q4 : q 4=1+2*u := congrArg (fun xs : List Nat => xs.getD 4 0) head
  have wide : 10≤W := by
    by_cases enough : 10≤W
    · exact enough
    · have widthCases : W=5 ∨ W=6 ∨ W=7 ∨ W=8 ∨ W=9 := by omega
      rcases widthCases with rfl | rfl | rfl | rfl | rfl
      · have mirror := ad.2.2.2.1 0 (by decide)
        change q 0=q 4 at mirror
        rw [q0,q4] at mirror
        omega
      · have mirror := ad.2.2.2.1 2 (by decide)
        change q 2=q 3 at mirror
        rw [q2,q3] at mirror
        omega
      · have mirror := ad.2.2.2.1 2 (by decide)
        change q 2=q 4 at mirror
        rw [q2,q4] at mirror
        omega
      · have mirror := ad.2.2.2.1 3 (by decide)
        change q 3=q 4 at mirror
        rw [q3,q4] at mirror
        omega
      · have center := ad.2.2.2.2 4 (by decide) (by decide)
        rw [q4] at center
        omega
  refine ⟨wide,?_⟩
  intro ten
  rw [ten] at far5
  change carry q 5=k at far5
  exact far5.symm.trans low5

private theorem coupled_width_ten_impossible
    (q p v : Nat → Nat) (u : Nat) (ubit : u<2)
    (ad : Admissible 10 v)
    (v4 : v 4=1+2*u)
    (lowP : carry p 5=1) (farP : carry p 6=u)
    (lowQ : carry q 5=0) (farQ : carry q 6=1-u)
    (mapP : p 5=(v 5)%10+(1+2*u))
    (mapQ : q 5=(p 5+1)%10+(p 5+1)%10) : False := by
  have mirror := ad.2.2.2.1 4 (by decide)
  change v 4=v 5 at mirror
  have v5 : v 5=1+2*u := mirror.symm.trans v4
  have pval : p 5=2+4*u := by
    rw [v5] at mapP
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
      simpa using mapP
  have pcarry : carry p 6=0 := by
    change (p 5+carry p 5)/10=0
    rw [pval,lowP]
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> decide
  have uZero : u=0 := farP.symm.trans pcarry
  have qval : q 5=6 := by
    rw [pval,uZero] at mapQ
    exact mapQ
  have qcarry : carry q 6=0 := by
    change (q 5+carry q 5)/10=0
    rw [qval,lowQ]
  rw [uZero] at farQ
  change carry q 6=1 at farQ
  omega

/-- Full same-orbit history, including coupled sixth columns at all three links. -/
def ThirteenFiveNineFifteenEarlierAt
    (t n u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 5=[13,5,9,15,5+9*u] ∧
  u<2 ∧ 12≤n ∧ 6≤t ∧
  ∃ (y : Nat → Nat) (K : Nat) (z : Nat → Nat) (R : Nat)
      (w : Nat → Nat) (W a k : Nat),
    a<2 ∧
    k<2 ∧
    11≤W ∧
    12≤K ∧
    12≤R ∧
    Canonical (orbit 196 (t-1)) y K ∧
    Admissible K (columnSum y K) ∧
    K=n ∧
    5≤t-1 ∧
    nextWidth (columnSum y K) K=n ∧
    (∀ i,i<n → nextColumns (columnSum y K) K i=columnSum d n i) ∧
    carry (columnSum y K) K=0 ∧
    wordPrefix (columnSum y K) 5=[6,12,14,7,2+5*u] ∧
    NoOverflow [13,5,9,15,5+9*u] (wordPrefix (columnSum y K) 5) 0 0 ∧
    carry (columnSum y K) 1=0 ∧
    carry (columnSum y K) (K-1)=1 ∧
    carry (columnSum y K) 2=1 ∧
    carry (columnSum y K) (K-2)=1 ∧
    carry (columnSum y K) 3=1 ∧
    carry (columnSum y K) (K-3)=0 ∧
    carry (columnSum y K) 4=0 ∧
    carry (columnSum y K) (K-4)=0 ∧
    carry (columnSum y K) 5=0 ∧
    carry (columnSum y K) (K-5)=1-u ∧
    actualState K (columnSum y K) 1=⟨0,0,1,-1,true⟩ ∧
    actualState K (columnSum y K) 2=⟨0,1,1,-1,true⟩ ∧
    actualState K (columnSum y K) 3=⟨0,1,0,-1,true⟩ ∧
    actualState K (columnSum y K) 4=⟨0,0,0,-1,true⟩ ∧
    actualState K (columnSum y K) 5=⟨0,0,1-u,-1,true⟩ ∧
    SevenColumn.carry (2+5*u) (1-u)=0 ∧
    Canonical (orbit 196 (t-2)) z R ∧
    Admissible R (columnSum z R) ∧
    R=K ∧
    4≤t-2 ∧
    nextWidth (columnSum z R) R=K ∧
    (∀ i,i<K → nextColumns (columnSum z R) R i=columnSum y K i) ∧
    carry (columnSum z R) R=0 ∧
    wordPrefix (columnSum z R) 5=[3,6,7,3,11+2*u] ∧
    NoOverflow [6,12,14,7,2+5*u] (wordPrefix (columnSum z R) 5) 0 0 ∧
    carry (columnSum z R) 1=0 ∧
    carry (columnSum z R) (R-1)=0 ∧
    carry (columnSum z R) 2=0 ∧
    carry (columnSum z R) (R-2)=0 ∧
    carry (columnSum z R) 3=0 ∧
    carry (columnSum z R) (R-3)=0 ∧
    carry (columnSum z R) 4=0 ∧
    carry (columnSum z R) (R-4)=1 ∧
    carry (columnSum z R) 5=1 ∧
    carry (columnSum z R) (R-5)=u ∧
    actualState R (columnSum z R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum z R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum z R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum z R) 4=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum z R) 5=⟨0,1,u,-1,true⟩ ∧
    SevenColumn.carry (11+2*u) u=1 ∧
    Canonical (orbit 196 (t-3)) w W ∧
    Admissible W (columnSum w W) ∧
    W+1=R ∧
    3≤t-3 ∧
    nextWidth (columnSum w W) W=R ∧
    (∀ i,i<R → nextColumns (columnSum w W) W i=columnSum z R i) ∧
    carry (columnSum w W) W=1 ∧
    wordPrefix (columnSum w W) 5=[12,3+9*a,13,9,1+2*u] ∧
    OverflowTail [6,7,3,11+2*u] (segment (columnSum w W) 1 4) 12 1 1 ∧
    carry (columnSum w W) 1=1 ∧
    carry (columnSum w W) (W-1)=a ∧
    carry (columnSum w W) 2=a ∧
    carry (columnSum w W) (W-2)=1 ∧
    carry (columnSum w W) 3=1 ∧
    carry (columnSum w W) (W-3)=0 ∧
    carry (columnSum w W) 4=1 ∧
    carry (columnSum w W) (W-4)=0 ∧
    carry (columnSum w W) 5=0 ∧
    carry (columnSum w W) (W-5)=k ∧
    actualState W (columnSum w W) 1=⟨1,1,a,Int.ofNat (2+a),true⟩ ∧
    actualState W (columnSum w W) 2=⟨1,a,1,Int.ofNat (4-a),true⟩ ∧
    actualState W (columnSum w W) 3=⟨1,1,0,Int.ofNat (3),true⟩ ∧
    actualState W (columnSum w W) 4=⟨1,1,0,Int.ofNat (9),true⟩ ∧
    actualState W (columnSum w W) 5=⟨1,0,k,Int.ofNat (1+2*u+k),true⟩ ∧
    SevenColumn.carry (1+2*u) k=0 ∧
    columnSum z R 5=(columnSum w W 5)%10+(1+2*u+k) ∧
    columnSum y K 5=(columnSum z R 5+1)%10+(columnSum z R 5+carry (columnSum z R) (R-6))%10 ∧
    columnSum d n 5=(columnSum y K 5)%10+(columnSum y K 5+carry (columnSum y K) (K-6))%10 ∧
    SevenColumn.carry (columnSum w W 5) (carry (columnSum w W) (W-6))=k ∧
    SevenColumn.carry (columnSum z R 5) (carry (columnSum z R) (R-6))=u ∧
    SevenColumn.carry (columnSum y K 5) (carry (columnSum y K) (K-6))=1-u

theorem previous_thirteen_five_nine_fifteen
    (t n u : Nat) (d : Nat → Nat) (room : 6≤n) (ubit : u<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[13,5,9,15,5+9*u]) :
    ThirteenFiveNineFifteenEarlierAt t n u d := by
  have positive := actual_width_four_positive t n d (by omega) can
  obtain ⟨y,K,canY,nextY,mapsY⟩ :=
    ZeroGapASecondActual.previous_columns t n d positive can
  let q := columnSum y K
  have adY : Admissible K q := canonical_admissible _ _ _ canY
  change nextWidth q K=n at nextY
  have upperY : n≤K+1 := by
    rw [← nextY]
    unfold nextWidth
    split <;> omega
  have roomK : 5≤K := by omega
  have imageY : wordPrefix (nextColumns q K) 5=[13,5,9,15,5+9*u] := by
    have equal : wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d n) 5 := by
      simp only [wordPrefix_eq_range_map]
      apply List.map_congr_left
      intro i hi
      have index := List.mem_range.mp hi
      exact mapsY i (by omega)
    exact equal.trans head
  have firstY : nextColumns q K 0=13 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) imageY
  have zeroY : carry q K=0 :=
    forward_head_gt_ten_nongrowing q K adY (by omega)
  have sameY : K=n := by simpa [nextWidth,zeroY] using nextY
  obtain ⟨sourceY,yl1,yf1,yl2,yf2,yl3,yf3,yl4,yf4,yl5,yf5,rawY⟩ :=
    nongrowing_thirteen_five_ports q K u adY roomK ubit zeroY imageY
  have positiveY := actual_width_four_positive (t-1) K y (by omega) canY
  obtain ⟨z,R,canZ0,nextZ,mapsZ⟩ :=
    ZeroGapASecondActual.previous_columns (t-1) K y positiveY canY
  have timeZ : (t-1)-1=t-2 := by omega
  have canZ : Canonical (orbit 196 (t-2)) z R := by
    simpa only [timeZ] using canZ0
  let p := columnSum z R
  have adZ : Admissible R p := canonical_admissible _ _ _ canZ
  change nextWidth p R=K at nextZ
  have upperZ : K≤R+1 := by
    rw [← nextZ]
    unfold nextWidth
    split <;> omega
  have roomR : 5≤R := by omega
  have imageZ : wordPrefix (nextColumns p R) 5=[6,12,14,7,2+5*u] := by
    have equal : wordPrefix (nextColumns p R) 5=wordPrefix q 5 := by
      simp only [wordPrefix_eq_range_map]
      apply List.map_congr_left
      intro i hi
      have index := List.mem_range.mp hi
      exact mapsZ i (by omega)
    exact equal.trans sourceY
  have zeroZ : carry p R=0 :=
    short_forward_nongrowing 6 [12,14,7,2+5*u] (by decide) (by decide)
      (growing_six_twelve_fourteen_impossible u ubit) p R adZ roomR imageZ
  have sameZ : R=K := by simpa [nextWidth,zeroZ] using nextZ
  obtain ⟨sourceZ,zl1,zf1,zl2,zf2,zl3,zf3,zl4,zf4,zl5,zf5,rawZ⟩ :=
    nongrowing_six_twelve_ports p R u adZ roomR ubit zeroZ imageZ
  have positiveZ := actual_width_four_positive (t-2) R z (by omega) canZ
  obtain ⟨w,W,canW0,nextW,mapsW⟩ :=
    ZeroGapASecondActual.previous_columns (t-2) R z positiveZ canZ
  have timeW : (t-2)-1=t-3 := by omega
  have canW : Canonical (orbit 196 (t-3)) w W := by
    simpa only [timeW] using canW0
  let v := columnSum w W
  have adW : Admissible W v := canonical_admissible _ _ _ canW
  change nextWidth v W=R at nextW
  have upperW : R≤W+1 := by
    rw [← nextW]
    unfold nextWidth
    split <;> omega
  have roomW : 5≤W := by omega
  have imageW : wordPrefix (nextColumns v W) 5=[3,6,7,3,11+2*u] := by
    have equal : wordPrefix (nextColumns v W) 5=wordPrefix p 5 := by
      simp only [wordPrefix_eq_range_map]
      apply List.map_congr_left
      intro i hi
      have index := List.mem_range.mp hi
      exact mapsW i (by omega)
    exact equal.trans sourceZ
  have oneW : carry v W=1 := by
    have bounded := carry_bounded v W adW.2.2.1 W (Nat.le_refl W)
    by_cases zeroW : carry v W=0
    · have first3 : wordPrefix (nextColumns v W) 3=[3,6,7] :=
        congrArg (List.take 3) imageW
      obtain ⟨source3,_low1,_far1,_low2,_far2,_low3,_far3,_raw3⟩ :=
        nongrowing_three_six_seven_ports v W adW (by omega) zeroW first3
      have first : columnSum w W 0=1 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) source3
      have second : columnSum w W 1=13 :=
        congrArg (fun xs : List Nat => xs.getD 1 0) source3
      have actualPositive := actual_width_four_positive (t-3) W w (by omega) canW
      exact False.elim (actual_one_large_impossible (t-3) W w actualPositive
        (by omega) canW first (by omega))
    · omega
  have sameW : W+1=R := by simpa [nextWidth,oneW] using nextW
  obtain ⟨a,k,abit,kbit,sourceW,wl1,wf1,wl2,wf2,wl3,wf3,
    wl4,wf4,wl5,wf5,terminalW,rawW⟩ :=
      growing_three_six_seven_ports v W u adW roomW ubit oneW imageW
  obtain ⟨wideW,atTen⟩ :=
    oldest_width_corners v W u a k adW roomW ubit sourceW wl5 wf5
  have clockW := actual_width_five_three (t-3) W w (by omega) canW
  have w0 : v 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) sourceW
  have w1 : v 1=3+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) sourceW
  have w2 : v 2=13 := congrArg (fun xs : List Nat => xs.getD 2 0) sourceW
  have w3 : v 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) sourceW
  have w4 : v 4=1+2*u := congrArg (fun xs : List Nat => xs.getD 4 0) sourceW
  have sixthW : p 5=(v 5)%10+(1+2*u+k) := by
    have emission := reuse100NextTen[growing_emission] v W 5 adW
      (by decide) (by omega) oneW
    change nextColumns v W 5=(v 5+carry v 5)%10+(v 4+carry v (W-5))%10 at emission
    rw [wl5,w4,wf5,Nat.add_zero] at emission
    rw [Nat.mod_eq_of_lt (show 1+2*u+k<10 by omega)] at emission
    exact (mapsW 5 (by omega)).symm.trans emission
  have sixthZ : q 5=(p 5+1)%10+(p 5+carry p (R-6))%10 := by
    have emission := folded_emission_no_overflow p R 5 (by omega) adZ.2.2.2.1 zeroZ
    rw [zl5,show R-1-5=R-6 by omega] at emission
    exact (mapsZ 5 (by omega)).symm.trans emission
  have sixthY : columnSum d n 5=(q 5)%10+(q 5+carry q (K-6))%10 := by
    have emission := folded_emission_no_overflow q K 5 (by omega) adY.2.2.2.1 zeroY
    rw [yl5,show K-1-5=K-6 by omega,Nat.add_zero] at emission
    exact (mapsY 5 (by omega)).symm.trans emission
  have reverseW6 : SevenColumn.carry (v 5) (carry v (W-6))=k := by
    have back := (folded_carry_transition v W 5 (by omega) adW.2.2.2.1).2
    have index : W-1-5=W-6 := by omega
    simpa only [SevenColumn.carry,index,wf5] using back.symm
  have reverseZ6 : SevenColumn.carry (p 5) (carry p (R-6))=u := by
    have back := (folded_carry_transition p R 5 (by omega) adZ.2.2.2.1).2
    have index : R-1-5=R-6 := by omega
    simpa only [SevenColumn.carry,index,zf5] using back.symm
  have reverseY6 : SevenColumn.carry (q 5) (carry q (K-6))=1-u := by
    have back := (folded_carry_transition q K 5 (by omega) adY.2.2.2.1).2
    have index : K-1-5=K-6 := by omega
    simpa only [SevenColumn.carry,index,yf5] using back.symm
  have widerW : 11≤W := by
    by_cases enough : 11≤W
    · exact enough
    · have ten : W=10 := by omega
      have kZero : k=0 := atTen ten
      have adTen : Admissible 10 v := by simpa only [ten] using adW
      have farP : carry p 6=u := by
        simpa only [show R-5=6 by omega] using zf5
      have farQ : carry q 6=1-u := by
        simpa only [show K-5=6 by omega] using yf5
      have mapP : p 5=(v 5)%10+(1+2*u) := by
        simpa only [kZero,Nat.add_zero] using sixthW
      have mapQ : q 5=(p 5+1)%10+(p 5+1)%10 := by
        simpa only [show R-6=5 by omega,zl5] using sixthZ
      exact False.elim (coupled_width_ten_impossible q p v u ubit adTen w4
        zl5 farP yl5 farQ mapP mapQ)
  have ycut1 := reuse100NextTen[nongrowing_next_cut] q K 0 0 1
    zeroY yl1 yf1
  have ycut2 := reuse100NextTen[nongrowing_next_cut] q K 1 1 1
    zeroY yl2 yf2
  have ycut3 := reuse100NextTen[nongrowing_next_cut] q K 2 1 0
    zeroY yl3 yf3
  have ycut4 := reuse100NextTen[nongrowing_next_cut] q K 3 0 0
    zeroY yl4 yf4
  have ycut5 := reuse100NextTen[nongrowing_next_cut] q K 4 0 (1-u)
    zeroY yl5 yf5
  have zcut1 := reuse100NextTen[nongrowing_next_cut] p R 0 0 0
    zeroZ zl1 zf1
  have zcut2 := reuse100NextTen[nongrowing_next_cut] p R 1 0 0
    zeroZ zl2 zf2
  have zcut3 := reuse100NextTen[nongrowing_next_cut] p R 2 0 0
    zeroZ zl3 zf3
  have zcut4 := reuse100NextTen[nongrowing_next_cut] p R 3 0 1
    zeroZ zl4 zf4
  have zcut5 := reuse100NextTen[nongrowing_next_cut] p R 4 1 u
    zeroZ zl5 zf5
  have terminalY : SevenColumn.carry (2+5*u) (1-u)=0 := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> decide
  have terminalZ : SevenColumn.carry (11+2*u) u=1 := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> decide
  have digit1 : (v 0+a)%10=2+a := by
    rw [w0]
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> decide
  have digit2 : (v 1+1)%10=4-a := by
    rw [w1]
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> decide
  have digit5 : (v 4+k)%10=1+2*u+k := by
    rw [w4]
    exact Nat.mod_eq_of_lt (by omega)
  have wcut1 := reuse100NextTen[growing_next_cut] v W 0 1 a (2+a) adW
    (by omega) oneW wl1 wf1 digit1
  have wcut2 := reuse100NextTen[growing_next_cut] v W 1 a 1 (4-a) adW
    (by omega) oneW wl2 wf2 digit2
  have wcut3 := reuse100NextTen[growing_next_cut] v W 2 1 0 3 adW
    (by omega) oneW wl3 wf3 (by rw [w2])
  have wcut4 := reuse100NextTen[growing_next_cut] v W 3 1 0 9 adW
    (by omega) oneW wl4 wf4 (by rw [w3])
  have wcut5 := reuse100NextTen[growing_next_cut] v W 4 0 k (1+2*u+k) adW
    (by omega) oneW wl5 wf5 digit5
  exact ⟨can,head,ubit,by omega,by omega,y,K,z,R,w,W,a,k,
    abit,kbit,widerW,by omega,by omega,
    canY,adY,sameY,by omega,nextY,mapsY,zeroY,sourceY,rawY,
    yl1,yf1,yl2,yf2,yl3,yf3,yl4,yf4,yl5,yf5,
    ycut1,ycut2,ycut3,ycut4,ycut5,terminalY,
    canZ,adZ,sameZ,by omega,nextZ,mapsZ,zeroZ,sourceZ,rawZ,
    zl1,zf1,zl2,zf2,zl3,zf3,zl4,zf4,zl5,zf5,
    zcut1,zcut2,zcut3,zcut4,zcut5,terminalZ,
    canW,adW,sameW,clockW,nextW,mapsW,oneW,sourceW,rawW,
    wl1,wf1,wl2,wf2,wl3,wf3,wl4,wf4,wl5,wf5,
    wcut1,wcut2,wcut3,wcut4,wcut5,terminalW,
    sixthW,sixthZ,sixthY,reverseW6,reverseZ6,reverseY6⟩

end Direct196Overflow.BThirteenFiveNineFifteenReturn
#print axioms Direct196Overflow.BThirteenFiveNineFifteenReturn.previous_thirteen_five_nine_fifteen
#print axioms Direct196Overflow.BThirteenFiveNineFifteenReturn.ThirteenFiveNineFifteenEarlierAt
