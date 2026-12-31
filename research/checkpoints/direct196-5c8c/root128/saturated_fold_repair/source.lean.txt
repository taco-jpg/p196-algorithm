import Lean
import P196.Direct196Overflow.BSixEightSevenSelectedGrowing
import P196.Direct196Overflow.BOneFiveNineFifteenReturn
/-! SOURCE_ONLY_UNCOMPILED. The saturated fourth column reuses the existing
pending scalar lemma and retains the SAME selected687 predecessor. -/
namespace Direct196Overflow.BSixEightSevenFifteenHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (OverflowTail)
open _root_.Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four actual_width_five_three)
open _root_.Direct196Overflow.BSixEightSevenSelectedGrowing
  (actual_six_eight_seven_selected_growing_history)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "pending687Sat[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BOneFiveNineFifteenReturn
  let space := `Direct196Overflow.BOneFiveNineFifteenReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩
macro "accepted687SatTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def SixEightSevenFifteenHistory (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[6,8,7] ∧
  6≤n ∧ 2≤t ∧ columnSum d n 3≤15 ∧
  wordPrefix (columnSum d n) 4=[6,8,7,15] ∧ 10≤n ∧ 4≤t ∧
  ∃ r R, Canonical (orbit 196 (t-1)) r R ∧
    Admissible R (columnSum r R) ∧ 5≤R ∧ R+1=n ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    columnSum r R 0=15 ∧
    OverflowTail [8,7,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1 ∧
    ∃ a b, a<2 ∧ b<2 ∧ (a=1 ∨ b=1) ∧
      wordPrefix (columnSum r R) 3=[15,2+9*a,5+9*b] ∧
      carry (columnSum r R) 1=1 ∧
      carry (columnSum r R) 2=a ∧
      carry (columnSum r R) 3=b ∧
      a=1 ∧ b=0 ∧ 9≤R ∧ 3≤t-1 ∧
      wordPrefix (columnSum r R) 4=[15,11,5,9] ∧
      carry (columnSum r R) (R-1)=1 ∧
      carry (columnSum r R) (R-2)=0 ∧
      carry (columnSum r R) (R-3)=1 ∧
      carry (columnSum r R) 4=0 ∧
      carry (columnSum r R) (R-4)=1 ∧
      actualState R (columnSum r R) 1=⟨1,1,1,6,true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,1,0,1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,0,1,6,true⟩ ∧
      actualState R (columnSum r R) 4=⟨1,0,1,0,true⟩ ∧
      ((R=9 ∨ R=10) → 10≤columnSum r R 4) ∧
      (R=9 → columnSum r R 4%2=0)

theorem actual_six_eight_seven_fifteen_history
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[6,8,7,15]) :
    SixEightSevenFifteenHistory t n d := by
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=7 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=15 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[6,8,7] := by rw [prefix_three,d0,d1,d2]
  obtain ⟨can',head',room,clock,bound,r,R,prev,ad,roomR,width,next,
      maps,one,outer,tail,a,b,ha,hb,selected,sourcePrefix,low1,low2,low3⟩ :=
    actual_six_eight_seven_selected_growing_history t n d can head3
  let q := columnSum r R
  change carry q R=1 at one
  change q 0=15 at outer
  change carry q 1=1 at low1
  change carry q 2=a at low2
  change carry q 3=b at low3
  have q1 : q 1=2+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) sourcePrefix
  have q2 : q 2=5+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) sourcePrefix
  let c := carry q (R-3)
  let f := carry q (R-4)
  have cbit : c≤1 := carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3)
  have fbit : f≤1 := carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4)
  have reverse3 : (q 3+f)/10=c := by
    have rev := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
    change carry q (R-3)=(q 3+carry q (R-1-3))/10 at rev
    rw [show R-1-3=R-4 by omega] at rev
    exact rev.symm
  have emission3 : 15=(q 3+b)%10+(5+9*b+c)%10 := by
    have em := accepted687SatTen[growing_emission] q R 3 ad
      (by decide) (by omega) one
    rw [show 3-1=2 by decide,q2,low3] at em
    have emitted := (maps 3 (by omega)).trans d3
    rw [em] at emitted
    exact emitted.symm
  have bound3 : q 3≤18 := ad.2.2.1 3 (by omega)
  obtain ⟨b0,c1,q3,f1⟩ := pending687Sat[saturated_fifteen_cell]
    b c f (q 3) (by omega) cbit fbit bound3 reverse3 emission3
  have a1 : a=1 := by
    rcases selected with aa | bb
    · exact aa
    · omega
  have second : q 1=11 := by simpa only [a1,Nat.mul_one] using q1
  have third : q 2=5 := by simpa only [b0,Nat.mul_zero,Nat.add_zero] using q2
  have lower2 : carry q 2=1 := low2.trans a1
  have lower3 : carry q 3=0 := low3.trans b0
  have lower4 : carry q 4=0 := by change (q 3+carry q 3)/10=0; rw [q3,lower3]
  have upper3one : carry q (R-3)=1 := c1
  have upper4one : carry q (R-4)=1 := f1
  have upper2zero : carry q (R-2)=0 := by
    have rev := (folded_carry_transition q R 2 (by omega) ad.2.2.2.1).2
    change carry q (R-2)=(q 2+carry q (R-1-2))/10 at rev
    rw [show R-1-2=R-3 by omega,third,upper3one] at rev
    exact rev
  have upper1one : carry q (R-1)=1 := by
    have rev := (folded_carry_transition q R 1 (by omega) ad.2.2.2.1).2
    change carry q (R-1)=(q 1+carry q (R-1-1))/10 at rev
    rw [show R-1-1=R-2 by omega,second,upper2zero] at rev
    exact rev
  have source : wordPrefix q 4=[15,11,5,9] := by rw [prefix_four,outer,second,third,q3]
  have wideR : 9≤R := by
    by_cases enough : 9≤R
    · exact enough
    · rcases (show R=5 ∨ R=6 ∨ R=7 ∨ R=8 by omega) with h5 | h6 | h7 | h8
      · have reflected := ad.2.2.2.1 1 (by omega)
        change q 1=q (R-1-1) at reflected
        rw [show R-1-1=3 by omega,second,q3] at reflected
        omega
      · have reflected := ad.2.2.2.1 2 (by omega)
        change q 2=q (R-1-2) at reflected
        rw [show R-1-2=3 by omega,third,q3] at reflected
        omega
      · have center := ad.2.2.2.2 3 (by omega) (by omega)
        change q 3%2=0 at center
        rw [q3] at center
        omega
      · rw [show R-4=4 by omega,lower4] at upper4one
        omega
  have clockR := actual_width_five_three (t-1) R r (by omega) prev
  have smallFifth : (R=9 ∨ R=10) → 10≤q 4 := by
    intro small
    rcases small with h9 | h10
    · have port := upper4one
      rw [show R-4=5 by omega] at port
      change (q 4+carry q 4)/10=1 at port
      rw [lower4] at port
      omega
    · have port := upper4one
      rw [show R-4=6 by omega] at port
      have reflected := ad.2.2.2.1 4 (by omega)
      change q 4=q (R-1-4) at reflected
      rw [show R-1-4=5 by omega] at reflected
      change (q 5+(q 4+carry q 4)/10)/10=1 at port
      rw [←reflected,lower4] at port
      omega
  have middle : R=9 → q 4%2=0 := by
    intro h9
    exact ad.2.2.2.2 4 (by omega) (by omega)
  have cut1 := accepted687SatTen[growing_next_cut] q R 0 1 1 6 ad
    (by omega) one low1 upper1one (by rw [outer])
  have cut2 := accepted687SatTen[growing_next_cut] q R 1 1 0 1 ad
    (by omega) one lower2 upper2zero (by rw [second])
  have cut3 := accepted687SatTen[growing_next_cut] q R 2 0 1 6 ad
    (by omega) one lower3 upper3one (by rw [third])
  have cut4 := accepted687SatTen[growing_next_cut] q R 3 0 1 0 ad
    (by omega) one lower4 upper4one (by rw [q3])
  exact ⟨can',head',room,clock,bound,head,by omega,by omega,
    r,R,prev,ad,roomR,width,next,maps,one,outer,tail,
    a,b,ha,hb,selected,sourcePrefix,low1,low2,low3,a1,b0,wideR,clockR,source,
    upper1one,upper2zero,upper3one,lower4,upper4one,cut1,cut2,cut3,cut4,
    smallFifth,middle⟩

#print axioms SixEightSevenFifteenHistory
#print axioms actual_six_eight_seven_fifteen_history
end Direct196Overflow.BSixEightSevenFifteenHistory
